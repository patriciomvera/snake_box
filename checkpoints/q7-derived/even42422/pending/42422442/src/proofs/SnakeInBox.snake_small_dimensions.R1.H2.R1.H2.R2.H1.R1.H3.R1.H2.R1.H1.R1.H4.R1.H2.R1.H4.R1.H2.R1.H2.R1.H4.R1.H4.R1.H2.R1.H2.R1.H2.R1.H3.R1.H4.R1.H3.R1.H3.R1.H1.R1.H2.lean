import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s39349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 140749836959800) (lf 57349)) (node (lf 6510092313) (lf 1144014371850010678) (lf 6510092313) (lf 6510092313)) (node (lf 2056363) (lf 738675560167014408) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1108015258624950299) (lf 1810525) (lf 1810525))) (node (node (lf 9740205143286557491204) (lf 3293511) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432214152) (lf 109961766567966) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734412161093) (lf 85221681184782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 9076861008551869251592) (lf 1990851) (lf 1990851))) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010555477762724118670) (lf 7084252369413516525592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162635) (lf 1130511269615927332) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307833233580) (lf 1153049057888632852) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1677910025) (lf 864776894858919964) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407855638) (lf 7379508371979579588652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1130517868027969592) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 9002947946860493013028) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3178789) (lf 8560226106682844512324) (lf 1597575)) (node (lf 11611185285) (lf 954873085252239432) (lf 11611185285) (lf 11611185285)) (node (lf 12685058221) (lf 1062934733338279944) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 6789068426640514777096) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 98967723868206) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 792718756500865044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 7674728317161321299980) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321931657349) (lf 12885426211) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564995961004) (lf 7527082313574408159256) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510062301381) (lf 792724804284579878) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 9076590800270807924758) (lf 17114718383) (lf 17114718383))) (node (node (lf 84122774184073) (lf 819741998096760862) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 7896026214343152943150) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839052823) (lf 1130533261996294212) (lf 5839052823) (lf 5839052823)) (node (lf 140753999134904) (lf 1044926379994955814) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 1098992666072973382) (lf 4630683653)) (node (lf 15503581351) (lf 1144031966183538774) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 1130493675819008012) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 7231871349203642138632) (lf 1826975) (lf 1826975))) (node (node (lf 112710479093893) (lf 3162479) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 139650057355316) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 1130537656821645332) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 882783596988366862) (lf 7986798663) (lf 7986798663))) (node (node (lf 30238650343447) (lf 14362894422) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730767) (lf 1130537658029604902) (lf 16040730767) (lf 16040730767)) (node (lf 7986913395) (lf 9076734915458884042774) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 878307491996762156) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 7822320306140008218676) (lf 12953526453) (lf 12953526453)) (node (lf 6510272537) (lf 138004682096710) (lf 6510272537) (lf 6510272537)) (node (lf 1720444884026638398) (lf 882802288686039088) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 8781713142954398154832) (lf 4764803079)) (node (lf 15637733513) (lf 94568469331996) (lf 15637733513) (lf 15637733513)) (node (lf 141300197728433) (lf 1130533258238197772) (lf 141300197728433) (lf 141300197728433)) (node (lf 827427) (lf 9002893888271801679880) (lf 827427) (lf 827427))) (node (node (lf 96217938911367) (lf 3375485) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 117661166649416) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 1044920335768289302) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908937) (lf 792714902975676436) (lf 1908937) (lf 1908937))) (node (node (lf 100615985488019) (lf 864774695835664408) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 6715398556030482104350) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 1130533260654116912) (lf 15101206729) (lf 15101206729)) (node (lf 16443547829) (lf 7674674287159932289060) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014031999119) (lf 1144009973803499566) (lf 105014031999119) (lf 105014031999119)) (node (lf 516123) (lf 7822338327135587500096) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 140751448268880) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3219847) (lf 8781713125362212110384) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3358995) (lf 1153049060304551992) (lf 155655)) (node (lf 352291) (lf 918839882200670272) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 792718755695558664) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 140754334613612) (lf 6510321693) (lf 6510321693))) (node (node (lf 1188989885655097348) (lf 3391821) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3154468875) (lf 123155906297886) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115941660810297348) (lf 1130531059349127182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190542357) (lf 10940039198) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 6641539518842936737816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 1130517866685792292) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307430383788) (lf 1153052356423565332) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1677910025) (lf 918820090991370268) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 1130534360702631992) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372058511608756486326) (lf 9076861023945032040484) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1153035866970128452) (lf 1335443)) (node (lf 15369281669) (lf 1144024269602144328) (lf 15369281669) (lf 15369281669)) (node (lf 4362592311) (lf 1098963530357309448) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 1153002877594271752) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 112161863598126) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027664485213765386246) (lf 1130511268542185492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 140746884169740) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235077) (lf 13423108168) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 7527136356769936703512) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301325) (lf 882796796832153638) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449944145) (lf 8560117995003019984918) (lf 7449944145) (lf 7449944145))) (node (node (lf 828746454143238280) (lf 918821190502998046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1405158271937331224) (lf 9371810776238875213870) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804116164759) (lf 1130537660042870852) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 8707800042780114944038) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 1099005860212703302) (lf 11074084997)) (node (lf 100617059360903) (lf 94568200896536) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 1130500272888872972) (lf 17114325175) (lf 17114325175)) (node (lf 794705) (lf 792708305905909768) (lf 794705) (lf 794705))) (node (node (lf 918820095354028164) (lf 3457393) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304007577741) (lf 116560447045686) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 1130493676490096662) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 140747018387470) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517546408279848181778) (lf 17046986878) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93091568025198314593337364) (lf 7379472334386467536924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122059750981774) (lf 828759098861748272) (lf 122059750981774) (lf 122059750981774)) (node (lf 16577880243) (lf 9076861016248450646038) (lf 16577880243) (lf 16577880243))) (node (node (lf 4093878285) (lf 963864884029186092) (lf 4093878285) (lf 4093878285)) (node (lf 1515701) (lf 8265096207105371308084) (lf 1515701) (lf 1515701)) (node (lf 5704851481) (lf 138005219033158) (lf 5704851481) (lf 5704851481)) (node (lf 9445881521099734106334) (lf 9002893910262034235440) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 1153055658985029712) (lf 2617434119)) (node (lf 12416491657) (lf 105563585773596) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620231151800) (lf 1107970729880502284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1044909887320539144) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3473789) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049810471) (lf 117661435084876) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249731208) (lf 1130534358420930582) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 8560117993903508357140) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 918841536568459288) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 7527082316872943042590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1098975076504469552) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260727) (lf 7674728330355460833316) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 999903581552459926) (lf 900827139937992756) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548467) (lf 8265105225299742343240) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1071984265065775208) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 9003083061446384140336) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1153055657374416952) (lf 1106053)) (node (lf 1466531) (lf 963875879145463872) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 882790748243132424) (lf 4094074909) (lf 4094074909)) (node (lf 761933) (lf 1130538762775740532) (lf 761933) (lf 761933))) (node (node (lf 10268778629) (lf 3424597) (lf 10268778629) (lf 10268778629)) (node (lf 11611234443) (lf 100067101294636) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 1130537656418992142) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1153011673955860492) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980840616371656237074) (lf 11543273516) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288719405) (lf 7084324427007554584600) (lf 3288719405) (lf 3288719405)) (node (lf 100344237589254090412032012) (lf 1130533259848810532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 9076536757075279380502) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 204821) (lf 1144000075715338268) (lf 204821) (lf 204821)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 140754334187576) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001705) (lf 7231916401692590342182) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 872488965) (lf 3227943) (lf 1153049061109858372) (lf 872488965)) (node (lf 1368103) (lf 1008918479804039244) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 140746615382024) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1153003977105915912) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143932939) (lf 3195235) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421184014633310388236) (lf 139649654702126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 1130517865612050452) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 9076861010750892507148) (lf 1892455) (lf 1892455))) (node (node (lf 117110136348821) (lf 13690830915) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308953267) (lf 7822320290746845429784) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 936839992360697894) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315529777) (lf 8560172038198548529174) (lf 7315529777) (lf 7315529777))) (node (node (lf 101165338640520) (lf 1008895937332641822) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107974297) (lf 7379517383576880857140) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951382) (lf 140754334285892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914994790460) (lf 1153052357631524902) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221601413) (lf 3178809) (lf 1108015258624950342) (lf 13221601413)) (node (lf 12416508069) (lf 105563317338136) (lf 12416508069) (lf 12416508069)) (node (lf 9371810785588483047582) (lf 1130511268005314572) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709958095056) (lf 7231952413996934955016) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 918828892453707908) (lf 3162487) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936768500368374268044) (lf 109964048269376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 1130500273559961622) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8707538824106122330132) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834835) (lf 711652308504789016) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573461) (lf 7379508363183486566428) (lf 134702322573461) (lf 134702322573461)) (node (lf 130856783528078) (lf 96767425691696) (lf 130856783528078) (lf 130856783528078)) (node (lf 7852679253) (lf 7674593222366639472676) (lf 7852679253) (lf 7852679253))) (node (node (lf 846763051944411276) (lf 810743601377476654) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526425) (lf 7822284278442500816950) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054145536024) (lf 1130531063778312272) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17249067233) (lf 1044931877553094704) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 9076870070726705397868) (lf 10134560903)) (node (lf 15637881009) (lf 117658213859356) (lf 15637881009) (lf 15637881009)) (node (lf 565315) (lf 698140415144149006) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1107960283043250184) (lf 1876131) (lf 1876131))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 123159530176596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 140754333909014) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 7674728321559367811092) (lf 7315742765) (lf 7315742765))) (node (node (lf 7896026202252887867526) (lf 963853888912908312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 7822239229252087496734) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 140749299908635) (lf 16309215443) (lf 16309215443)) (node (lf 17114783987) (lf 936838887815823396) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330141) (lf 1144013272338382900) (lf 4362330141) (lf 4362330141)) (node (lf 1564851) (lf 138005084799003) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1108013062084804712) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 882806686732550200) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1071964470836248644) (lf 1597573)) (node (lf 10773348927599370608674) (lf 918844280247222307) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 499741) (lf 936833943771676680) (lf 499741) (lf 499741)) (node (lf 15101305037) (lf 1152998479547695112) (lf 15101305037) (lf 15101305037))) (node (node (lf 900803497552822404) (lf 3178841) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377182341) (lf 1130493676355878932) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 1153018271025725452) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 12080930868) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 7527055291976643887128) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114897932) (lf 1130537657895387172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 6789194535126662774806) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825410057) (lf 783715955963707422) (lf 3825410057) (lf 3825410057)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1130517868833275972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985273) (lf 882796791127900198) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1153052359644790852) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1008922877850550356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341871) (lf 698139315498287116) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 7674584199774221926408) (lf 1827031) (lf 1827031))) (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390292645) (lf 112162266251316) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 1130533258775068692) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1153011674090078222) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 14228676692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864371) (lf 9371864807339775852568) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854107422429315212) (lf 1062940781927301158) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260282928) (lf 936831191234428950) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 253979) (lf 878297596391964716) (lf 253979) (lf 253979)) (node (lf 12953526455) (lf 7527136372163099492404) (lf 12953526455) (lf 12953526455)) (node (lf 6510272597) (lf 138004279394374) (lf 6510272597) (lf 6510272597)) (node (lf 2089087) (lf 8707691961886615994416) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1108019656671526982) (lf 1105927)) (node (lf 11879637129) (lf 117657945423896) (lf 11879637129) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 1130517865075179532) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589652176) (lf 7674728314962298044424) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1215997189164187654) (lf 3342711) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8707709974640019669132) (lf 123158187999296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028745) (lf 1130511268676403222) (lf 7047028745) (lf 7047028745)) (node (lf 15638257865) (lf 8707601874500905631764) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171548823) (lf 783715955561054232) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 6420241643651337650206) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 1044931880975925296) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 7231916400593078714404) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 8117414155484147122316) (lf 918841538044854318) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 9371846809433940754486) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1098992668690514000) (lf 761883) (lf 761883)) (node (lf 141304291655872) (lf 140749300088880) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 1153056760375722092) (lf 11208417415)) (node (lf 1044936280432230564) (lf 95668115193886) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1614019) (lf 1130494775464869902) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1153035862943596552) (lf 1892515) (lf 1892515))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 139653010145376) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925323) (lf 1130500274499485732) (lf 1925323) (lf 1925323)) (node (lf 7315497005) (lf 1062930883168223252) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910037) (lf 878296495806578716) (lf 1677910037) (lf 1677910037)) (node (lf 65425170161703) (lf 7896107270340352737310) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241820741) (lf 1130511270958104632) (lf 6241820741) (lf 6241820741)) (node (lf 17114783959) (lf 140748494782500) (lf 17114783959) (lf 17114783959))) (node (node (lf 6510092319) (lf 900819985864613942) (lf 6510092319) (lf 6510092319)) (node (lf 1466539) (lf 698139315229851656) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1071986464089030764) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 936849882932101176) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8560226100085774745656) (lf 155653)) (node (lf 1297089473536032792) (lf 900825489529700416) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9224227824150015983770) (lf 1130493675550572552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1108015261108060268) (lf 6510321749) (lf 6510321749))) (node (node (lf 1188989884648439812) (lf 3342663) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 112160789856286) (lf 1400875) (lf 1400875)) (node (lf 42336097181701) (lf 137998239318030) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 1153051256106614792) (lf 1990819) (lf 1990819))) (node (node (lf 29139004465171) (lf 10940022812) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 7379400274593406222360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 90170355925028) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 9003074038853966594068) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410071) (lf 878307490923020316) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 7527082324569524437036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 1130531062167699512) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310421719) (lf 9076734923155465437220) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1204363) (lf 3195173) (lf 8707800059272789360708) (lf 1204363)) (node (lf 15369347237) (lf 963880277192015939) (lf 15369347237) (lf 15369347237)) (node (lf 12685058205) (lf 1130533257969762312) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 666607516339306504) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 100067235512366) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 1130500273425743892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 8560172032700990390284) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339658901) (lf 12886237248) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 7822230218754297856024) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 1130500274633703462) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 1153018271696814102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715094462613) (lf 864777994370547742) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 9371765740242601426990) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667543) (lf 1071964473856475204) (lf 7986667543) (lf 7986667543)) (node (lf 135256306679992) (lf 1062940778772873254) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 1107999865461932102) (lf 4630814725)) (node (lf 12282290311) (lf 1144037461594194016) (lf 12282290311) (lf 12282290311)) (node (lf 17114341567) (lf 747682759690207244) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 747672309632122888) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528713) (lf 1130538756333289492) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 8560172033800502018062) (lf 7986798631) (lf 7986798631))) (node (node (lf 47830836387863) (lf 15033720928) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864357) (lf 7379409283991684235292) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681615) (lf 1107976778201088038) (lf 16040681615) (lf 16040681615)) (node (lf 16577896691) (lf 1153035863883120662) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 900827139401121836) (lf 1269899) (lf 1269899)) (node (lf 106115288703129) (lf 7896107282434980642868) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839069209) (lf 134150821412934) (lf 5839069209) (lf 5839069209)) (node (lf 14093884494345342271550) (lf 7674728336952530599984) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 9003074071839315427408) (lf 1543626759)) (node (lf 12416589989) (lf 95667980976156) (lf 12416589989) (lf 12416589989)) (node (lf 141300197695665) (lf 1071941932861472780) (lf 141300197695665) (lf 141300197695665)) (node (lf 942183) (lf 9076680864566774104072) (lf 942183) (lf 942183))) (node (node (lf 10671480967) (lf 3391869) (lf 10671480967) (lf 10671480967)) (node (lf 61026184060967) (lf 123158724870216) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 1130531059885998102) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 7674638249566820237332) (lf 1925227) (lf 1925227))) (node (node (lf 118208171532435) (lf 878307490654584856) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 7084333437505344225310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 1071953478740197424) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443416757) (lf 8707691955289546227748) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218043535) (lf 819754099167117364) (lf 122606218043535) (lf 122606218043535)) (node (lf 417835) (lf 7896161332227578953792) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 140754334384208) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 9003074054247129382960) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 9076861034940148318264) (lf 548871)) (node (lf 1351843) (lf 918841539252813888) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 1130500272620437512) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1130537662861443182) (lf 6241820749) (lf 6241820749))) (node (node (lf 10268778631) (lf 3457357) (lf 10268778631) (lf 10268778631)) (node (lf 7181033515) (lf 139648580960286) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115943859833552900) (lf 1062934733740933134) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 8707538819708075819020) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801155093) (lf 10603749406) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 7084261376612771282968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1044925283906158628) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1153055654958497812) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 918841536836894748) (lf 3825410071) (lf 3825410071)) (node (lf 135801968418967) (lf 7084369473998944649260) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 1130537659237564472) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001717) (lf 1153051257985663012) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597587) (lf 3326245) (lf 8707908145663846449220) (lf 1597587)) (node (lf 99517413499013) (lf 954875276826345539) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 1130537656016338952) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 6124994647185017716744) (lf 8523604055) (lf 8523604055))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 116559910174766) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736542807803314182) (lf 85222083837972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 8560226075896518934540) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136316053) (lf 13422362691) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 7822284261949826400280) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 1130511269750145062) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944113) (lf 9076626829067826954262) (lf 7449944113) (lf 7449944113))) (node (node (lf 84122707067016) (lf 918841536971112478) (lf 84122707067016) (lf 84122707067016)) (node (lf 1405158271937314840) (lf 8265042160611307880494) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804653068439) (lf 1107993270875504708) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056435) (lf 1153035864956862502) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 1108013059601662022) (lf 13221568645)) (node (lf 127005875364007) (lf 95667712540696) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 828747552983023628) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 8707655911099364409352) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 117659958689846) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 747682760361295894) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 9076861011850404134926) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517546404981246148614) (lf 17046683715) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 7527046286976412385308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130855844003982) (lf 1130504673351368752) (lf 130855844003982) (lf 130855844003982)) (node (lf 16309182643) (lf 1153051257046138902) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663780156267462668) (lf 1008900885470511148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416622745) (lf 9371954894725486215220) (lf 12416622745) (lf 12416622745)) (node (lf 6510157849) (lf 17181139014) (lf 6510157849) (lf 6510157849)) (node (lf 9445881521099733975230) (lf 9076680886557006659632) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 9076861061328427384936) (lf 4764917767)) (node (lf 15637880997) (lf 109961632350236) (lf 15637880997) (lf 15637880997)) (node (lf 1153027620231151792) (lf 140747891376140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 1062924286098456584) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 123158993305676) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839309448) (lf 1130537656955863062) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943787) (lf 8707691946493453205524) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 954852741401444376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 7822230222052832739358) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 1130537658700693552) (lf 14430150867) (lf 14430150867)) (node (lf 69826975162455) (lf 8560172045895129923620) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 999903581552459918) (lf 954870335466537012) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548459) (lf 9371954905720602493000) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130534363923857512) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 1153052358302613552) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 936856480001867844) (lf 1138821)) (node (lf 1351717) (lf 963877535526600768) (lf 1351717) (lf 1351717)) (node (lf 499765) (lf 1130511267736879112) (lf 499765) (lf 499765)) (node (lf 6241755165) (lf 140754334679156) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 3359063) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 125907571875973) (lf 140754333843470) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1153012773467504652) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 13087637548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362477615) (lf 7527046284777389129752) (lf 4362477615) (lf 4362477615)) (node (lf 100344827885064449117683724) (lf 1071946881670430756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503584176538450182190) (lf 1153011674626949142) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 31337759285257) (lf 774708756708950046) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 7822320301741961707564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 107762541969476) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001657) (lf 9076590809066900946982) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 9076861041537218084932) (lf 1409359877)) (node (lf 30239724199943) (lf 1144026463994478659) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 140747891343368) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 6789140484234552836104) (lf 1843423) (lf 1843423))) (node (node (lf 42334217805837) (lf 3309923) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 100067638165556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 1044920335634071572) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1153051256375050252) (lf 7449944167) (lf 7449944167))) (node (node (lf 6641530511650192507012) (lf 13691805772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8929043885775664726162) (lf 7896107267041817853976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 1130517866820010022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 8707745990788493377558) (lf 7047094321) (lf 7047094321))) (node (node (lf 101165338624136) (lf 1144003926154002462) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416639157) (lf 7896026217641687826484) (lf 12416639157) (lf 12416639157)) (node (lf 135254360342678) (lf 114359611818054) (lf 135254360342678) (lf 135254360342678)) (node (lf 208914994659388) (lf 1153055656166457382) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 11074183301) (lf 3211577) (lf 140753326932038) (lf 11074183301)) (node (lf 11208532105) (lf 109961363914776) (lf 11208532105) (lf 11208532105)) (node (lf 1581121) (lf 85221546967052) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 828737102924939272) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 112163071557696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047094345) (lf 828747553654112278) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 9002686729286012026900) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 118207768879251) (lf 878288798956634136) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 7379562406379015110684) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712209) (lf 138000521019440) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 8707610890496253411364) (lf 7852679221) (lf 7852679221))) (node (node (lf 990878240020267148) (lf 819750800632234030) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1515673) (lf 7896071254737473241142) (lf 1515673) (lf 1515673)) (node (lf 1549291054011318296) (lf 1062963871671484496) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17249067201) (lf 1062946276331012144) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 1153052362329145452) (lf 11208302727)) (node (lf 15637815433) (lf 123155772080156) (lf 15637815433) (lf 15637815433)) (node (lf 581699) (lf 738675560569667598) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 140746615734280) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 97318524510375) (lf 139652204838996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679563) (lf 747687708499165220) (lf 1679563) (lf 1679563)) (node (lf 893005) (lf 8560172037099036901396) (lf 893005) (lf 893005))) (node (node (lf 7896026205551489900678) (lf 1144003925751349272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508519) (lf 7896026205547059920926) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 140749300785200) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 1044925280483328036) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509813789) (lf 1144013269854871604) (lf 6509813789) (lf 6509813789)) (node (lf 1564843) (lf 138005219033115) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130538761970434152) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 7674728341350577111096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1098986069003124804) (lf 1138823)) (node (lf 10773348923200854310916) (lf 918844280247222339) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559221) (lf 1130517864806744072) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1152999579059339272) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 3211609) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 747682760227078164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 8707691942095406694412) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 12080144436) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 7822203197156533583896) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 1130538757407031332) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 7231916392896497319958) (lf 17114718439) (lf 17114718439))) (node (node (lf 204809) (lf 810737553727979550) (lf 204809) (lf 204809)) (node (lf 1515577) (lf 7822230230848925761582) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 1044942876092203076) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443580601) (lf 7674728331454972461094) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 1153055658179723332) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1144030862041055299) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341855) (lf 1130484879725854732) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 8707601867903835865096) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093899) (lf 3260777) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416071) (lf 1071941933398343700) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 1153012773601722382) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230220957683957892) (lf 14362001443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 9371900836136794882072) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730827) (lf 1130533259983028262) (lf 16040730827) (lf 16040730827)) (node (lf 1657385142991847472) (lf 1044917583901933590) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 221203) (lf 810742501865848876) (lf 221203) (lf 221203)) (node (lf 12416639129) (lf 7822284277342989189172) (lf 12416639129) (lf 12416639129)) (node (lf 5839167561) (lf 129752774836294) (lf 5839167561) (lf 5839167561)) (node (lf 1720444884563640414) (lf 9002839867066505691184) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 140753863868486) (lf 1006706695)) (node (lf 15637815463) (lf 123155503644696) (lf 15637815463) (lf 15637815463)) (node (lf 106115691389105) (lf 1044920335097200652) (lf 106115691389105) (lf 106115691389105)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877))) (node (node (lf 96217938911371) (lf 3449251) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 139650862661696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754491495030974873608) (lf 85222218055702) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908967) (lf 1153011674492731412) (lf 1908967) (lf 1908967))) (node (node (lf 100615582834823) (lf 810737553325326360) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702859460757) (lf 7527046288075924013086) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513262256791060552) (lf 1130531061630828592) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662549) (lf 7674638258362913259556) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302559) (lf 954858789453594670) (lf 1302559) (lf 1302559)) (node (lf 499739) (lf 9371909859828724056118) (lf 499739) (lf 499739)) (node (lf 778315) (lf 1130537660848177232) (lf 778315) (lf 778315)) (node (lf 3162371) (lf 8707800048277673082928) (lf 3162371) (lf 3162371)))) (node (node (node (lf 747680011046158471) (lf 3211591) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1044931881714614408) (lf 98966650126366) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663171) (lf 792718756098211854) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8707908112678497615880) (lf 1990891) (lf 1990891))) (node (node (lf 14161436819) (lf 3539327) (lf 14161436819) (lf 14161436819)) (node (lf 96218744414351) (lf 5829873772398985314328) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 828752501791981604) (lf 1663115) (lf 1663115)) (node (lf 130307900154029) (lf 1098959680724058132) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13745439023113) (lf 878297595318222876) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 7822338308443889827870) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433477) (lf 101165472202808) (lf 7852433477) (lf 7852433477)) (node (lf 17114783927) (lf 8560226089090658467876) (lf 17114783927) (lf 17114783927))) (node (node (lf 4362313753) (lf 900827140072210486) (lf 4362313753) (lf 4362313753)) (node (lf 1466523) (lf 1130484879457419272) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130534364192292972) (lf 2056395) (lf 2056395)) (node (lf 3260681) (lf 1044936275599605816) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 8707800052675719594040) (lf 548869)) (node (lf 303139) (lf 900825483422752832) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 747682759421771784) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1130538762238869612) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143286557491204) (lf 3408201) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 116558836432926) (lf 3154485291) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 936833944174329870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 1153052355618258952) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46731190509587) (lf 10469531676) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781442908838841073806) (lf 7526974227183351070744) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 137999715713060) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307833036972) (lf 9076861015148939018260) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 204823) (lf 900805692213452828) (lf 204823) (lf 204823)) (node (lf 101717107859607) (lf 7822230229749414133804) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 1062950677531951160) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 1153035864822644772) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1335435) (lf 3227941) (lf 9002947964452679057476) (lf 1335435)) (node (lf 12148056197) (lf 963880284506996808) (lf 12148056197) (lf 12148056197)) (node (lf 12684992669) (lf 1071941932593037320) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 8559955857719852957704) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 105564793733166) (lf 59926672416805) (lf 59926672416805)) (node (lf 47833655336967) (lf 1130504671472320532) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676933) (lf 8707745985290935238668) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 7896026202248525037592) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 828753601303609382) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 828744799506333718) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715094462601) (lf 878307491057238046) (lf 101715094462601) (lf 101715094462601)) (node (lf 1405158271937331252) (lf 7379562416274619760686) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 65426780905495) (lf 1130534361507938372) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999036600) (lf 1071947978161831974) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 140751447654470) (lf 9463472261)) (node (lf 15503646887) (lf 85772107743256) (lf 15503646887) (lf 15503646887)) (node (lf 12819292335) (lf 1130494775330652172) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1153012773199069192) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 109963377180726) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 140754333892628) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1153029266276384782) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864341) (lf 9371657643955939688476) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040845455) (lf 1130538757541249062) (lf 16040845455) (lf 16040845455)) (node (lf 16443662547) (lf 9076843001849941131286) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 918828892922937388) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8265042163909842763828) (lf 12953526453) (lf 12953526453)) (node (lf 6510256201) (lf 138005084799046) (lf 6510256201) (lf 6510256201)) (node (lf 141304358953199) (lf 8560172052492199690288) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 9076861048134287851600) (lf 2617368583)) (node (lf 11879620745) (lf 98966515908636) (lf 11879620745) (lf 11879620745)) (node (lf 869299194305118384) (lf 1098963530625744908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942187) (lf 1153029265873731592) (lf 942187) (lf 942187))) (node (node (lf 11745222791) (lf 3416479) (lf 11745222791) (lf 11745222791)) (node (lf 61026184060943) (lf 139651399532616) (lf 61026184060943) (lf 61026184060943)) (node (lf 127557309112516) (lf 1062934734277804054) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040960235) (lf 8707655917696434176020) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488007) (lf 900803493190197272) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002839869819446395028) (lf 7527055295275178770462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 1130534360165761072) (lf 123159329734856) (lf 123159329734856)) (node (lf 1103514964915290292) (lf 1153022670682914852) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 855771350710796430) (lf 864790088998453300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11584834534455200006170) (lf 9371900858127027437632) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 1062977065811017832) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 9076861030542101807152) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3277079) (lf 1153051259327840312) (lf 155659)) (node (lf 1368227) (lf 954868679756505152) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 828747552714588168) (lf 532541) (lf 532541)) (node (lf 761941) (lf 1130538762373087342) (lf 761941) (lf 761941))) (node (node (lf 110511187370119) (lf 3490125) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 95669054717996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747322053) (lf 1071941932995690510) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 7674584201973245181964) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004465157) (lf 13087522846) (lf 29139004465157) (lf 29139004465157)) (node (lf 1450033) (lf 7379409281792660979736) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 1130531060825522212) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 738672806958759958) (lf 7449960495) (lf 7449960495))) (node (node (lf 1677893641) (lf 954848888547205148) (lf 1677893641) (lf 1677893641)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1107986673805738040) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 1153055656032239652) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 9003056050843736145988) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 963882476215304259) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 1107970729612066824) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 6789077433839769534472) (lf 6376054815) (lf 6376054815))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 117659421818926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 137998641971220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 8707800028486463782924) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 7896071238244798824472) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 91269867552806) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449747505) (lf 1153022669743390742) (lf 7449747505) (lf 7449747505))) (node (node (lf 101165338640532) (lf 954849988058832926) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719541) (lf 9371846805035894243374) (lf 106115288719541) (lf 106115288719541)) (node (lf 135254830145746) (lf 1130538759554515012) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056427) (lf 9076861025044543668262) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 140753058463814) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 98966247473176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 1130504670935449612) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474257) (lf 9002803816279254106120) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 918828892453707914) (lf 3195253) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304812884133) (lf 123157516910646) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 1130494776001740822) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 1153052356020912142) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546408279848181766) (lf 17047249022) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 8264916049926136627228) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159822) (lf 882802294390292528) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224480056519836713138) (lf 9076897045045469675542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386137229) (lf 1008913530458210348) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526425) (lf 7379562420672666271798) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054145634328) (lf 17181925446) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445881521099197104318) (lf 1153029268558086192) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 1153051262549065832) (lf 4765048839)) (node (lf 15637717129) (lf 112160655638556) (lf 15637717129) (lf 15637717129)) (node (lf 1153027620231119024) (lf 140754333827084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990885) (lf 1071931485487415304) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 139651667968076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127557309112456) (lf 1107970730551590934) (lf 127557309112456) (lf 127557309112456)) (node (lf 9224444023324234301610) (lf 1153022669609173012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7895918115861830975622) (lf 954846689523949592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 7896017198347805163550) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 1107982275759226928) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 8707745998485074772004) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140077751713934) (lf 963869282075697204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 138000520839195) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1099005862830047336) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 1153055656837546032) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1044942872669372484) (lf 1204357)) (node (lf 55528894341157) (lf 1008913531800387648) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094009373) (lf 85221278531592) (lf 4094009373) (lf 4094009373)) (node (lf 761885) (lf 140754334695542) (lf 761885) (lf 761885))) (node (node (lf 13490004101) (lf 3408215) (lf 13490004101) (lf 13490004101)) (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 1130485979774369812) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 7674638245168773726220) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840616371656237060) (lf 11678277678) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 8264916047727113371672) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 1130534359360454692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 6494001593950499291158) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677893641) (lf 774706001822973982) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 8265042159511796252716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 138001863196740) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577798329) (lf 1153018272770555942) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 1153051260133146692) (lf 2483101701)) (node (lf 56628540203047) (lf 963886874261880899) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341879) (lf 140754333794312) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 7231862342004387381256) (lf 17114603743) (lf 17114603743))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90673421238057828838834188) (lf 105565196386356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528773) (lf 1130531059751780372) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 1153055654421626892) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822122132367603810436) (lf 14228414548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 8265042148516679974936) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 1044926383417786406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 9076680872263355498518) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1269787) (lf 1144001175226966046) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 8264961099116549947444) (lf 12953526455) (lf 12953526455)) (node (lf 135254830145686) (lf 138002668585030) (lf 135254830145686) (lf 135254830145686)) (node (lf 208914457788476) (lf 7231952435987167510576) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 1108016358136594502) (lf 13221666949)) (node (lf 15637733541) (lf 112160387203096) (lf 15637733541) (lf 15637733541)) (node (lf 35738222010417) (lf 137998105100300) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564942032) (lf 1153022668803866632) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603750407) (lf 3277175) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707655931444491223180) (lf 116561118134336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416009) (lf 1130504671606538262) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 1153003977911222292) (lf 1908841) (lf 1908841))) (node (node (lf 87421443301511) (lf 774708756306296856) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973625493) (lf 7527172387765978988572) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 936845489918836784) (lf 5436448841) (lf 5436448841)) (node (lf 7852564533) (lf 1153012775078117412) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282651873428) (lf 900815593925050414) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 9371810780636921724982) (lf 516157) (lf 516157)) (node (lf 778333) (lf 1130533262801600592) (lf 778333) (lf 778333)) (node (lf 141304358772929) (lf 1098975073886847024) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 9076897092324469669996) (lf 10134610055)) (node (lf 15637880969) (lf 139648446742556) (lf 15637880969) (lf 15637880969)) (node (lf 614467) (lf 1130493675953225742) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 123159664394326) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 1130494776941264932) (lf 15772262603) (lf 15772262603)) (node (lf 892973) (lf 1153029266679037972) (lf 892973) (lf 892973))) (node (node (lf 7896026205551422750854) (lf 1143997876692082712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424767508503) (lf 9371765731446508404766) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 140754334122032) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 1062939679261245476) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362330137) (lf 864791188510081078) (lf 4362330137) (lf 4362330137)) (node (lf 1564827) (lf 698134917183275016) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 140754334580840) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 8560172056890246201400) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1107993268392083524) (lf 1204359)) (node (lf 10773348927598900822020) (lf 918844288233209928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559213) (lf 1044920334828765192) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 5534689829625983565832) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3277145) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 123156845821996) (lf 26941055131685) (lf 26941055131685)) (node (lf 7822338331541218279556) (lf 1130494775867523092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1153022669072302092) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626131) (lf 12215148598) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 6715425574329711493144) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082829) (lf 140748495478820) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 792716002487304214) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 466969) (lf 810734798842003486) (lf 466969) (lf 466969)) (node (lf 35737953558581) (lf 7084369475098456277038) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1130531062973005892) (lf 1761367) (lf 1761367)) (node (lf 17248886969) (lf 8560172046994641551398) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 1044949469739221062) (lf 4630618117)) (node (lf 12282355879) (lf 1008923977362178134) (lf 12282355879) (lf 12282355879)) (node (lf 12953575607) (lf 698140415009931276) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 9002749773083725561864) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 1130534358286712852) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 8707655914397899292686) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309060) (lf 14362632278) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987412517) (lf 9371909843336049639448) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027415695) (lf 1071947981182058534) (lf 14027415695) (lf 14027415695)) (node (lf 1657384043480219696) (lf 1098960780235685910) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1286299) (lf 819749701120606252) (lf 1286299) (lf 1286299)) (node (lf 1515703) (lf 7896071253637961613364) (lf 1515703) (lf 1515703)) (node (lf 5839167513) (lf 138004547862598) (lf 5839167513) (lf 5839167513)) (node (lf 1720444884563640382) (lf 9076626843361478115376) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 140753998102598) (lf 1543577607)) (node (lf 12416508041) (lf 139648178307096) (lf 12416508041) (lf 12416508041)) (node (lf 141300197744817) (lf 1130531059214909452) (lf 141300197744817) (lf 141300197744817)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181))) (node (node (lf 10671480971) (lf 3187075) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 137998776188950) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 6789194534027151147028) (lf 15638241481) (lf 15638241481))) (node (node (lf 118207768879239) (lf 810731500307120152) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322458773) (lf 7895981169550786134046) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 1062946276330831899) (lf 14027432137) (lf 14027432137)) (node (lf 16443662517) (lf 8707655926492527198244) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080563215) (lf 963865988708352046) (lf 2080563215) (lf 2080563215)) (node (lf 516147) (lf 7896107289032050409536) (lf 516147) (lf 516147)) (node (lf 778267) (lf 1107999867945271376) (lf 778267) (lf 778267)) (node (lf 3187075) (lf 1153035865627951152) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 1044936279761125512) (lf 100066161770526) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1728707) (lf 1130504671069667342) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1153049057083326472) (lf 1925315) (lf 1925315))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971407) (lf 6346382606463792283672) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1130504672546062372) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 140747421040660) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759301653) (lf 810737553593761820) (lf 31337759301653) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 7896125284738862252062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704818709) (lf 138001057890360) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 8707800041680603316260) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509797401) (lf 954863187500105782) (lf 6509797401) (lf 6509797401)) (node (lf 2056371) (lf 698140414741495816) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1099008061853302892) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1062950674377523256) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 1153035866164822072) (lf 90119)) (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 1130494775062216712) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 140753326931995) (lf 794717) (lf 794717))) (node (node (lf 1188989885655097350) (lf 3375437) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 7181017131) (lf 117658348077086) (lf 7181017131) (lf 7181017131)) (node (lf 97926681079912863791333380) (lf 1044920335231418382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1153055654153191432) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 13087506460) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 6346391613663047041048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 936838892849070116) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 1153051256911921172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759301641) (lf 900827138327379996) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1130533261190987832) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 9003074047650059616292) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597579) (lf 3260709) (lf 9076734940747651481668) (lf 1597579)) (node (lf 15369412773) (lf 1144024264971190339) (lf 15369412773) (lf 15369412773)) (node (lf 1564735) (lf 1130534357481406472) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 8707529810309797806088) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476787339) (lf 3473755) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 109962840309806) (lf 33538393350157) (lf 33538393350157)) (node (lf 12027736550504451858498) (lf 882790749048438804) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 1044912086343794700) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405331) (lf 7379562404179991855128) (lf 3691405331) (lf 3691405331)) (node (lf 130306960662733) (lf 1130504672680280102) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976881) (lf 7674674279463350894614) (lf 7449976881) (lf 7449976881))) (node (node (lf 101715094446217) (lf 900806791725080606) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405154423445291032) (lf 7527136368864564609070) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 103367511432038389123694614) (lf 1098986071620747332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753864818872) (lf 140748629000230) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 1062977062656868422) (lf 10000343173)) (node (lf 15503515783) (lf 86871619387416) (lf 15503515783) (lf 15503515783)) (node (lf 12819292319) (lf 792718755963994124) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 7231916385199915925512) (lf 794719) (lf 794719))) (node (node (lf 774704907278172292) (lf 3408241) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812916909) (lf 112162400469046) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416069) (lf 738675561106538518) (lf 5436416069) (lf 5436416069)) (node (lf 16040927463) (lf 1044913185855422478) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987297813) (lf 6641602571436743295004) (lf 64324987297813) (lf 64324987297813)) (node (lf 130856783577290) (lf 140754334040102) (lf 130856783577290) (lf 130856783577290)) (node (lf 16577880275) (lf 1153049058022850582) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329101) (lf 918841537910636588) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 9371846808334429126708) (lf 12416622745) (lf 12416622745)) (node (lf 6510256153) (lf 135250333057094) (lf 6510256153) (lf 6510256153)) (node (lf 141304358887615) (lf 8707746005082144538672) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 1153051260938453072) (lf 4764852231)) (node (lf 15637815461) (lf 100066027552796) (lf 15637815461) (lf 15637815461)) (node (lf 9445602264933595545776) (lf 1130537656284774412) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 936823494653034504) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745353871) (lf 3441021) (lf 11745353871) (lf 11745353871)) (node (lf 25841409253391) (lf 116561923440716) (lf 25841409253391) (lf 25841409253391)) (node (lf 114362699776136) (lf 1130533258909286422) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726091) (lf 828743699994705940) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532423) (lf 918817891968114712) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 9371729702649489375262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1098975073886666779) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 882795691616272420) (lf 2023543) (lf 2023543))) (node (node (lf 999886538786652302) (lf 900818892459933748) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 7896161336625625464904) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130533264412213352) (lf 1810635) (lf 1810635)) (node (lf 3285391) (lf 1153051258790969392) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 1153052358839484472) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 954870336271843392) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 1130504670667014152) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 140754334629998) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490004103) (lf 3178833) (lf 13490004103) (lf 13490004103)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 1130534357884059662) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 8707601870102859120652) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801187861) (lf 11544059948) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 7895918115857467949080) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 1062939682415673380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 7674584207470803320854) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 1008913529384468508) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 7379562415175108132908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1130538758749208632) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 6789194543922755797030) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1089541) (lf 3211559) (lf 9076843027138708570180) (lf 1089541)) (node (lf 8412526040113556504708) (lf 963882483530252364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 1130538755527983112) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 675614715594063880) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957888523) (lf 3162467) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238059478307651620) (lf 123156980039726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 936833944576983060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 8707908114877520871436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108525670533) (lf 13691543628) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 9371810764144247308312) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 137999849930790) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726385) (lf 882787995034877974) (lf 7315726385) (lf 7315726385))) (node (node (lf 828746454143238280) (lf 963857187447791646) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 9371900848231422787630) (lf 12416639157) (lf 12416639157)) (node (lf 122060220809366) (lf 140750642962500) (lf 122060220809366) (lf 122060220809366)) (node (lf 208914994790492) (lf 1153051258119880742) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 1099008059235991622) (lf 11074117765)) (node (lf 11879637157) (lf 100065759117336) (lf 11879637157) (lf 11879637157)) (node (lf 17114325151) (lf 882790748511567884) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 1153018270757289992) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 139650191573046) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 792718756635082774) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 6789077440436839301140) (lf 16040911015) (lf 16040911015))) (node (node (lf 87421443301523) (lf 878287699444989976) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322573477) (lf 6715398554930970476572) (lf 134702322573477) (lf 134702322573477)) (node (lf 130856783577230) (lf 1130511270421233712) (lf 130856783577230) (lf 130856783577230)) (node (lf 2007157) (lf 1153056754604359702) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 1144008874291871788) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581241) (lf 7527136373262611120182) (lf 1581241) (lf 1581241)) (node (lf 1549285556453179416) (lf 1044949473161969744) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9408965512754617893054) (lf 936845484885590064) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 1153052362060709992) (lf 9597689991)) (node (lf 12416589961) (lf 116558702215196) (lf 12416589961) (lf 12416589961)) (node (lf 1153027620096901296) (lf 1130484879860072462) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876163) (lf 1098953083654291464) (lf 1876163) (lf 1876163))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169894) (lf 117661971955796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249731208) (lf 1130538756467507222) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 882786895523250196) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900690) (lf 954870333587488792) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772796951) (lf 7084369466302363254814) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916691) (lf 1130538758212337712) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 1153029267752779812) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080612377) (lf 1008905283517022260) (lf 2080612377) (lf 2080612377)) (node (lf 2056381) (lf 138004682096667) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130537662458789992) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 1153056756349190192) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1062957271447289924) (lf 1335429)) (node (lf 10773132750418740527108) (lf 1144019866924638272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 499757) (lf 137997836664840) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 7231754255613330292744) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 15772016811) (lf 112161729380396) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 738675560972320788) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 8707655913298387664908) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 13087653934) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369129474381430828) (lf 7084333434206809341976) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100344827939107644646129676) (lf 1098968479434702884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 747680006213517334) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410069) (lf 878296495940796446) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 9371846803936382615596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 936856485035114564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985321) (lf 1153022670817132582) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 9076870048736472842308) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 963886881576763476) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228243487) (lf 698136016963354636) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 738665110377365512) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90673421238059478307602444) (lf 109963242962996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 1062934734143586324) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7674584203072756809742) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957885309074) (lf 14227767363) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638579237) (lf 7822338305145354944536) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 1130531060959739942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260479536) (lf 1153029266813255702) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 237595) (lf 783720904101576748) (lf 237595) (lf 237595)) (node (lf 106115288719513) (lf 7379562419573154644020) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951382) (lf 127553751547974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711431637323710524) (lf 828759093157494832) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221798021) (lf 3309881) (lf 140753461166150) (lf 13221798021)) (node (lf 12416589991) (lf 116558433779736) (lf 12416589991) (lf 12416589991)) (node (lf 4362543153) (lf 936833944040112140) (lf 4362543153) (lf 4362543153)) (node (lf 140752589668560) (lf 882780298453483528) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1215988393071165446) (lf 3309943) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8707709976289488486540) (lf 117660629778496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 882790749182656534) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 7674584206371291693076) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985504407) (lf 774702703288090648) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 7822320292945868685340) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 1130517867491098672) (lf 6510223437) (lf 6510223437)) (node (lf 7852433461) (lf 6789194542823244169252) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282651873420) (lf 900827139535339566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499763) (lf 7896107283534492270646) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1130534362313244752) (lf 761931) (lf 761931)) (node (lf 17248821441) (lf 1107982273275805744) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 1153055660864077932) (lf 11208351879)) (node (lf 828759099600830600) (lf 94568603549726) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 680003) (lf 747682759824424974) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221927) (lf 139652339056726) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 792723704772952100) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 1044916484390305812) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 878288799225069596) (lf 1253401) (lf 1253401)) (node (lf 65424633258023) (lf 7379562407478526738462) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 882806692436803640) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1107975676206039076) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509813785) (lf 900819991971561526) (lf 6509813785) (lf 6509813785)) (node (lf 2056383) (lf 698136016694919176) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1071986461069115419) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 1153029269094957112) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3293473) (lf 140750642266180) (lf 1335431)) (node (lf 12148121765) (lf 954873077803057219) (lf 12148121765) (lf 12148121765)) (node (lf 12953559197) (lf 1130531058946473992) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 6493920521460625080328) (lf 14832803997) (lf 14832803997))) (node (node (lf 5033517067) (lf 3293529) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131661) (lf 139649520484396) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 792714901499109396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 882782497476739084) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 7379508360984463310872) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 140754334023716) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 8707655918795945803798) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410057) (lf 819744752982736926) (lf 3825410057) (lf 3825410057)) (node (lf 31339772813337) (lf 7822239238048180518958) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986667591) (lf 1062957274601717828) (lf 7986667591) (lf 7986667591)) (node (lf 140753999134952) (lf 1153029267886997542) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 1062963868517138502) (lf 2483200005)) (node (lf 11745419399) (lf 1144031961552699459) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 738675560435449868) (lf 12953575599) (lf 12953575599)) (node (lf 2089183) (lf 1153011673687425032) (lf 2089183) (lf 2089183))) (node (node (lf 95118293049477) (lf 3342697) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511141) (lf 123157382692916) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 1098963531162615828) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 1153022669206519822) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 64324987412501) (lf 6346391615862070296604) (lf 64324987412501) (lf 64324987412501)) (node (lf 14966988943) (lf 1130534359494672422) (lf 14966988943) (lf 14966988943)) (node (lf 1990771) (lf 140747555258390) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 864785690951942188) (lf 1302683) (lf 1302683)) (node (lf 12416639129) (lf 7527172400960118521908) (lf 12416639129) (lf 12416639129)) (node (lf 6510272585) (lf 130852286480454) (lf 6510272585) (lf 6510272585)) (node (lf 1720444884563509310) (lf 1153022671488221232) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 8707908152260916215888) (lf 2617319431)) (node (lf 15637880999) (lf 86871887822876) (lf 15637880999) (lf 15637880999)) (node (lf 106115557171377) (lf 1062934733606715404) (lf 106115557171377) (lf 106115557171377)) (node (lf 827459) (lf 8781532959386884407304) (lf 827459) (lf 827459))) (node (node (lf 11745222795) (lf 3219847) (lf 11745222795) (lf 11745222795)) (node (lf 26941189349415) (lf 116561655005256) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 936833944711200790) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908965) (lf 7231916391796985692180) (lf 1908965) (lf 1908965))) (node (node (lf 118209782161559) (lf 819738699561877528) (lf 118209782161559) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 8264916051025648255006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 1062946279485440048) (lf 15101206733) (lf 15101206733)) (node (lf 16443547861) (lf 1153018272636338212) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 1008901984982138926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 9371846814931498893376) (lf 516139) (lf 516139)) (node (lf 680011) (lf 1130538760359821392) (lf 680011) (lf 680011)) (node (lf 3195139) (lf 1153049059767681072) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188963496369373188) (lf 3260743) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044936280432230536) (lf 105563719991326) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1613893) (lf 882790748645785614) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 9003074032256896827400) (lf 1925283) (lf 1925283))) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 6641530511643681980440) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 882795697320525860) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307833233612) (lf 1153035863748902932) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1677910037) (lf 819744752848519196) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 7084360466799689891884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433429) (lf 936849887965347896) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 8781587017975575740452) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092317) (lf 1008906383028650038) (lf 6510092317) (lf 6510092317)) (node (lf 1400987) (lf 1130485978969063432) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130537662727225452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 1107986671322316856) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p39349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ea0b9c40d082e2dfa0b7c173003a05ba908c4f30a91483e07881328e13185c3284705804602ec854466b8e1219ac382520d8566482e474883f919620fa904c1d301e242a2903c6b70dad48163c58f84a4070a1417852018d5a08ba8ffc38d071209e28fec2ab170947ee2c385fe91c7238c4728842a3f31b9439141eb87da0f9c31b81eaa3ef037401651d18142474406551f58e16151a126c44708960932848c6f52121452e1a1914aa3e711141c751f18d0600b28f7c0f102d947b6334866b0e4547ae3eb8656a3d31a942988708a133426417851d790c622fa41ed1d71079479e35290e2a3cb1ae403691e38dae47863ee88b68437081401d82ab0435477e0788138a3bb028407451db8c7217fa8ecc0a1019545ce1f2917311c1475e47288f2a17f06fc85f85fea383047c8e051d5841a474e368824ca3a318648a851cd8bc647328e7c6330ca247362f38546a3970f3c23641e98c8207a232cc31f08d5195e32c85e30cad472630d9150a38f23ec430c3e510da21828e2c381238723d4427c8db109d470630f907ca37f1f4439190fd889643f28dec57f164546268c488b6a377167c23986b50dae22dc46e8879095d075e0de81d6a3730f3c23247c78f8e46de21f8722a36b18dc32851b38a621bfa8d8c0a1019146be0e181bd0191233646f88cca35b083c148802ca35746648be8086a35301848c051a786e608ea8d2c43f08c9468e0308035230146863fa87dd8fba467e43c9198a33b007c342519b8d8a466623984aaa32f11cc03684aca32b209c467c8c3119d464e1948402a3230fb41ff82d0a31f08343678684a31b42743fa518b8a8a17fa8c4c7dd10f212aa8c3c0831047208c8c2c8df0fed211e4698846a307427445b488fa2ce223a8c0c473095645fe041917d90f223743fa517b851e0c028bccd8b068233028bbc8e71123236c448517587ca21948b9c8f110b145c62158458a2df10343d8516d8c0e1eba243c471090d45ae23984a6a2d320848b3c8dd10f1459600380b696a7081410d4b4396a62d0c0fa8b02a2c701c404c5161831a06040cc8ecea2bf291c0f88a50a2bb01bc2a4515b94b2293c0a38a46a2b301dc2a4515788261ec23a2c7ab0e894556238868d0992121a8a9c4f30a69454631986508e8b1d142ff514f86821a3c01f821ca29b1a3426686d6a297081c0348371047245261d39147905a23744285145851e029c074514381e204d2068c643089e1f32066c0cd00260342851c4472145450630e848d0a6944fe22187a90ee21f4c3e545d7882e1be43da4519837e07a2237c63508dd144e28985d70a3143b630886f3212111be3d487d5027b110c3e64137826e005409e446d88de0f9c23647e180aa12723efc00f0fc21f7a28ec0a50a3a032a869c31b21a5002e005800121d944f622687cea2771a7c24d51398d1e086a89bc56b0275162e2c2858b0bfd0bee05382fb01d11f9e42888550fba1f9c46888bb0ede197436b51358662100a899c329072144c602a8138a25f4454429512d91ba22da44ec7e7113a173a895c29b064144a607881708f9f1ea43e7512791862152892c4790416015c01651238ad617fa890c6770cd2128c2ae84a0a23f15dc2e7511d8d4a14b4251511b8c3a17fa647d11b0dad230646e88c0991b323c64685fea237445445c51198d5a015c24f4875915621d288bc89b222b237c411482b81e2014c1ae81388fd71fac41540ab838602aa876c5cf21da1222889c8c311394446110802ca21f1ea412686cf0da21f3a886c20d0499442e078816a8ac7158c32848138c36204a884c28f06320c1a883c42503a94416097811f0059440e08d812900594406147830683ab187c0ea50ff8c3a164a87ec641037e039c0f550f3837a43ca87dc7a90c7e1c843e650f9883a11a2439c8731007234c40150f1837a43c2405c8c31015215e42b83aaa1ef237c438489391e2224a87ac8e510791fb63f68896a1e71884878c41f03ad43be43a88ab105143b643888df113541fe310907ea1d70f4c0d950e98016000434684870dae439e43888df117143961898aa6a1c71b9438050e1863a434286fc8ef0e71437642488db11cd436e1478302a1b31fc447548ef91de23c446250d7a16a1bd447488c98e721fbe3f788c8a16b105485a50d5a1122382869c41d08c943461e68464a19f0f0c84150cd87f20c2a865c0c103ad432610782110805431e14782d6a14f10a4853481191ca2042862d0af08b120e6210828f0632087c861852b05a50a363ee88390519430e10f842105a1430607081eaa17f03e40f450bd88f611f42ff50bb925a24a401650b9818608ac16c508fa11e1cf285bc6f5056542d630a86f50f6942ce1478421080542c618a8a94a15f423443350ad8846048c83e50ab94a607ec53550a983ae074c2118138a14f0c941c050a58c2a1eca851c1bf02ae07a2850c6a90941427e410909d91ba20b2435c8fb08b21fce3f9886a915f1f744578666a13342643e0509b8116056c0d8509991ee21164658844908323c4420509781e200b284ac1bf03d5424e2b58594a1231ce43da908f918e423647288e2902f23c440b508b91f2206e456881aa11323c4477508787d20e42842c3c12107106c232508188420b4a83fc1bd018a204e21281d68fe31fc440941d5837a04940ea507d837a075283dc0970365) (ReplayFast.packedGroup 6 0x12c23c859b0d6e341c942924b1d1a3df40e3911d24122912970d1a72307460c36b52d58d1a1adc8f1523388e648ca3f3c6b706ea16943f383a8a59b1cac7bf41e9841a091411e81e8a52b3b5c6838e8d038e4a52929c6390b614926320923989e6151a382c6210e0938e671c859b09b212aa3fec8bd11561ff48ebc19b010d22fe238868d247112ae255859d1c72166c36a8f7109da11cc35b8061095a220443c88ab11ba22f43fa92bd25723e0476b9207229a1a1c7b4847900aa494a255d1d70b3612ac7c186b5117e4b3471c86d51ee213b403092550b3e220451288ab077a22f4935914d0dae4af40088f690d0e494c7c051d79c723b5c2558f831ee2018492a917d257112ae45f92cd071212ac76b924924d512ae96684ab1eb638e42cd878f04ae3e047a8868b0d72017c36b91d7257122fe7878e3903124b3496a8f51010e166c35c87ff0ffa218c45588bf106a1b5c91a92df8d163e0c3c78f80a5ab4b5496652c588e64b1296ec8ab0ffa021a96dc4f90dfd47a616491e883d3477412681e8a3f703d42ff458d8b1a47ea96cc59b0dae1a2c96bd2051f014b3671c8f61033e3dc403092cd010d12262388488a5ab12ac12b8f5aa5a7081c11d5291840e1ae4948528580a24a12930c20725020bac93052d18d6e4682967c079041a0e348e9528588f2166c35b920724961a1c9428f7ca59b1ffc43188830b364ac635b9198895738e4255859d25623dc2965c05500594b2643187ff010d44a62cd914d22523da2958c59b09b211cc35b8061095a066c95852b980664ae2963cf810f323e12961c7931f0948c606f802ca253166c39586d71efe1a2c38c923b1f0112ae2cd8e39061a1b547b884ed258609ec030859b0d6e11cc26c91291dae065425551298b36136496392311e1e01e41c29128a58f01842cd86b708e613640bb81a325623c3c962c5a109594b0e2cd86d5061a0a02920c2072481225e2f0889711b62292960c6b924bd4afe05285fea57b1a2c90352bb8dce17fa95cc18d010912ae95884aaa56f439c90352b58dca1bfa8ebd1d70ffd4ace390913ca563166c262887911ba1fd404352af81da05fc0a552ada31a01fa955c8370cce218c45a417d80d205f2954c61d0b2949c68a383a891ab23544618833234d494e2c784a09ef70154250849f0b1a153a44dc05f113523660c98345254d166e7b8859b1ef6236426182751c7123667b8859b1ef6130c71c8f6104c23d4403686c524a63e0c2cf8373234e20dc43188d924e1494e9298f7a8a9f13cc2ff454b8a9617bc2a752a786e645248d3480591ba201242cc8f110b20f92952c6df0d094a8e2be80410225497e103925ea53f0514256525b8b42496a93ac69b011112a623984a8a4b711cc92d52338b4a0dd4919525b8d8a21f492cc37124c5197623881970cb9495e370809891af01b492d926291a7011c04c489f91a6036244dc6c3234e1d043b79275106d166e92c8e391ef609d492b45978b2e17942cd48719dae3d847c08365068a293232ec57d0082173c44d889f11be22ac43888d7091219743b752579ee209847a892571ec14a36036928ca4b7496c41b5257a4ae1b14036859f06e64a7c92a52a19f020d941a28ab6a53f220445588d724e31dbc3a09270a53b1e44236529b83223b5a921c59d0b3e490c0b8524f88f2128243ed24f0959201e06c880710f94a6630f81d2a52f17d42f785aca52b29ac568841f03a14a4e1f583008cc3198432d929186e208ea947c5f50b594a1629884a2a4e711e402892848cbf197c32e865b0b4a48bc1ba888124e61dba946d255249e469a945c06124bb497404251a7840e469a0f4c1e923b94a2633b867900594a1e239837b245e498c927d24f11014a16298849ea50714bc28f85fea5031af48cc527f80c2466293ec7710d0949ee0309254a4f318fc3e752778cb646a293ac86311b122c646f88b10ccd49ce45588d691a3237446852719f021e5c7c2526f840e017c8d3c6c3234d02263728702810f021c0008088a4db11c401b8488a4d7068c89452698d8a46a2933c297080546168c28870a4cb00dc91f5259a4b23dea931c2070d8a08ea92fc2e1047149667b892591ea201840cd925ea4c322049278238a4bf021c92ec7ff24b7218c441919aa4b3097c7b880611ec2067c04387ff10c6220c92a9257a4a63e0a92ac4730d82167c25652538f223e120d7c055035d48a622786430a310b168a4922885770b1415d8402a4a343dc43d45b58b6a20da927c8ab1069493633d8722a4971a2436b524980f23d447b886c500e238e42618059033646aa923c6d7248b459c45b524387123e0a920c2e3047148fe23886950af612222dac863110646622d9c5b30bda16d291ec56b0b6148ee3a186a90d0948e62be8488a46748bc919814aa14311e4850523780ba052c0018084a46b0dec9145233a43a21fa918c1890b422cca917c6c10b4a12b2916d20700c222f4042839791561ff21cac39507e20e5a915c04523b1453e102914ea453081c910522782e2005404c48d39062201e4698806a44b00440b65223840e08e48c68084a4431ae4034823a82fb081c076817d06e208ec0a5921f90664876461880c86d31de43bd816e86cb0da41f48364a43718e42d652198c2e485e3188650a42b056431e85b0a427049430f8594a1f718cc32a4b7f889a)) (q (ReplayFast.packedGroup 6 0x1ffa3f4c8ab0fd122064558880903f22ac40f488b9196222a424c8db1091216e472885a8fcb23943f2488991ca222242fc8f110bd03be47880ee909723c4425480191be20023edc8dd0fb5199e45a8666914722cc33345e1914a1782450c8a70bc1217e45085e090bb22a42f0485b914617821f2c85d07c9202642f83e48fcb216c1f240ef901203ba007c7e5001d1f8e3f1800e8fb71f6c00747e98fd2003a7b4c67b0e013d860de92989eb7019c9404f518c3646d2787c06d24c53ade261927a849b08341264e398416480210dc6930435341e036919a8fc311e43f048c3887e434a09ec7a90279227e23c911c90e311e489d42fb80ee0bea409c1bd102503f60e080fc8e9b1eac3a64299841e0a623e4c7a90f911f2e3d487ca8f9b1ea43e641d1837a07420e9c1bd03a507660de81d8845f082c117449d88f21272251c47909451bb63d686ec86670844199457588fa15d20f3c1bf03cd07b60df81ec83cb06fc0f248378832429224fc479093d126e23c849a8b3718fc95940d18f5203422c2c479223114b6103889f047113d6292849e894f0fe41f98390894312842588f7108e6166c35b85850b3a129c44088ab117a18e427a806d1ea208340338eb71a0e38e412c8f5b1dae492c39586870d161a347be8f7f1f023da436785430dca11e437f86850a5a1d122c2cf7109ea01b47a88f0f1c7209747b082591eb61614038819d08ae2964528859f08da3e0c41b878b10e11286461863909413b5e35b8473248e129a250c59d1c723c3c7b884f500ce3adc0368f5104b23d6c2cd86b708e613042538881115622f4903914d0e561a1c7b48f7f08f2012c17f84a1259e34262b585ac9187161471c8f0f00e2489c7878f7109ea01b47a8838d1f060e147b085850b3613042cf819d166521560a7802c8b0b38e404b8e390b363dc427a806d1ea23c3c0d28f6103423b5c35b84c124123da4025847902ee341c68482591eb6115c91088c310aa0eac1a28f810d52127c25084f30c3a161490f85fea4433dc427a806d1ea23c3c2cd84c100ce3adc35b847310fe129c395859f1efe3e0c17f92cea43f3dc427a859b00ce3adc2a292cca40b0cd49075183899a482211dc6b9040e460c11d435186a2100a787cf0f09ea01ac7b842db89f617fa16ac2d507d60b6a8f0c5e70a9942a607f81ac9f0b01a410392af243e488245fc09d01b121f602088be89eb13d494d8e391f0a3c3c2cd84f502ee341c02380f110fa1a1c34586890d1a3e047be8f690b1e11e409a84a3223a14c4854487d9f0a3c3c0788e3900e2166c7b884c110fa13d40bb912ca3a7178c8c4c5e70a9144b635b9205225a481a7c2c59b1ee2130443e84f5031620b494392df1ec121e63529272905b081c35b8473240e22dc46e882d10f24a7c11d487d9ea2462427a819d1ec120de07891e08fcf0cd409c465f90c620da27ac4f50b363dc435b84731c72130432f81a703423d8478785a1095a220445588350fce4a447a847e79c7213d432f8f7103423c3c2d0859b09821adc23984ad1f0a220445588bd034e3d8443e87e71eb521f612c8e388fcf166c2608457257a1f9c7c0878b1f05197e32f859b1ee2130435b847310fa490c78785a1095a220445588350b3648d48e9524390fa166c7b884c11c7213d402386b708e601c40789243095a21e446e88990b9e15dc919c3c9027147a62f285ac90fb197c2cd8f7109821adc2398f6123d23c3c2d0887d252147a67b8859b0982197c71c84f5008e1adc683807101e248cc7ad920511ba22dc8a692bd24963da47c08f7d08f247a42c7911d2152450a902c20708e620b443c9205047548ce2cd865f04621b541868278a40b12b48cfc36b0b3a05c232fce391ea209747b884f51ec2467c787859b0d6e11cc26085a1095a220445588bd240e197c96c8f82a33f38e47b880f1240a220445588bd233e166c26086b7229a481c95e924b0e563da43438f811efa3dfc23c858f0dca44c43ae918ea40b38e4039859b09821adc23984ad24aa16747c191e1871a05c28cfc2591eb513d67b884f51dae467c8e9d2c31f05467e2cd84c10b3e495443c88dd1132173c2bf92c68b6b1adc2da518984ba38e2406c63b227913d67b884f5101a3d42894c45307552036406859b1ec213049468f831dae41ec90292a0a23f1adc8f044f59ee220342cd84c11dae1adc2398e3909ea3c3c2d084ad10f2237444c85cf0aee15fc2be8f811ed21aa423c804b012e128227acf711c72166c35b8ed709823d849048f69009611e4406820d08e6342412c907b1eb6115c94a911f1f061b44967838d225222dc45d88dd118621e442a84ad075616741a28f810d5248ec919849f24e613d414b86eca23f166c260859f24aa220443c88ab11ba22f444c911f250920362cd84c11ec220347a8928d1f06462446e88b7257a4b5a8c4c59b0d6e467a746c6e50d0920362cd8f6109823b5c35b84731c7208340398e8d1f061b448c48f0f0b4212b4440887910fe22ac46e88c3117a226440685cf255e15f41b58f6923a611e412c91291eb5462676b8f611d1a3e0c3688e39041a166c26086b708e64b3c12c8f5b24123da423c9189225148ce23c874324761c5c3c452098082453487388be9d1b166c260859f24aa220443c88ab11ba22f444c85cf0afa3da47468f0f01da48ca746c5771c72) (q (ReplayFast.packedGroup 6 0x41c2948cb79265a3f920a5c0a100de09a4129826d20163eb4835818b00d21ae494883711066427490e88b7229a40cc89280eb25b2052a14fcf4916f23f9414f8ecb258e4be4134825304da402c7d6906b00d24a441b88833224e4cb622b9322a5f301bc0568b791fca3e2416a803b05462a5497c90330096026499683d320154cb60bb804b1f122de47f2932d214241d422b8343075644bc10b532d87363e2478280ed06822a3c10b8365104e1aa4405924f0aee044a976c69916a643bc24452c7812e12c47a48b791fca4b1c7d692ed201609a413a8f8920d600ec151932d114d4cee3999064a5db0e6c0c58371072a293a963c0ad16f23f9412e825320163e2416a818b05462922647c6c520a10a7e14f80971e9241442d985a1030a296214fc0d3015a0a7c64785b31e9242a49638a5925b3168482852c78316170c8058a87077a050496350a995c2294c0a18a80991f3d242d98c8f14a6062c96c83bd2015323e5bc8fe5191e0792700c2752015323e1f383f30896110416b8c8f0b862a6c56b830f1559323e5258a510fc70c3c524429f96f23f9406980ad1e921f8c7828047034e402c22b81dd25da2a0453f829f06df107423282a787e60b5a14fcb791fca3d240ee845714fe42a47c480d31c02323c153829f06de433c71c826d20661334835436f884e10fc21e844314f229f454582e506de4cd68e387bca5db07940f39285088218f45688ad90b7e2b5a854c0d3015a084c15182d5191f2a4c9608a768fc72de47f2809d1e92018c05680ed007242a40e382691f120b5410282a3122202d440187e296f32de499a489da58a168443fc89d10fd2de6137900b25da2de4782827304ca41ac7c486b9229e1a3c64752ed84e64d048354b79808e4bb47658b791e9201c40d080f120a2019c04c84b104e60964132906b1f5a3e24347912c964b04fc2d985a11f5a402c1ca818b06e22c925bcd33d20a2168409f85b325da3b2c0ee818509822de49398097161d2de69398b78a61b19242a981dd027e4c32998c6410a314be625a9050a5db09cc83592f920664bb425b9050a5db4be49769032a65b208497b9050a5f309cc835933b04b23eb499884b120a24be49965331809609947c4827320d64cc4758803b0d1e09bc80582591f5a01bc04c93431e0a42840d090751e920d0c034821d213e4a429a1c26f201609cc83582651f124cec8a7911511724cb49a0c4c120a14cfe4058826a5db4bb499ec27320d54cee35c9334a5db09647d692ed20a14ce61b892e6a6634cc49979064a66f048c211862120f94cd612c8faca66309647d686b904ca3e24137900b266212c426f905120664bdc45b92f2a667460c7825331808a01bc04c905109824bdc47288211e92453c0d08f04a65f1ccc7f282591f5a414425e8d07110222f435c932d84ca3e2434786d68fcf010c244821d0aee1f9a995c05f257119762d086c106ea1972994c6c500da0b8c913530b80824c2a993c2ff0d9e4432788c5a11e214c96016816101d14c8e0c583a8a60f4c1c8b552c580d64b12990c3b708c94c7e21e8466900f019c7ad82e5100d4c76194835ea63703f401653198be617f42a453178d364ad298ac58f09454c4e33986fea62313f43354f0d9eee3c32987c44108d521ce348809d007a0aa405b8873090d4c369398f831511223e28391548ab7341c447855aa61715f424253098892100a983d11310fd4ace92a859f25654c168e990faa60701a4948530186b2164297fc2c90cd53e161bd85a31f094bf630b8592a5f716840c58a58a5f322dc97bd1671a0d4bd63219094a5e71a3436b52f18c3214ca977d1130ba54bb6683868d25d7459c45b9206a5d31b9445952e78d1a08ea972c68b0dad48ee01e923aa5c71a5424452e18e66128296fc7c523f14b66570814515894b5e02592cd8d3e127a963ca4f02862b2a296c2e10a594b0e20f907ca58311040f24f118b3e3c42959c87f22261742957cac5028e2b82953c32b01f94a8619780fca53f18840e9529b8cb6121a94cc80501ad4a562f786509eef16842d18f76a50f127c24e86a90b294a1631b81e6a143163c85044f789ee02aa940cd031a0a17fa93dc58f0f4549ce32081e6a4c70dc41b98f10a4c31fa441a525b8a12121a92cc071216d491e03292c0a4871ae411c5087a10e119a91dc50922a948be3d387430f4948b60339138a44f446468352238d4a127a910cad115c6487e3eb846ca41323cc84690b4a40318dc84a519b8fa2195a8c4c61b03a544ee2f68594a273341c362911d85c24466441865f0471443e8a8863323c1434e26384bb1ecd432e3199210a18319042279094a16f05b40b88447214f190484a50a58f2e11b27c1d1510c6646227bdc4791ef53e0602f92229eff13149164f7d8d724b827b8c6bd24c123c602f92a691cb01b492d48df841a443a46ec417216d13d623c84f491b7130495e48d980b64b0244dc3731135232e02f88d8916b017c92f466180d21982459c479247522b60369286915711cc91748a980da4962453c2052271229631090ca8433081410c4217840a085a10ec2050439072e0db81ca890b11c4242448b88e2122a446c39d214d077e0dc81de895b11cc2564239840e08e211bc207046d21f622590c0895f11cc257486d899a21f240ac86d10292176456885c90c722b444647ff90c6) (ReplayFast.packedGroup 6 0x2147c087f705ba200488a832105364d047c482c11d6202749a153418682085a647d38b1fca3c140318e81268e402c0198ecb268241ac9ad87f70fea099c88a909d1f12323c1a082dd26954e0e9c1906b1e0a018c74093472016064c0198f7f20a14e0e9c58fe51e0a018c7409347201600cc765935b0fee1fd488a909d27060b74647535b80c63a0402d935a991f4da47d680631d023b2c02d8c8f04714e2e78280631d024d1c805819326d23eb40198ecb00b601fc3fa909d191e497a9c4cd0720a14e0e190826705362d4c7c453479e0a4d1c83593831fca4da47d686b900c63a040198ecb00b64d040418397117a1b5c9c2c68f04c63e2296cc6ad25b14e0e9b48fad00c63a040198ecb00b6491c41a8397032a01fa9a3c0631d0206540318e8104d63e240198ecb00b64d1c9c0c697068e01fc411821ca6d34da4835938300c63a040cc93808fcf1a643f35381a70a3e247659369270241aa9c3c63d21294e169b4825520d54e0e12f900aa703018c740803500b601fc3fb911526ae41e683c9074a6d34da4828537f80a212729bec4c523514da60318e81098a1adc765805b2342018c7408083010e00d40cf93691f114dee347933a8dd71ab402b84a285331bac14c536f8062016c0415071a6f24dbc3fa916720e14de60318e8126ef0184828536fa6de4dae0318e8126d6021a9bac03101054b6602b924ea0e34dbc83892d920d61acc8cc9050a6e701740189371917a0e5c041536f80c63a0496c84d920d54cfe99f821ca6db13f4243536b80c6066c740536984a2402a9b3c58f11b641d29b2c69f09ba4d8296cc0631d024144261907120a24b647f2936526523eb29b2d07120a21af40318e8104aa468c7c4536380aa42829b0c05109e94d7e44588a0a6bb018c26a8e80a4831afc920535786864d5a83cc79720f14d6e0318e81033e01fa96cd2d920a2018c2618e80a6b31a64243518180c6460474053578d2e087296cc0631d024b64758935720e1496e34c925aa6af41449aac6bd26a700c48d4535186520e4a9a7c21d225f44bc1d3533fa67e044a9a4c57d25d94b66138900b2692096c7d680631d02017c1338f89006a414496c925ca69b4bdc3fa52d980c63a0496c84b900a240ca9a5d12b042d4d2603181991d014d1e3cd9074a68b1af40308031268a466296cc0631d0212c425f84b925b14d168be8080a687071c05a525189fa46649288486a67b0194975533b80760a8c5a9533380820d0410e532f8b3a12ba97cc06906e24b4a975c09d0a59478e03686b90d1a12dc8f1525388ae0eaa8e8c043096e474410e52218bc616c28edc15301f9474688a88b9240d44762b591da9c0315ac9294b798bda1942592c0430d324c341a088770fd60872031cb791fca41445928f8900c600bc0258047008a40cc7828eb1096a15f415192ec80c7018c8288b25223a41ac7c4807116f23f9470084b1097612d404c90652066068434f924f1e0a13d475882d51ec20a8c8cfc1c714c138060319051164a44748358f8916f23f9470086870d321a5c819907509c24bac85082611e0a3eb401f919f2442085a8cfc29b05463ac427a9065245a192476591d115c5380688e906b1f124be4997919f206603c40218f05261a21dc3f5821d0682380297cd11d20d63e245bc8fe5066a4be40bb81a1034a3c14805803f08ae07a410e530d8afa122297cc071013209842708fad2066010c10e9221a5ee20828cfc071261a20bc43d932f2066010c97c88770fd6087491082611f5a01b43628f0f233e12b2910c1a1034a4882997c4e125d62ada986c07121ee445497c903309c24bac04c821d034200fc78252f9808612242bb857d1e0a068409c52eb80e2138404c82750342488680583411e0944767c486b709821a3c88e922120161b5c45c88b721ee44548b3914f1e0a068407887e720664bac19a83430272163c83a52eb843a00048cc511d96f23f94017804b008e01148198f051d6215f4151911ca44306943478071013209747d6806d09821adc0389221225a40cc0789332964b4144031826d20d62c94134900a964b2c941298fac964b0124260807100da2c9478281a101e2026489692210d1a40ca592c0490d6e0e6c2608b791fca03fc8c190330d5a48849278457164a419427a8eb11ec2071c535522196f23f9426f933aa23b13349764b2589a61924910429f8682453c0f4d12f0755052e89383aa80c741447a4814b1d96018c14f8eb10b4207a45928fad04c241ac12986b709823e24256868f25d52c962d08063008a2de47f282e10d8a2c94835911d0b4212b494884b525b34194819869f09e92c9636284c1223212b20f4c4b11e921684765806303d241ac35b84ad110222f4592906509be45348194b259e924c3476541e99e923b2c271930d20c9052e14f8eb11e92052c7c481e909622c947d6826120d61a3c828806b0b421adc97584ac964b025c828823116f23f94592827520d61cac838932f0a8241920f4cf49053e3ac40f4900b04ea41ac82885b309824b1e2d08ae0a523168425d84ac83d33d240a5929110a2427496381e920d609847d68f0f20a107a61cd806f16f23f9470186d504f207a496c52c780de2de47f2836b06e23eb41309327258e41aa948d29106d64be41b8906b04c23eb297cc39b00de2de47f286d504f24b6699392c78e56)))) (q (q (ReplayFast.packedGroup 6 0x2b14192839d27c5195632a93eb1686109430d8929125a426c9e953eda18a1eca9f5c1f915c54fa6121838e966b0f4c59a46558caa0f4c5a153e7884a186c83e8123156d4f9622c90af0f694f8e5358ab7084a41fc883861b20fa2b7456f80ff0c164e729f0ca6b156e441c3ab8ade8cab232432a83d3164d4f7e431850ea7bb0e049edd1c30f7d4f660958594a7af186c9e953d58de6143a9e9c81320fa013405c811700594f46192939d88264e743d951378022007431885af226e06aa9e7c6a9093d4f3630d907ca77f42243e053a98ade03f2464d3a911924efa9e5c61b27554f261e693c5811606c29dfcae508861f4c9df508fa11e1eba9dfc41d27730f4423448c9a7524ee49df88c3278a0c3446453c795c607cc53548c995c618bc21d81f3154e29ac387907f0f822b7447b85570de623229e2c8c3154e107423283f10c5e10ec38787c111e6423457181f3278a4f1c9e486f315b94f26571841d08ca0fc4303916d0f6a1d3c20993c3156d4f1e38787c111e642345aa86070de61ed48b684130e9e4f045a853c583e641fc53553c382460d8a9e0c21f06c14efe1e893a8a6ef107418d9376a77b15ac2d753bb87a211b29dcd3a90fae4ed29dbc55f15b94ed61e8831f08d94ece0958362a7631c3c5bb45458aea1512828c66d20a14ebe30d93ad8fae4eae3198652a753195452951cb8fae472a9d3c7d7078a11b29c9c757273a1ed286fc443161b1f4c235465583ee07bc0fa8a6b15c62b4483f861b0c662b74586830d06362a9c32a8ae50faa194a32ac4370c3618bc38787d70caa154c3798b77a1be1f02586c1ef14d607dc5718177161a07d4568863327262b945bb870f154e10fc3eb846a96ef4e4c572861b20fe2b743eb865508d611b42a9843f087a0e6c5538ac5028218bc21d86110de61f0447988f511ee23e4846884f0fde206c3da873903be0f5c170837c96872a040fa8a52961b10742128b4316ee07ec0f88b0c96ef2c9c0f78b76a74b18dc85153a3a4160aba9d0c84505dd4de63b6832526f14e7e21e83b908d14e7686e8348a7370fe4169539988ca4e5e1f982d2a72b02b40e5539388861f542355391826241f29c7d0d50f654e3642e88f8a6f3471c3e15377887e11aa183c43f060d4d9e30d92c2a6bf1db43df51ef8fae420a8d1c32510b146063188652a2fb4d7c28750a1881e182c0599097821e072a841c6170ca5218e43188eaa0eb0b44838c2930dfd419602a9222a0a319ec37f5033887a0eb4841500b8876077c3df813f0ece0e4a7f2c23d06013c5e30d90f09c5f186c0eb43b7887a0edc2344e2b9e2e38bc036806b1c5538be78b8e4300d238ba78bc05d00be018478b4fad80be130c362808522fa12b27c4c69926753c160d091ee9d634d5c1a1912e9d03016c03f4e059046021a3fcc04326ae43bc91f4545809a04ec0de81cf0bfd14be03a909680c7460429787f920e2018c7408e051c0615142a18eb1005e00d401b80331f1240cc78286a10b1a493a758ceb120e21fe482880631d02150483284bf26f2020a758d0710ff2460482880631d02150483284bf0a8615149bc852f1c0a380c3fb87f521ee44548b38d0723323eb432d820d00ee096c12a825f1fca3e24805933b006a4d5c5a9821d1d6241d414d834101423c1402690a12066121c27e80cf039e42f42ff80f50059462e3628238a3031b84297506ba30e4cea297c0631d024ddc297905081e703cc199452fa0d61adc0318e81098a46040178037206600cc78280311d6246648d18f890d5a018c740906b098a1adc44188810ffe22f42978355271a4d9c8c586eaa71b018c7408177010d14be8d18f890d5a41ac3fc907100c6381470192e520ea0d742c7822f0dd60b048c5827f00ee14ba8c5c22f018a04da297c0a108f2082c01680f502361bac297851f231546060318e8120d6131435b9180a64f01dc993538b8d1e00d43fb87f5222a4274453821d24864e26207828526d1468e0318e8120d6414426286b723454e1601a918726f54e0e31e8518a6d7067c04353698d72017c92192d3064a4d76218880985e22114404535b8d8a468a9a3c19324b94b8e2c092e2a0f300dc7bf4ecb8d721b5a3fcd3691f5a1fe4819934700c63a04765805b006e020c1cb88bd269641ac3fb90f7247e41e29a5c6b922994d1e0318e810ff240cc25c905091b3216441d82b28ff34d1c75888d920d64d94832935d0ff123660318e8109b21fe69b593691f5a018c7408ecb00b61fd41cb909d117a4d6c83586b909b223649a592d31fca4e143fc900aa6b71fd48b393471d624da47d6936520ca4d749c4534b872e22f49b48fad00c63a047a4c6b909b21b5a3fcd3691f5a1ae43fc805506e23d2436b80f10d0e1a3c3458f8920ea0d742c7822f0dd641fc09d534780c63a0401893691f5a41443629343898646a2979c033099e4c32647c85911c21ec23fcd38b1fca3c143fc8c8f08a6018c74093472016064c9b48fad00663b2c02d807f0ff60e5c89388bd26963e249a1903304ce41ac35c84d125e54d0e02b93431c714d2e3fd912700c63a040c9834107554d0e19a83aa8ff30a6c64784531e0a018c74093472016064c9b48fad00663b2c02d807f0ff2211c9a18fe505c20c5a9a1c31f191f4e0c32d8f0500c63a049a3900b03264da47d680331d96016c9c58fe5191e) (q (ReplayFast.packedGroup 6 0x30940238091197627060848b12937312e46df49978fba0fb41ff82d70bfa07040de85eb0386449402985390e4e368c6318cbb0a1a0aa44bdc1c716951f760e081c30fba26e4105912528ce00b44cb897b055251e24bdc5eb0bfa14e41ff81bd07ea317c6fc89c1060634e417189d9016625ea4e0c2550e5637924cbc3ed07fe0b5c4dc81c30382082c016866f045e06f41fa81bf132e25e484281f1138126e63ee83ed07fe0b5c0e083f5038626e4a3f8303041a00b4a318912a8ff51a4a3ec5fd0be61542a3cc72718c5518ea3c946318bd51e615182a91a1d323664682e505c234f2646c5fd0be617ac2fc8c7705c63232a34c1c3037e03a24dcc7dd07da0ffc16b85fd03820fd42f581c3037e357c6238d6319ee51a4155853908f200b410683031a4226e417580e918f51f761f683ff05ae17f40e085eb03861f746af8c4728ce33dc15594690a7211e4a3bc90f005951a667b82ab0382070c4e2850b0a1a35546a68479005a0834338849f09be137413d5467988e357c2fe81c10bd6070c1059125005a14e46a6850d12651f761f683ff05ae17f40e083f50bd6070ca3394690fba0c04a3b91250a7251e46218c37189e314c0329139096e12e462d826d17e951e6154947d137151de1fa83ed07fe0b5ca3387dd060251a42fe81c10bd6070ca3c82a928ee26e401684790a7251f64e2850d28f734a41708c7ea8f3310c61b8c3f05c20a944dc547787da0ffc16b94690552243a3eed46907da0ffc16b94670bfa17ac2a085370a8207040e1947705522714a39850b08f244946988db3005a1284362806d0ce2086c24f882109621f72a3bc5410e62315aa3ad18d010527160e081c3138a271c0165473a8e6142c2838c4ea8e7315c2868d96a8d30fb41ff82d70382070ca34802d18be082c68794718546243aa34c3ed07fe0b5ca338d3918be17f42f584790a72367c6dd803d0d8a01b4a348d0f05461a644e38b530a1220846e9909d24be150464554699a7236ec36284791b3e00f4a348de504da3084a37c4b9235151a669c8dbb00da1b1423c8d9f096e51a44409198a8d301b436281c3037e20d4923823919160b7407454678382070c106802d08f2519c62f8d9f1b7600f4a348d0f04a609546108de528db1344a35c6b7235151a61518912a8cf17ac2fe84790a72519c2f585fd08f214e415286f3138d519e23c94670552271c2868cff04aa1cbc6cd5467987e09543978c5aa8cb318c3958c46937307040e189b9136e00b2a31c2a5187d21fe2cf887f24a9518623e85aea8bf1a943518590a8bb083c10683008153187c05480a10bfe0fbc0eb545b83fe0804522545982c6059c016545786ba5132a2ac4470c7a05a428c5453888e055c0f253ad8c7a05640f343d98c7a056428c42b7888e05940f242b1856e0f641584b4394d207cc53f46558caa2d0c9d653eb84860e529d6d3ad15a13f86188870f1fc1422e21d908a8cab4eb4540865527d62b42a1bc409061e50daa28c6a30e02513e33d8764a89b1aac117544b847e09da184c7790c761f2a182c30907e60c12a24c63902a616c2a23c1251ec14936211924ca88b1de42cd5437850a0aca32ad3ad0caa2b42a1ac23d0729195654093ad286a1954a1b53d3a7a61ed2a12c787284950de30d940115c91956540842d28720f4c32a862f156e2a5420391c90aa6157c56e94372162506c5bb8aa70e1618443da88e111da205c84487f30f7e11643b3839d158a510e11e8445072a129c1859441827e034c0ef543f824a164aa1ec23d094e0c0aa1dc15d036150e630d90aca86f1bdc56e543594d607c4568540f88861f54a1453c78eae0d229d6d40f150219549d693c6a1c310fc87053c7a78e107c0dc83d115c62a5430386f5082e1ed447088e9107e50d4553843706220a14a028859055e02b40e890f3024615943358add156e155c19b9004a86b0f449e3841f087e50aaa19c43d285950c63eb9180a75b195454a86f528624eb2a17c43f285d50c630d8619019a19ac5358add0fae02cc759542f883e50b61e8942ca80f0f44a03542d8fae11a2a15c31d08c9505e317843b0eda505aa14c41b078611a2a13c70f284550960af8392a84710ec31787c0a84318d4329540389f602aa926c12303a14286379855716ed205620a90a10eae205447694028ceb19d4926541f887a1192a0ec6110f69236614288d8a8370c449d851c3a3861f0aa0bc1470f86422e84581dea81f2a04a0787d7282d506642c883b055d505e52981f715c5503ea07841f150219549cf8a5303ee2a545718ac5079e186c78b9181086611b423480ad15c20c3418e84430c5a2a9c57282850e1e1db43e188f321ea2372a0ac43f28270f14234540fa81e2a02a08c77b0f95503e52981ef14d50cee19d81caa1b3500c86c81caa81b185c8c0540b8fa62dfaa04c0ff03a1501e20f8468a80b0a1418882b2a8071be430887b6a80318d43e886528baf18442eb53ff864a4ff63ab939ca7f711641ee8348914709248f947e98fd2228a9fcc74f106d4fde21787bea64310f4990521f87a2487a9fac4130eae1eca32ac65515014fce1da8464a7e31c3c87648c9843e0cac1af46559192195456853ef8de61eda32ac1f10caa29aa9f3c21f06bd4f8e38787c0a7c30ca41b153d390ba23aa32ac1f1084a4fac30d8b4320fa4f9c09193e10caa) (ReplayFast.packedGroup 6 0xfb425a8cbf05a233dc381869909fa121c437887722ce1ffc67d8c091d6e331c6b687951a9133ee0df84e30ca9331e0308cba997f354423c8d4d007a12d412a826b04da34846a48c0900da265c65dc19f0109329e058820b07da0ffc168867f16971a6c38049c18382070c9444997899e1fdc3fa90f722ce499475b8d690f1a35b24bdc6730e0d04060808d4d005e02c434d83ff07da25ec37289971812012402382d119ee328438186990afa13f424588770fd609d49998d48932f25ec36380b10d36005c00c86e50d0a04046a684cf1aa2475c03084cf0fee1fd487b916724ca49546b487431ad925ee0808d4d12f63024267802f01620ffc1f6899700a60b4467b869923ae1fdc87b9311090d265e0808d4d12f63024267802f1942065404387f721ee4bcc32d946f1aa125ee0808d4d0bd617e40238ca10b2615f41308d6307fe0fd4690830328d231ec1758aaa820302c462383ff07da015c16881008fbb20d444084ae82030154650804b181206543ee810090e7167c7d647dd8096302434d84b1091e35449a280891ac504060258c09020214de291866a8203355426a817a81631f740588d5f188e04046a6804b181214dc2618d508fb7208c03f45378096302402a8ca1032a015c67b8e05043504060588c471abe1f743488101055633dc024805318123284267819525e64b2443b41018bd617f423f85390162311c6af850d0fba0fb41ff82d70202014c29b8225170514de65081bd169611fc68b41018bd617f423f85390162311c6af850d0fba00bc1f683ff05ae04046048cf70a1a1a4410d882910ea133c2434101837a2d2c02381c7194102c63ee83ed07fe0b5c0588c5f020230840249463008e32dc0de919e82f706fc32a410181621f740808d9f18be00bc29b8d0f00a605ec6f2946d1b7505ee6cf84cf1b3e14dc6878cb702f61fd48b38dbb1a0e095469c45379f1220a41cb8dbb00c212e40414101805e015c025805528c6343c6108cb7020205ee0ca8087098636ea080cc5f0fee44545a9937b26821a5c6f28d850f3637f205ac3ed037a0fec5a58b99021e04045c183c706bd02c63ee83ed07fe0b5c4cb80b102f6025405a410193822d2a05ac5eb0096011c2fe853902020aa405a850d12f621cc65540b58bf217ac02580470b260aa40178cbb194e02d4a398a96816b1a4c10282a91b264cec2398821104a200c2a08c7f013a019c05a8a99020a1f6a0bdc6f30162265c3ee83ed07fe0b5c080817b0a6e3054154802f10e632ec10d8825100631942a08bf698cb027405b48738bfa17ac23f84b50a722e4229bc7dd01620fb41ff82d7020205ec2fe85eb10e611fc28685390a6d21ce60884dd0e5e307229bc7dd01620fb41ff82d702020aa454b417b85520fb41ff82d70bfa17ac29b9467183104065fa804b0092011ca31872f18b604043cb8c6a820330e461f8c4f07da17ac1fd85f918ca0d9c2cc8cc6816302c462980b10fba130c017806101061fdc87b911502f630fc349810082f707040e1912500a6313c61c869125e50406a318b53187d02c64cb87dd016205ec65f81010e5e1504643410180c211cc154802f013a1cbc4398d9b00ae01546858cb3040a086c410882510521f6c4018397016a040403f4873897221ca65fc72f1b6d142e26b8db682f717f42f5853701620aa41f683ff05ae2a5c285872f1b9d02c615487dd005e0fb41ff82d70bfa06f42f583fb02f6084c1028693267620844148397197e33ec29b8d1d08e60184835807f097212fc6cb8dd900aa0d9c6578347168e2e0c05881010fb534762fe85eb0a6e1a4c99d8829072e20944018821040a0aa401783ed07fe0b5c68e807f005e06f454b8a611222142ca3980b100aa1f6c0808cae9a3b001c05b850b1b6533ee0bd8693267620a41cb89970fba00bc67d906b26de01842a08c8099f732fc26183ed05520ffc16b8dc304260fb42f583fb0bf2133c6c9805506ce32ac2ca83470afe2e1265fc693267620a41cb882510060aa401786f3016e001c835807f0f36130c0cf8d7a9627130c26a8db282f70aa43ee802f07da0ffc16b85fd038217ac0e1817b16264494029822504d614e465f8cfb0a1a35dc6948ca70326017c03f87f5213a469c3c68daa9a2f17ac2fc8d1699f706f45a58b830bd617e467d8d17821e164c5cc4cfb994e1b842678b90997f17ac2fe8539037a17e42cc86f317062d2c5cc8c978eae043c65f4b1380fa09dc3ce8d1c82f733ec4cb82a90fba00bc00c85eb0bf2095464b8c7328f205ec04e8b130fee200405b84fd0a1a33fc02a869f09ba21c48c7875b0b29325e2a08731094105ee67d89970d8e1f74639809d02f61c648864b13805e067c740417b855200bc1b58b130fee1fec4009127016e143467f8055192e05ec1d383451a3a1e5c68b4cfb84aa097c67d48738a1a21caa3cc3ed07fe0b5c2fe85eb0a6e1284a33c50b152d331e2c08347170932ee65d80570096300265dcc11009233fa4dccc4f0972314a0bdc1c1037e05dc0c9817b19f6331c1c2816a932f1f741f683ff05ae265c39389b8962700bc2fe85f30bd617e40cf807f00c24a024ecccff0972340a4dcd4631a261a4c631802f043620a41cb88751372012c02a8c251976063403f80611b7d25ee0de897a9373318c01785fd037a17ac29c8da30a1a2d2c243848b1372))) (q (ReplayFast.packedGroup 6 0x342c10591250a6a13a46cd8b5514322874057802d00a632cc24291858fee020a242d0f70fbe04142424bbf98b630746e78db7255a018425f80310bfa07040de85eb03864b24685820b224a14d42748d9b16aa2e4450e802d00a608ac6598bbf020e043c040918509094b2603084bf0062496a956c061097e00c40e081c30a12366c8928d0b24b749dc83549b9899626e28ebc2d10cd546363c083928327064c1a08b1e9b5f0d045474c778d360fec2fc86e50d0a1e6c3ca874c9853020c8c6924093b3017c956924093733e24877925a8a6f0a8c5464089800e14dc6db80070a6e30740448de90d7a316c01893428a6f14dc044947c915f310c69e8d2d100e31da29bc3ed07fe14dc168808907ea095418194688b0300c401b8c4e8a6f022405885370b0222bc2ae805d07fe0fd4614830304be36bc12a81bd037e157c8eb89b913b20a8c95cca9d23e329840f98a76a3af42c45684daf87da0fd42324c2998520fb41fa91b8985301743a8c75117370c4c1888a928ea31d4454648af8cd602c23a8c3151549160602e808901621a6c5fa866b0e021b8c0e181c10cfe19f401685810f2e30ca2c0cc11184a160427e8c150d7a09546148695007a11c460082052676208441488af10ea1d442454581982230a434a8c2507fe0fb41fa85eb07f617e4602830305c651a45fb80651736014c1358bf90b320d8c2c08c0c97373014600933b213e49022c0c581068a2e6a4c3c3b306c5022605886e5130e2d2c0444c97806a00c461f40898162261c05b800700ba316c60e8d9b006202246858699192e41ac0308db6992f12e46db40899b5e1a9c64b80889d1b014ca2b4c97837e157432a498787fe0fb416889871b5e070c0e09125037e13ac32a49e980c245fc75b49878d8e02c437283ed07fe0b446d785f307ea27a44c387cb04aa325a4c3c5f90d8e070c0e083ed07fe0b4489280b10d4e082c37285eb07f61e5c2c8874d130e1a126e3c9410b7224e24c3c0190f2e0ffc4c34c9787fe0fd43918541060127a61f683ff05a236bc0e181c1224a082c2f585f90f1a1644110802d130f430c0e081bd02761b8451089e9192e261a6d7c1c30382449461c8c15096a304261cc4cf0986364a003c0b107fe07041f681c3000e30e46d78dc3224a0b4405b4dc39b8613442628d929b87305425b8c109b5f001c6d78c19097a30526d7c4d9000d30e6003805d09b230e26d5c0b31519369ea358d778e5636fa05bc6a5016d35a63998c569a2f17f42f9854698731cac6124807813a201a1acc7331831001e02e81c103860d640038bf518224494600937b222a22e40e181c1224a300434792071829001e02e8007189e30e46d791d70fea459c6c98eb711b636ac3c58da6987300c445c88bd222a0e5c9bd8087010633fc0cf805f1aee0944694400780ba02c41ff81c107da06f40e1912505a2001c61f868f006a345c45c88bd222a0e5c10e8087066a05dc0c48195187a30e46a4c055241d345e0e181c1224a30fc347920718a5001e35280070386070489286a50e561ccc68984a1016f148c044400780620a8c9bd93850e5620940038061100602dc27e87030dca36fa1acc35900b91d0e03084ac86b30d643fb839721ee22f43a1914c86b3475c1ac496f838206f4029813486b325bc5fa8c0d06b21ae4602825118024dec41488750e850d6601e868d038206f436b918311722fe487b9115091248fc7c48577185230041ac8053027525be34681c1037a25bc36b9183117222f487b9115072e4dac5fa8bf9007a3e24244923f180215dc614805319430d7409d496f8d6e25bc3fb936b182925be87b87438d6e1ad43a1494f8dca463a080cdc70202372a3a1cc151b8e372c93281018f16370a02ec0b1188e04046ac805d1a92253c604803109b2067c04387f7072e43dc88a88bd0e8611e46a68d5112d71adc8a6474392d63534346923f2696453468e8d691a421ac43598d6d0d461d0c1068e8d1ac525ae0e081c3224a345c67b802d0d1e083436b86b91a41253e080805d129e254e105820d04f1253e02e89531a920fb41fa8465129d254e0808d59016205ec26691f12571253e0ce81c10386025c4a780950059253e0de81bf129e254c0f88962905b11e4275405d87a607040df805d02da05ac1c485f9243501760e081c3199e01744b58479105a00b41068d2092d707042f585f9038635349648ca10b2615f40bf896f12d600b2964c1c1037a17ac2fc8135260204ca416cccf00d204046ac80b100ba4ae40e081c308f244940168cf70d1e23f44168d50a57312c426684d3251335346aa8e818d4a329a02ecccf0202356402e8d211d0213642668c0923e3012c6a64e818d72381436b88b9117a43dc1cb8e811812467e0c4808680bb09746ac802f199e17cc2fc8c0909b2062402e8d4d233e35b42d885a314b1467e04387f721ee48fc3c78d6880bb017426c8e05005e015c02a8cf719424ae43fb8397222a22f410e83471ad234743c78d6c9d03012c0238d4d10da3282702c68d0d1e353402b8cf69a3b1ad436b4d1780ae015467b914f194133ee0e081c30d0247c2653c523093d21be05885fd0bd611e4337867d0a6a1bfa080c0b10bfa07042f581c30202329c016847910de14d433e8cbf8d361bfa437cc47038607040808ca7005a11e46a6803d1aa219f4058869b07fe) (q (ReplayFast.packedGroup 6 0x123e0e081bd038606fc4878a7714c2244c01681ef0122292201ec05d0162001c01e886f037a06fc247855f257126ae0df8655169202c4003803d10de0ffc1fa8b9313560c0a5c9c0b1000e00f443783ff07ea150418089ab84c226aa5a4c00700ba0fb41fa9469186e2d241708c4304ba11943a84b49838206f40e181bf122e298c53c891503de00b40488a4a938b06f40df8a9314ee07c453049b996862b624d5cc4f18b612dc629408981620fb41ff8007011201248eb40b59356133405a49ab9b2613046cd40b5896a36da044c1c103860224057c66f0ce200b2044c0b1000e0ffc0e083ed038626ac016867d011209b405a4089838607044d5802d0cfa02c438180af038607044d5802d0162001c01e886f00ba17f41ff83ed0be60fd4168825304d227144dc8d931a521adc036808910de34a42a092eb18fd271669a8db70d8a01b44e2854125d6321a4e2c5fd07fe17cc1fa808893730ffc1fa89b9060651a464689d7096e35da4dcc3ff07ea150418089b9096e34b464086b9267926e61f683f513ae0c4c2328a06815f070c0e089ab005a19f40588007007a21bc1ff83ed037e313c629870305a209b40578c5a935702c41ff83ed041619fc05a486f8d4a012c26f8ca68a13168451b4089860651a42a8403d800e02241068b49007a02c468b86e50bfa17ac29a805d07fe07041f681c304ba094c168886f0a1200b433787028a1312846bf83ed07f6011c657835f1b5d00f60038089041a2d2402e89ab04c2094c3998d9b1a1636dc284803d05461a645a984b321de121a4d5c0070112017413089b890df315c15184a0891f26ac6274101877e057c8c6408987fe0fd40e181bf0202022418180e881130174044886f138a123a505c5fd0be617ac2fc8c5305464a024c5cd350e5634f2247c7331b6d04061f683ff13160b44044805d0162282c2478c8d020215345c8937b105221d48f3923b28f52e4664382e11a69153667982e118e5123e1ff83ed13160b44058848f0ce219fc380448f8112017450583f507fe0c041f6898b05a2001c05885fd0bd62d2429a848f0a9a2a341518cff0992342a2a6c5fd0be615325a4c1c1038611e4025802c891f022450583ff10de0fb44c582d1000e17f40e081bd0bd6070c29a848f172200b22a6d2750a99282e4378c5293731ccc62d486f90de0fb41ff898b05a20224003805d016217f42f589b91a2e27145a48535141612f42598d9a941706f45058b91812a2d2e56e8a6b01662a52505c1c10386282a5a4c1c10386012c505c02d28e21ccc68549c581621b941f683ff13160b445a549b98bfa17cc3998c5b0202151a4d5c2a319fd262e0e181c1224a17f42f58535000e02c40e181c104160124016867d12d31a9c37f448f800e0fb40de83f5037e314c6c98509131626ac0e381ef03e232ac4b48a0b034e1192044c0891b6502d61688702815f12dc32a40899a62001c0e081c3037e022407482dd015e44946cb86c500da08e441a826d1102373c25b8d06815f1b140368c57000e01741ff81c107da070c16884a10546243c4898239005a20bc02591151f12365a044cd3118ae001c02e83ff03820fb41fa81c3060232141708917122a00b402482d10a6e1282003c089016a30646d980611372017462b8007015e17f42f98547091e49a4698825524b61282247c089016a36cc60c805d000e02bc05883ff03820fb40e184b90202365c89282d0816b02c402e8007011202bc2fe83ff03820fb42f981c3016a13f424789b90a8e49d41689125187209544e285091b2628669348d28938b314c9348c42937307040e18c97224a1602247c0b509fa01740038089015e02c42fe83ff03820fb42f981c317ea1424608912505a24ab205ac0b100ba001c04480af0d3617f40e085eb038602d42478c01224a14d495a8d16891f02242fe85f30a8e0fb41ff821305a201740588007011202bc080c69b21c502d6058805d000e0224057869b07fe07041f681c3016a12fc2658d93224a0b4408090e31b7d04062fe85f323e902d602e8089000e02bc05a8c5300c207040e18101187e44942c08c4f090b020c3fb90f724ee121a080c0b10d3601741ff83ed04260b4439690e318c502d602e8007011202bc05885fd07fe0fb42f580310202084c4dc82d1016a14d46c9927526aa368a05ac48500ba04041f683ff04260b4424789c51722015424880b5143232aa247c47907da0ffc10982d10382070ca3b83ed07fe084c168805d006206f402a848f092e2d245c98a191956042408780871046085a50cc03100c2496a080c05d0112001c05780b10bfa0ffc1f685f30bd617e408082d125021a6c9aa9300820300c402e8089000e02bc0e081c3224a28646c9825504d634b46bd805f01061fdc3fa90f7213a121c8d3869502012866018806122fe018404481c303824494018805d000e02bc04187f721ee09546839199253634a2242ca190fea427402e82a3053602240588007015e1a6c2428bbf26aa4b24980d0e31a254b2614d85fd038217cc2f581c3224a14d4956d2750a8d2efe151829b0bfa07042f581c31a06449429a92751b7e49045aac2551a59121602e8089000e12140574a1980ba0a8c0448007015e4dd4242c06100be34b412a8d02815f17f40e081bd0bd6070c62d8c1d1b9e36dc01884bf08e601849568bbf0546) (ReplayFast.packedGroup 6 0x36ec01b806104d6361412a819f010a4d3469c43558f1a21fc03142f5841604146cf80b1038217cc2f585f903860bd46108dbb06aa37f42c8857b09be25bc04681a1005a3394a30850889bf04146cf8dbb0d6e137a1aac0b105ea30846dd86b7020a367c1aa84dfa30632da1aac1c1037a0d7404b813285eb36ec35b8061020a367c01b80b109620bd43fa808285eb01840828d9f22ce2fd2082c1b51ba604145fb8c5e820b06d46e980b109be308417a8cb7032a041468781c3038244940188dbb00c213746f286b7096206fc04287f5213a459c3a192c50b3a339403a8079191634e49238f0f1abe0dac13181b302dd0bd60828d0f00ae06d46e980b109be30840188dbb00c213746f284b1038206f417a8085072e22f446d8dfd0b1e328217ac057036a374c05884df184207040de8177033e04cc1aa8d84820b06d46e980b109be30840188105196e01540da8dd30162137c6108031020a32dc26e8de50d1e36ec25881bd05ea37f446d88b926e63dfc88a8ce502ee481410e42f5820a32dc0da8dd30162137c61084dd1bca1a3c6dd81c1037a163c09a81771efd04160da8dd30162137c61084dd1bca1a3c6dd81951efd02c6058817b020a322c03782f489eb1a5c1a3933e820b05ec058810519ca01c417a4105820a367c0588011036a374c3ef8b49184200d40188d0f18be1ab427a4b49816236ec3ef813f020a367c0da8dd30be617e45fb8c5f011600ec68782691b0a16bc97d47df820a367c0588059036a374c5fb8c5f013a07745a4808b18421f7c94c87f4969306fc0c28a468fbf02c402c818900fd0bd65c98dba820b06fc32a84b51b7502c60588d9f169237940bd84b71b7502c65a48de50382070c0588dbb098242ea058c1c303824494687804b00aa308465b8c3f092e36ec5a48de5181a317c01d8205016206f423986b7098a018417a8c8b013a4dbc5358adf0fee04143ef42f5838606fc07482dd05ea466488c8d38987f012c61083ff181a0fb40e181c1224a0b6462f8b491bca06f426c8b4a981b36ec5a48de5037e303432a4bf780a22fda606c1b51ba6131425b8c211b3e01145fbc525235d2fd625c9198977f06d46e993651b3e1a640de81c3018e01349798cb6969336ec0df865516922e4e2618c2096930ffc1f681bd038609b4139800705a6011406341b58bfa17cc2a981b50a9127066fe878d1c0526e634c804310d3461c5a941b5836a357c2a989b900ee34e46dd8553036a357c4dc806f184212fc434935b1a1d26e62fe85f3038606fc07482f90a8d06d643481b518be154c1ff83ed061a0b4c2fe81bd0bd6070c06680c700a214ca434c1b518be154c2fe81c10bd6070c02788691692270469c8dbb137233940388b931842357c68388830ffe098c04381991b0926e62a985fd0be615240378c211692467c4e08d39169226e25c9cdbb1692270469c8075245a322a5a4cb931b7612f41368de49383154c2fe85f322b206d462f81c3009e154c2f585fd038221a68928533235d06d605689c1191606d45df8b491a7201dc12780b0836b21a46108031138206d46878bf51bca135c5fb8d3900be1ca4041938527152fde687886918422fd46f284d71382322c05681c10386083403b80b104ae36140cc80870fee43dc88a923b229e367c65b847925952fd64e08c8b015a2fd469c825b00ee001a5facb49177f21a45c9c4d518412d264348c2100be00c44dc8082938b017c04148699382322c056806f10d202c417c8df90e5209cc6f249c181a6154c98c49b98fea459c6838dba90d3070c0df806f01d1142e25f850a862f06f40df8317037a06fc4dc4847951207bc53945a58c2a10643da448f9ab213146a84359907e21a218bc31714be07e4539431783fe07c45444095800e02545fb8077180a01d45fe8317091e09ac606837117ea30241ac8c2105520fb41ff82d707f60fd41c78a90891f001c04a8bf700ee0c5c1ac8c2117ea3054602807517fa300413b821b10424274787837b0f2a30b21acc317000e02545fb8077180a01d460483ff07ea0d64612830305c6123c3c88c3286b30c5c003809517ee0d6403a8bfd00ee301460a8c0d115220d444086c500b216842574359803e00843638c76862f302460e8359000e02545fb8077180a30245fa831705c61504612431797ee01dc6048c1d062e09fa247cbfd180a30542f983f507f617e461683990b6e16941bd8ba0862f2fdc03b8c0500b2305436282390e5e3084417911526f63004353807517fa00440de8317053608bc1e3835517f2071c0bc8a44862f2fdc03b8c0500b2305436282391062211c03a8bfd037a06fc18b8453138a087c4e08a5f03fe07ec5448a47226e123a4e0c1f103ea0f4c5224095812a30524d5c1dd14f1025600389ab00f2025460249ab8be617e40df8bfd0a5b16bc0ee848f8b422a1a04ac00718121b145fa809d00b214b2044c7790b5900f60c485a11f59001e003803d012e02540e081bd038606fc044802d1212240c0f788fc8113001c01e8097037a06fc480890703de243201ec0b1000e0ffc1f683f5011200f4168822304421bec1058269138233ec342846500b900f605880070382070c01e820b0d4e0124117802d07ea421402ec1bd037e241c48681f1124d00f60448007135600f4247805d054606fc32a85fd0be617ac2fc84b52501))))) (q (q (q (ReplayFast.packedGroup 6 0x495463486c90e5a318c4038c6a895702c403d824702f6027401a80370d3612ac2508cff0a62128c2bb819b0c92021c97787fa895702c41238485837a070c16780c6813b00d401b81bd0386142c2c08cff0a5602720bdc247016205ec17a8d1702f602c403d869b0be61b9437f870109fa14ac298829b059e121490882ff00c226e450c42ff838606fc17f807701d11216030848519fd12a6010919c82f7001c058807b02f612ac284807500ee018404187f522ce018493484a90b42332a284c69b0dca17f42f986728957018404187f522ce42740c0807b095614248d4865b0d7a318c8358255130512ae0038077095514262848c8d231512ae93484aa8d7f007c010869b07fe0fd437286c70d0a1e1439186bf0a82263a3c2c5f307ea0fec2fc87710f961e5c3a646bf8bfa17cc3c28722830302c40c086be8f0702c40de81c30192031c27e829b059e33dc34c84e9890e43bc5a941818f0602c41238d5109d201ec03e84e70302001c623803126aa27a46b18d6d0d8e35cc403c5fd0be64b7c3c2c0e50a910606058824703011e0e05882471aa213a403d850b1a9a00dc6a88061132e020a35fc2471aa213a40bd450b89ba3a02274c4b1097212fc9444247848e01ec27485fd0be606fc2a383ed07ea19542b0831708d61e7423244e98022001c0288c38848f02c4123807a895734f435e91a8848f0044123800685cb1b1491342478d361b9437f80c30e01090e34c9332816f02dc526810914c902de087810b148901ee03e80b100f602dc25888791b8602dc03d80b1096221e44b740b7816e01ec121807d016206f40e181bf1b6e091c68582cf009e033c29584e8848f01841218d9b048e0134659869900c200dc04187f721ee4c32123c2431b361a6401b81bd0386020c4dc87f7053643dc9b680ce848702c402881818a6246ba06cc2f5016102de03d807d016206fc05b80d9030200bc01b80350486154c123853109d1091e0de81c3019e0b3c67f84ed10f1090e12380b0830301f405881bd0386060439980c905ea031c121829b059e21dc17284aa848713f4247824289d313a432a41818162004435f818109fa142c87b848f0e66090a35fc04f002217f42f985eb0bf20a6c2859115114e51ac940450ba30a070c0df806100be016c6968c8105fe03a20c0c1bd019903666a88061016206f40e180d9016206f40e1818101920bd406384fd0a62355414d82cf1a9a455467b887705cb1fac45341818d6e06f40278cf7030201446a68e050d6e49420c0c0cd0536229c8b49198816f01ec0c080b71b4d091e8d782438a5614c46cb40b7816200bc01b80350e5606f40e18da3016e344a0c0c07b016206f40e186bf01b300bc01b80351a9a33dc05bc531013b0b3c067407b800e01ec03b809d016e262c69040b7800e01ec03b809d016202dc06c8181006251920c0c6b9000e016404187f5213a490c0c082e3235235420c0c6b9235236fa06cc00700b2356462d8d351bd200c461440b7816e03642618db681b313140c0409d80f61504003807b00ee027406c8db718b634d4018926881b3027406c86b7235200c46b48c4681b335443998db2813b142c6e784c51b6501ee0038059004202c412386a700f636dc6a88c8118a602740c0936f0fea427440292471a5a01e466d80d701b20b741728dbf0dca1b3c8c782430dca01642fe85f30bf215243c186ff0b6e1574957418189ae36cc25884d1115e364a03dc00700b201ec26286b70f0a01e49a986b7098a30dc8d081808f0b131400380590f0a00c46238c372272310a3c2c6b726f9123e346848680f7001c02c8d5918b6321c01884c301061fd484e807b19c201e469a86c5116901ee0588d59190e316c00384c3100e37a437280590062020c3fa880522ce027412386a7004201f409f88ab00f637c4367918f091e0b743c1c6e50bfa17cc39186ff0a9215743c28783255e035a247c4c300b200c404187f5100a22fa123c00700b202c464b80b701061fdc88a8247091d263e11f8300891f36dc6a88a0b114e340a123cc97016202dca35800700fa09ec123807900b2325c05880b701061fd48b387f7222a007c6ac8d0b18b6321c6708f8920d6201c4558d9b0d2e37a46f892e91bd902de8c8848f098636dc26b84d11b66364c05b8d76930731cc7ad8d128d7f123c6a88d591ac61acc8d442eb8d7e490411c82eb18f525be2678d9a8303021c9b78180915f148c2c247df9a620b8464246738dfe15742a44509915e34820c0c1811879137e0af81ac86ab0d540f881f9131d0d564c181f314290bd629591ae836b457c52240af8382070c05741058ce61c02058c0b1036a374c1aa8c211b76138c6f281051b3e0bd4687869909624adc05881b51ba60d546108dbb09c637940828d9f05ea343c34c8043096207040de8489261a15dc65b804702760cd48e843559b7601840828d9f05ea343c02180b109620d546728189010a02c403e810509d636ec6cf84b10fee1fd487b916724ca3adc4e04355816201f408284eb1b7601846cf82f51a1e010c258935b010626e469c87f7053601e487b825b177e001a17acdbb05ea0124610806100a632dc01780b10962065404082f50162012408284eb1b3e014c65b857d18420654030802f09621fdc87b92e306aa37f217ac1051b3e02c425881b51ba60bd46f284e31842) (ReplayFast.packedGroup 6 0x33ee13c8073050133de8ee801123b133ce32190a299db0474096802c99cb055c5aa4ce1815a50da46fc8df00ee4bd266fc6e10f45336e141840299af087c1b24cd387f20fac1b04ccf81b600b2665c0970501331e11f830a996f146485f81708e9b0cb43a6480d8ef22032659c4f90dd932be195802c9957108485990c9065a1a12634c61d091a31a42c84ca78c420762650c11d0059326e83e81d7009a032a64bc1d720fa01348ec4c8d889a4402645c40321920a4c3424c8788f6151a642c0510945320601181708e8f1d1c3424c7f8c86113c3e74c7b8e3a1a124e0c61f138131de3bd859a98e715748a04c71888e100a635c83f286d22ae21188aa98d317d42994c638de6507262fc12b0b2d316e11e839098af12342cb424b8d0a1dd41258390869b0d3416c4c538dc21e9a3bac7750efe1a12627c42320f9312e21c941a988f00fc9c04509896e1422255c03f095502a60de80a89887017c65d4c3f8986331a4f4c4c313d130f634c91d0986f13349734c2d896e4b52382c0130e09261e3b18986985310e49f14c258d163472175c69705d530862249424983315cca244c0d8ad650fa604c4232785301621093c0851b136499541bb80864bb2032c06524bd03be0dd80ee8413082414649978c5e265a4c5c4351315201e31988068cb718fc32d4c0180864d625fec06d23152fe630693f497ef133c932404180824b8a5fac0711e0922ae30f939080d701ac4554bbf888248025c9d0c522ad22960de88a490fb06fc43e4b91883e07525aac64112dd1536353854c87f71aa41fd4b4989c24b5a589c0571c71286622083d89417161443c82d0938341f40eb80a1220926e609781d8930f0ca40988986932f10ec3df498f847a47ca4c5c62b26bd260e31a84490f9525be22580e703d922fe21293d6916b111c194815707621dec1c948078c32157c32747e7865210849f347dfa1121f043de85dd06ee21623e4c4451fc91e16321844f0f951e0e3b193d88eef055c223838e8d7f425432a46bd87f20fa410f82d28ce710841e4821f27364f0232dc71b0eee1f222fec07723a917ce38a86848b031ddc93e454d809e0b3c1174509806e1a347bf86b70d1a481c01b88b9116e43dc8b384890b7a1d0a126c24d0a310f6e1ed88a089d300d43478f7e895715fc1a38112890b017c92143ffa1ee44543f343fb80aa4c521fac61d09e6447217fc07101e206840b842f583de07dc53942eb868e08720c0c6a50e0105ee2ae9210813b0dc411d40958a461bfa047c07502e901ee25a88e4800f027498c807b000e0254058808f00220bd403d8007011e305403a8bfd00ee30143628059181202c460c84bb26524a444568c25110630b432f86cd23160b7496f8c32811f01ec0038095037e477416e809d1832023c6028c1509760b92047c09d05fe023a04ec07b000e025405881bd0a560bd45fb80cd005e01340278c1518220a6c5fc8c01096a4d22047c00700f630943398c08800f196c058808f000e0bd48d78531013a09841fd409d8cb6070c0de808f000e031c14d80b1235e14c427e8485013a12c40df817b23ba0b7427483170a1105ee04780070cb602c4242809d096246bc29882eb03860ffc0e083f5060205ec2a68915122e00b20bdc09d096202c432d808f000e46bc29884aa811f023c04ec0b107fe17cc1fa85f902f6001c039806f00e20c042d7809d0b0217f46ac8d51199e060496345fd82f6001c1fa807307fe01bc1808581013a17cc2fc80710b5e02c40df8b91030217f404590a88bfb332c1708c70830302d443784d3030116062f985f900e216bc5538aad0116170c525409d82f6001c05886bf013912ae0e181bd018e0a6c8d784fd0162121417583170bf905ee058865b10f20bd40bd83fba35e02c40e181bd018e0a6c27e8485016a0bac2c08d0b1b360c5e34c84aa82f7196c05882f502f61afc68b417b8162196c17a848510f2070c0de827504c207041f685f307ea17ac1fd85f9037e02640bb817b005a0c5c3cb87910b220d842d68391027619760ba81ac862f0fb41fa846700b905ee1f685f307ea17ac0bd864f08ce0c5a0bdc0b1037a21e424281c107da17cc1fa85eb07f617e40df87970f2216441b085ad072204ec0ba931923ba0b740bd891d0cba336c66b8ccb19da334c25a928c8cbb19741b8837b1b1919766968d291a4a350c64d84bb0cb919ce3968c188cb7004402280068bfb364c694922d18fd16060de81c3019213f4063829b0b021a3425592e08b031ccc6cb45099b260b9469444e98bfa17cc2f585f9250233cc172c06d05c912ae02184e885d733dc6a680430f05091e0368f7083031f7c6aa417b9a6212846ee8d7f19be36cc6ec86c122950366021869916a502762fe85f300de154203dc0b100f6091c04e8c390a162c4a04ec0b100f6091c255809d02f6060406c800700b2020c3fa909d05d601dc69692410a8236fa175c5f302f617ac2fe85f9016201ec12384ab0a16364c06c8c5303020274003805901061fdc88a8f8925021fd484e85091b7e0bac5aa44ab8bfa17cc2a3817b016201ec255869b0dca160403e81bf08fe139c32a4581a366364a255c17b095636ca284c6bf000d12ae003817b030201ec05886bf0e5a36fa0bdc181048e01ec058806102f600c404e84ab000e325c62b826b1896067c04387f522ce)) (q (ReplayFast.packedGroup 6 0x89404882768e931d241995487a6824eeaa42c28526b9520e36f8091045209f284bc411212d520687e8320a12f183c84b547f821e3c22a3ec6a30ec951ee3ab80ff2739518e310812128c54c560a8931490d721ac4c55479881a0e745fc9477a15e45c2a39c76327654c461429310a8e3051c98052fba5f64fbc806546f82ba01bc0d8546d808a06a2653c425194d26e630f8425017e26e29dcc441277151ae2209330a4bf10d492f523d883a4e7a647c63d24790a8620782a106860cdc64754678a62165a1a4c407069151961f481d6a8c703040e9545d865e263a955c207255608daa2bc40d0f69512602891d8a84b1dcc2b885aca83f187c88e515f9a4a457c016541d850a103c3f2530f883e4c3a6cfc325073e367aa0dc4130f6d263e1de898ea82318e42a853fd873e0d229fac2610f490cf687a87e5067a0aba9f4c6f5082e42349f493f38bb21ed29f7d0e30dca4d629f4c285082e43d43f283371a614f9e3a28764a7c70f3c2344d778c8206f48648621114a13cc85f8d76a7b31c2c9c553d7847a4f1e1dd8776a7870ef41c85205844609e24b4c2d10dca25a286fc025003e03a2176c3e30646481417647cf8ef61f3a32cc41d0cb1166620e831f21bd147e30e85ff0a3e16629e0c43123454e6e0ad838ea7231d2c2b9833286630cc41c851e18bc647829c5c319047a111486d51c5886a497c3b681452389470e21a91c307054e1622580e728b9495e92b8276a703008c00a80c8a6fb1d5c306810b27394de618c828f01ce1f229b9c43d27e5497e315925e829b0ef420e831f283d05260a680090291479e8f38836a5df20dc3b392eea6df104c631536d84420244140535f8f021e92061c22101860b529adc04501914d663348722a1a311048685355863e110420e91b8a69305149804cdb99b621629a2c32f072522363b6888ca4c311cc930530d84f24c3413f5343a8461c2c185534181a20be48604c9f993e1f9299fc05304f94986036926117f94cd6370827ea66711243bd87d30f954cae11880d306014c66048944ca62b0cbc4c742fd85f20c82053c2fd014d4c46218870f0c564de2986c04928994c0621a876d238a262a179c2f3094d4bee387900ea5eb1a8416a52ef8e9e1e82700c15f1c014bb608793c6a5d71d7c3ad8c7aa5d31d7c3d352e78c2a043c9fe4133808e04ca971c6c90f114b8621f831b08cd4b7e3af8684a5af009400b80c8a5ab11f423c8590a597013c026835ea59310241574c7b8e2e31ea6f4d2b71bd2032a159c40905654b1e3738550826b004409a52b986c6014c1b052b78036004406548638a26218c2eb52afa21641f2956c63921794a6e14a80bb09ed4a66350869d06c94a46295866aa51315ac93ec48d21fd49de3518700a4eb01e41825267852a500a27cc4f922391ec690587b0856b482c15a52658d4e1c0292fc76d0f85092e19487610eba092a92dc7ad24cd494638c871f0d09490e2b5861d091a1642918c16502c200b2891c04d009e0d9214cc61d2245029e0538298a44f15cc2ff4d59884604b46ac4d778c8242f46bb520584620e3a650c8ab084606f43109337114a1c146508c4ea3ef1c3c6fd4da7888e369a8e8c7630c3e47428fac449282147ce1af86ab06c5479e3a787a69af719046bd51d5882e0acc90587b69b9f111c6e74c71865231c28e8c1312125355630893ee9a6b1b7c13e45d58baa1ed23f4c439108234d211ac1271aa908ce11a82330fd146ce03a816aa35f1f4c6df51a9886221628d0c7d32851368e1948da2a33f10e48cec70f05e1464622090948bab17543e0518d8c7a05a40f6518b8c82428a8c3c0d3214d461647090891b6533ee05c82c919f600b28bfc5730b5d45a6147831905a5457e0aa92729147056c4515159884208ac6d75155888211a28a5c6cf0e4517be2f79139817202aa89bcd2524e544663a783608e9b15c43b9875d0e994406068879318fd43be194838e82ff05fc71450bb8c8242ce28c8075212942a6210812d017e07427f2c8e12112262a7c4d1770f5d3dc62f185e70aa13c1627985509c0701c40b5436d86da380a740c6390a8d38e61fc82d09c0b011404c47cd802603a232dc5750bfd17ce31f865b0be61f326b4c6751ad1380e218837305ce4cd26b1c6410a32358c84a4dfd884208ac096835e9bf301c40b84df1808a0b426f6c44308d137a600a81709bcb0c7c8424ddd89621b5a6ecc28104f201cc8ea4dd3808e0d926e7c16527d1370e3b3870b0f7932ae2268caa9b7f1dec3c24dbb8af63fda6d9c62b185136be05f82d09b4f1e046d1c1690725367e0a083809b3736340b84d97a32a1d6246fc643089e237a6c6c32b01e20d7a6c2c40d0f6535fe3b389969af70fc41958d779a4a42526b9c159035935b63b1836482571d8c09583649ad31b343c44cab8e3a1c5c6554d63829e34926afc761044e0d9214bc29719653566112835e9aab08941b24d5187e60b626a6c06f00ea06aa08ac15d0b65044624085128007045400181109a8708446574d3d82b22d5269cc12327cd0a4e3d68293080534d63ef82ee90ab055442a4d318dea0a141574ca7818a329a116c22d0ec20d92696c77b18fd34a60a793a89a4b038c8fb4d218e9e345e2b592129a2742343da4d0f81ca48c2685c1c1065642ca681c6dd0ec21e8a667c0e1199d33fe115812706c9) (q (ReplayFast.packedGroup 6 0x1b7c3c6901109c213741308f970d8a061444e455b80de026226ec5770afe493c02a8eec81031e543c8900103761e543c6879120221b7c03085d31f2e02042bb857f1dda0154251924f09fa13742ad416b8f0205aa2add0070c92156a040c7910f2a01842e98f9701024bdc44c40818f221e5403085d301023e5a2e9c1bb0f2a1e343c890110dc2096c12a8fbf1eca1a5c01a906b1d3a4d9443c90070e624032040c1bb0f2a1e449a680610336174c324900726ca3a74018808083771e443ca8ff70f1a40440dd8e5517ee21dc3ff80372a2a020c0309000912f225c2d341bb8f221e540dd82731f7d36ee362919683771e443ca95150f1a3fdc6dd86df2a2e40341368f6504c206ec7cb829b21c6403c9949000aa2f1e443ca95170f221e343ca8dbb1fee54540dd82a52a2f09b47b255158f2a1e44a89d001096a3fdaa88cff9096a3fca814d029096a4112a87c7590cc64be28cad195043954360c28e2caa173fc42678e52aa13113c28c550791e642342d24dbb9b7640427cfcfa7096a3e7aa82ce51096a394aa81ce6106863942a80ce35096a38daa4bc41f292d53fe234939f08861e22a7ec5ed0c9d418e831857b204553ee8aa8654a9f318742c854f78ab22b72a7ac4a120d20d0c8034135803a04d2a79d4f3033e133c7fb54f39cca12d473954f18836532423454ef9ef212d47b74b93880e0c5437a8b92a9db186c0ec54eb8c2e424aa74c0130022024c40452bba8be1bfc3d692baa6930c949a454e78ac245429d9c32907624ecaa72c31f083a4c82a71c44b0c86430428c814f199d538618a8458a9bf43f45a154dd873a11628e3c285238e30a2a6dc43b03bd50fe30f943e987f00d461f4705837a1c1258ac43316294c561dd9314846b0f1c11a4d29823634a24c3c423130d0bae01f82eaa4cf037c93342978e320a5a896c06d2259402e317900a8fbf10d43ef53d3881a4f4a992c0752649350e2118ced1a860d9aa6cc4351739526e31c949a974710bc21584291745476e337867d0e0d28de9b1835e86ab19141aa412b879604aa4d2c5bf0b8a28da4bbc11923b50d561aa89a503fe25daa6bc6a90945535631386291515534e31c85ae990317b464054d180a2127a642c5311909533e4338458a99b17d42f38594a9970fc484a54c987e20f9c1b0528fa51e1542a63c023002a032aa5ec20b297953164808201124d530e2cf8ed68a8f17c42fd8546a34b106c8d242f58c8a0bd2a60c1fd120d31c60df8c70a97f33b483e54bd841e0b4aa5dc74f0f5d448e89191d8a97329442e38ad4a3b715cc8ed54b7854a0a8c75654b58bae29daa59c58509361f843548364a9631a743508360a94f529c24e54af8d3e493a9edc43527b60e0a5f1d4af165617045f154af8b8e16e459654ad953e2ac41878ada85eb0bd452381fd14bd0bd617a81f3148952ae54581f714b952a652385c71509529e211812d00a20742126c6d1259e0932a4ec20b2939529624f80170d092df637c828523a92d765ae86f916f9476e19591da92f719a44bd54a38096127aa50c013002203a2a4fcad103fe29aa645c421191552761068276a9374a3c2a3548f8d4a126a642c6a519094c6e0d381a526354c263d483292611516e09381191a495126a2d8a6903fa294235ec6bd078e30129f4c119024e343a987c32b023203f2877c1590b5d01de03a807721dd2d0e5a181ff03f2297a96fd4490b2547d621181bd195f43246578402a1f329dc1878a789a6b34d40fb820114fd34d652381f914a132062fa855096bf006c6404b158c5a051c0ef475b8eb64b7a41ed405107a30a247dc42b0c5e0c542038285185223cc47d90f5283a1fcc964833708b1210e209919c9013440c0d9465996be07bc58a45818dee02cc15843e5908618fc2218b7f157e2abc8fa8acd064a10c42c08a8903720f941cf8a5b280e29cc32c8a9d050a0c4420886150dea2164a0c88e10686506a1f2d1f5159a2afc22187cb027a1c2ca478a890ece29cc32c8a9d06220a1420881b908620c941f28809109e07741c045818c7e47d45668abf0b0243e4053c0a7261d16064a389430c7e04f438a84430f960e7c52d8d350b0143e655f8a730c7e47d456683cf16fe2abc4a389430c7e110c3e58767027a1c54184858115ea43e452d8d359a6a08a46b150f9836e10c4192814507022134a0e90f91539210e1e78842a5f730a48ced0d518c5210e421846ca31b43543da4843879e210c544831f063a2afc1868af9155e10e43878a9d0dea4bec9f488f32845210e1e78441063e0c7455f830d153a2abc1428af908721c3c20786f525f64fa44798843185236cc8ce82ef0bba2bd4069836d231a2b32a27c6a3289e1bfaa4cc15b04920e52606c61f1819525e30f81d6a1bf0ed41e083328953437c25486848f9b01bc3e68098a92b0ef411e84a70f91524e353822ea9232c4c11786a70a65023ea45808ea367522c8d9548f883e110c9f1526b8cde1bfa6afc3c91abd36be1108dae9b7f187c2c9438b817e04840e842bb889e36fc184817081ef0e2c07b40a78f0a107c8aa844f0c8614641c490b3218203440de87a901ee100c05382bb03a20c249354d358f0a1dc41e98643214603448609327089e358c2f980911a6952360d28518a917008c00e80e88e8f42f43a385fe895312a401380e881ef03dc3a45489878e) (ReplayFast.packedGroup 6 0x1ccc2d546638cc619963958dc08cc71cac3978dfb12d6369443786618e66375a2d5cd8710de36022c3cdb91b3a12e460f453f8d1a1a2c6d440658d8a019484f80d88a17107c0e844e18af61a543ac44dd8f5232aa255c5190ca90db622791a0864f18dc220851883c713cc88d414b806e1a4424440398f2200e40a581e304c23e7a0f1c0390f2a1e44a798791007213740a5901f03c6096c2678e44846f13742708e7283c71e443c680810072052c26e901f099e0db47438e4f1c7e010c29f414b8f221e343ca80810072052c0f18273064d078e7e681e31d8a0b8411b832789ba407a11bc19d207609b47b78343203e2ff4255883283c740ec258901f09ba09b403794ef0686078c11b8099064e11541b88f36864f3f3481d846d0342115c2cb83651dea15fc5dd4237a076011c048859706ca46f477a41e382ee065c04c80471de9052e3c8878d010200e425886c9099e12d40dd8e7320b609b413986950af653bc2e9804306864d5c4108827105242744609113119e21d43ac848b0cca198c39f84fd00ca3b242b285410c8a415c1718713046e1ee41b587890b3a06742e640398f2200e40a581e309760c9a1b6c26d04aa3912193ce9d04c23e9a0f1cfab04c23a720a5c14b007212c404086df0f2a1e343c88e9d009609b41398b49249e15dc19381e320d21284a7a90451fba0db42c38f4307ea142a2c3c18b0411142e17f836b033a11521b6d0691dfe065c28582ea83c700e43c88e9d16921b7c258804b249e18742bb827304da052c040878d0976416c7ec8f7906861a5c2c38821104e427446787590cc64be479f81e30b560db484941e3897612c47bc905b06861a5c2c38827224e078c77e819724a5078e2588f7906861a5c2c38e9d0096493c2bb81e306d9161e10c933b054a3aa443c905283c72084413909d119e1d6433192f900ca3cfc76481e317e90db62588e9d0096493c2c38f7b064f378425d8dca84130dc41d3885104124274330420990a62144466909d2a1d052e01c87911bc612ec6e641498e1e0db201cd36501021b7c3ca878d0f22052c104826d04e621bc16a80391d6a3aa47488e991d663a4c1a18697054a0864410909d17fa11b41898a9280731b7c25882090096493c5a484fd26ca21bc136827305aa1e443c68081029600e47d98f951eaa3ebc1a1803b0546086c412880318ca3aec0378800807302040ce86df09620824025924f0aee4d94437826d04e60b5404087950f220c9c01d80391ef23e2c7af8edb0552052478981a108da115c58843278dbe12c4104804b249e4d94437826d04e60b543c8878d01021e54193883120b641dc7f6821b104242745fe846d173520c616a83431d620dc429f8fe71e460aac0388801813204ac547453f86864d5c285c8270957449c92943278dbe12c4025924f0aee2d2429084fd26ca21bc136827305aa02043c687911ef23e347c58f5f0d8a0aa425581491d723c4c03780990256068476d81d3068a071c5a34209864e1e449b28c310f1a1b7c04082090296142c018853f00be3c2c25892d9113a1f6c9ab450b864e1e449b28c3100621e3436f80810412052c29f850b09fa017c785849700fe1fdc3fd8801222a449c9ab889d04ce20c49298335045e0a6c63284c313b215047644c3189863aa2418c4c31fb1142e785847909621b24438849f0b0a15dc0178055113a3ac49ab8899299a1a5c1b58821104e427446787590cc61cfc28594a48a7f130c7d3450b80be08e416e85650c6653ac3c4871501a252842a8432784121e443c68f0b0dbe02040a5936509621e5470c8e73064e099c44e83430d2e00ec10e8825104e200c405853f10e2127c2bb80550a1638a229fc03b09fa148c74182ab18ca146c6198c351c3620c47148055249e14fc2c648318afe142e0e38002864f39143628e19096209dc72788af25b21614741857709fa148428d82a9029238c41938e292552424c01c83450ade11541b584ab1c3601d40d98170895701946328803106111568a48f0e864f30cc61a83270b1905262d088a906e220cc90e91272226052499181f90b990c9e72780f10b56115c193807503c605d41b592711e1d0c9e70c8e4f0d8a4cf470d4209833a02020a5d3650962098412a825b113a3c2c0a58055093e142c27e819d041200d49ab88251052200c1cb832700c201fa193c0351fb23aa4151916500fd08267278e191d06086c151803b104a3ac4401836b18ca386c99387271d09052e72a8899064e38a470c803905d63ac4413820902950c9e01a8c4726ad08262148827119e202c410869704621d9c6238c311c9e38a470c84550afe12ac1518759001a03b419386651c620e0c967884d05ba08243f24c4790520e5c413880b187e3bf42558009188d3c2e74384c320b527667ec8fa713b2415a74ece9d098613548224e9d9cf212ec7394e55833e065c714489d9c7e130c7bc41bb83764114263901e91330d041a18f0a8ba73f6425a8fcc89c3133c80f44dd896a130c73241bb897640a2040c08103761e543c884dd1caa130c80044dd84da09cc13090011eca3efc7cb84bb00da1b14803886f26ca403474e821b1042427403292411d7e1504807408183761e543c6879120221b7c0408e550096138492784dd1e5a01c413680991eca06840958eed068e2ada26ec7910f2a06ec0408e552002)))) (q (q (ReplayFast.packedGroup 6 0x33343448c310dae22dc8b3806b1a5d30c62628d2e810f2f7435a805f234e427445b808719ce492c2628cdc97bb1eb45ee408780be021c8d34bff84ce123c60f8c0717fe305c26088ac97eb1eb43928c2317bb0b0c9324b8b92d6305a043c187106a0e5c26c8086900316ac13383fd07ee0e3c2478b8b0cc61cfc4004ba1898a13446ca48019c5620045d08c1f180e4ce46094ba190022f745d048018f561ea46718cef19ba336440087890b3a12b4922896a97bb0dc40c38bdd11524c0c6dc4bdd8f561ea44198835243a0e5c91b80850b3a00dc3c48dac974334dc6668d2f1a56061c34690789717123c2d582670d622e2c69b8c07199a34bc2628ba10fea459c9624ba1830e13140434b8b891e16ac1338b8b0d9a37cc6178cef1b921314981818725ba20d25c5c6b1091e38ac2d5826707fa0fdc1c786d317160dc45ff8ce319ba131488f8ba097b7459c9584b8b8be217dc2d786b125a6427445b8833224e19a4133848f0f5a2fd45d08b8b05ba0c643808bdb17ba307c613872518452f6e358848f17b6307c9258c2297b719a435881871f022f6c1d34bf58d62123c6dc8bf525ca37343c58dc497eb136460b4b8b8d624b4c84e88b704ce123c5c58ba097bb123c0c384c5074e161c19a8b1297b70cd4017822e97432ffc67184c525ca33c43c58cea97172e2c25888e4971717c41fb8b8b1742309c6f584c509552e863d4870f0b422f6a5c5c5a1174116ae247827f0db616aa503cdb1097230d22d5c20b07fa0fdc1c7848f04fe1a842d587ad0f56198c342873f0dc217c42fb85b707fa0fdc1c787a913f62894514876d1b1e35141b88cee8e7f199460984c31b29199625a84cf182d16ae3d687ab0be21ea4364878928c21a12247c25304ca09a424785ab0e7e281c1fe83f7071e1eac2f887a90bee16bc3c486cd098219946a94b2f898235f2503c73f0b56123c134825304da2004258877f09824b646be8d2f19ba37242d1817d24f632b24eccb4315122b640f88a72913b1cac6eb473f84ca094c134848f0b561cfc3bf86630be217dc415c77d0b591cfe39f882a911f223c25e84c91b29223e6da84b71b3121b63998db490570ff41fb8391096210041f7877f0d5a13046be8d531a5e37241b984d31b6a21bc9b084651b7a0b5c62a845705522e2a39fc77f0e7e198a3bfc4c1099a365239fc4b1009210041f785e90bee19a426084cd09a61dfc6ca8db505fe4b6443793610b2a0b5c3b1822e8b57123c134826504a609b46c18d371ab636e403686c50b561cfc1b583731be620ac33486cd1bd6490441a8881265e0bfc258840107de17a42fb84b5097636746e892d910de4d842ca82d70ec62c4a39fc73f1b0520ae33184b51b391cfe69b8db91e1e20cc8938d5b0ba3115c5fa45ab84da094c69b8db904ca09a46c18ce311520dc441991271ab64cb46c1448f84da123c6dc848f04da1cfc12992f71a6d123e39f9167213a09a4132825307ee0ff444e848f071e16ac35c85d125f24b146be45d18f5617c43d485f719aa17446778cdd0b5e01b43c492410d9a33a22e8d28d19b916ae129848f0e7e459c6668801258a34ba247c2531002094c13282690e7e22742d588bb2226123c415886d22ce427492092d306d6223c92387ab0f5217443c486cd1a0e37022e8c59d095a320c6e0819d0a8217443248db4911f1eac3d48d890d9a1e242ce84ad1af921b639f826910da4bdc6be486d8e7e42748b391a710a3341c6e4482b891e094c39f9167233234ba247cb2f0002094c13282690e7e22742d588b921ee4274428806d17ba20ac43682e31b821b343318d950a82123c4ec84fd111e48ec6de8c55059e48aa436cb9b07de0fdc2328457033a30c2415c40107ee0c0c36686631b2a1a34244857710da48fc6568dc5034220aa428c25304d2099439f889d22ce012420083f7041634bc0338c79140e21441814a0798fa34bc5cd83ef07ee119422b8a0700ce31e40388cab2916311c0b64cab88ae019c63c8161124e349263ecd2f17360fbc1fb846508ae31f45288a0787ee025c32a8a071ac530c65d28097162d2cbe129826504d21cfc44e85ab1176449c8b38b2e97bb491c0368c82965f2e6c1fe83f707220fbc2f887a90bee119422b8c311a5e35145fa8c7d17ba025c597876d0b5a2cb25eec65517be2c9c3b6815917b931f60c78c9d05fe311e2ce916a986301b46e4837317eb06741d44b9b9afa01b469349d99a6601b46da48cf8e5634fa466c74f0dde1eba460c7331bbd22766918831a2ce341c6a9473f84d20994129826d041622dc39f8d5b1a46352c4188d6f0d724b946b587ad2696353c92588b31ac21b3443788539aca1ca46ab4831a51a354a39fc8b704d20994129826d0b56360c69b8db9251a09b4129826504d222dc2d58db90e7e0b9469b473f84da37cc1298d370f5a1ea416e82e30eb237aa331c7ad0f56082c23c86ad0d0916ae20083f70cc616ac39f82dd060220c4428c7330a8234ca418c2e52696365239fc73f1afa349c3998d810a8248b463e48018d6e1ae4697473f8f5a1ea439f87598d9a1c8a39fc73f0eb24d2c6d6475986e63b2c34688d71b291cfe697896b1a5516ae3d687ab041611e435686850d9a16ac3978d3b10de1c4e3998d328b5716ac39787330e264a346de886f1b691c4e031886f1bbd16ae6c78d1d0d12) (q (ReplayFast.packedGroup 6 0xf41318d2300821c4c03f8041091e301c2628061010e00c40198c45193a14941fd8d41223e236a043c07f007a01041318d23091e301c33189e91a8a1b34467407f8082123c03f8c17098201fc2478041010e22dc60b806d17b5089e3d687330e5e306c04a8c22810f01fc247808718261ab401e82631816010435c87ad044e492c61187330dfe148c60d422780fe123c0438c13007a098c60580410962089a123c4d31835089e399872f183622bc6114087891e01fc5c5804080ff010403f8087098a017c2da408780fe427445b882f21ee010401e8263044e021c123853f1e91091e3d583570d561d942bb87991b621a34268926c810f091c04387991b99091e35c82470452354a123cddd115d08a63978dbc844f36d40c3c7331aa5052e3998d9880ff010426c807e810f1a2c6e2407f808200f403f814b0f3236c401b80868297010403f814b117a0e5c0c380371389061e03f88b725ee36520a5c53f1d95021e34687ab06ae1aac3b285770912439c765407f808200f4131807f0ffa017c6a992bd1ad64b4435687ab06ae1d942c7828d194501fe02f8041248201fc330807f0082198c02f803d0d9a21b496893751182021c3978c250296061c2a6873318b1061e3998dd482971ab43d68357043e37fc63385310e0d021e020805f00fe447c436407f80be4904020924700fe22dc043814b0a82320a0a5c04100be447c03f4087a5ee370203fc05f2482198c020803d04d601fc3668dc111b61e3c705407f8e5e491c35687ad00fe0254031407f984a198c02b805f0da644842a085771922163c6378c83032a21fa020c03d04d634dc2478c1f0082338c03f84c31b7101fe1358db9115a01fc6f94041807a09ac2478c1f04c6010460f8d9d1a6e36e42c3803724d10106020807f8f2637d2020cd371b7237cc0208c5d006227a2020cdb90d5a015c23c805f041601049b0852509621bac2bb819b10fd01066ad8dd1097e48b46448075014200b40788cb5006649a201ec087030e01fc69b82e5007a123c13f80411be649bc41a839700be052c6ce8587006e32ea0a5c07f030e0b9401e8087091e09fc69b80411be649bc41a839700be052c1608c5d00620d720a5cdf316260cd40cc88f0808336e426180411b3a198c3668deb1b72017c0a58cb500664d1a0a5c247191201d433186b101e24494050935318b90106020848f08fe00dc2c3814b18861fdc87b82291bce1a4411392f31d1a32d2114c7ad05861c1c74684fd261632d20a5c48f08fe161c6f7803717ee017c0a54227806e017c1608c5d0a1a121c0a5c8770ffe32ea020c05f091e1eac3d486690d4e1aac11486ad044e379c6f78d9d006e36e42c386c500824b4c1b587890b3a067c7d64041806e20bc41a90f7072e01040a58085196a15dc0bb91de86bb36e4261808280ff1b6c10586a104ce0b94043848f0f5a1eac331868500fe365401b873f0cca0d72344c62f211519963c88dcc86bb34bc02f8dc928ea49ba03fc5f107ee1ea41fe85f706ba12e4332839100fe1b8451489fb0eda16b4512407f9a8a35bc20083f70dc201fc1818e0d05c6275a332c35d097217a42fb87910f1a1b842c88a210af6384a1aec35d1b5a1e446d8435d9a5649bc41a88811d6d0b960c38087091e307c36d866318260b94617879118690b9660b8c0706e6199446b4187891e0b940c38c071826478c60b404f809e0b048ec418785ca123c36a827f030e018461684c50d6e0d742d5c4c500c2447a0c3c2e5030e36521aed24b17ba36820c3c08709a21a3401b8d2f1d9622f41cb818685cb021c24786d504fe0b942d5835d100225ec344868b17ba37fa4bdc0310ff7067c7bf435d8ff6163c1ae4801891e1b5413f88010cc61a243458c671bfe0b04298897a9003021c24786d504fe0b942d587fb100213148f24801898a198c4008031188a0b045898e8d1a82236c45b91671d6e35143668d3f1eb61ca463c8d330a4a448a400c19f17fe3dfc161868b1d1a35023fdc7fb193a00cc5ee8bfe8ff7067c26280610cc61fec92e84c5006632c49468cc30d9a1ca465e47fb833e1314331805717ea00cc40082c10a4a4a348ec8cc318de1b341238cbc86bb131403086630d621ab402b86d5091e1eac25192d90eca13b419a821f06ba1494291880117fe067c0428f810ff60b74893912906412ffe69d819f0d123dfa5fac4c5251520060188033187516ae172848f0daa09fc0438c07091e198c260928d185e1b342d542e5891e0b9460b45ab97ea309a172c48f0daa09fc043866317ba34bc6de805f0d121c946e086cd1b9213647be418789b2310a043cd7d010e35e433181870db6360a0c3c0871af2198c2478c0f1a4e017c36a84c504fe1ac45ee8d87223e492a043cd271afa021c6c1848f181e017c6164087891e303c6be84b91a4e099c6a581870d8e021a0c3cd4b1a4e01fc043d3291b1101fe3d687a90e460b74172406b85ba1c8a01ec5ab00d6349c66a848f181e099c6c1807f00be35f488f8d7d091e303c1338d8300fe1ae446d8d8b007a0b0c9258d86807b35f47468ca5006600f203fc4c51af901ae2d5826710022ffc0358d3719c6017c9378187106a0e5c0438d9d006e01fa043c2671a6e49bc41a8397030e021c589833511e1021e1338d3700be0b0462e803100fd01ae40085ab17fe1ad45ee80871a76) (ReplayFast.packedGroup 6 0x15f41d48ef706e2068479d43a580861a6426681bb095e19f406c853126ae087414d8ef720920cd41d28ea7043649dc82343a58cde0064340802710f6031a0ddc1bb10fe12d426684c7207906ee25781bb096a131c136873f04ea11e43569510837706ec02e84792026192449391eb128d06ee1d2847903750e9623c84bb095e1e74a88805d0f2e09b41308791204a1cfc7cd9027068601b41d2405d8ba6269425d896b00ba21fc23c84af0f3a544413984571f8501762e9847900ba02d44b589a5098236743898453096211f44e2405d803212c401084af013205dc4d2896b0ba6114c23c827312c609b413087970f2201744fd8d790e261a4a4fdc4571f223d647e48fcb06e60d0c22a49a58962174c4b584791b2636544fd87130aca114c23e89a493f711e44b584af0ba621fc1398fc10f3a115c7f8496b92d6131c26684b50ba6114c25784b108f211f413980b51b7240f438989c58aca26963ec863f0112078c460497ba55a23024b5c4b5099a131c22984af00ba25ac4bd903d04ea3fe24bdc019096200842578099096a174c4bd83d3113525ee25884af04ea35f44bd46938d2615924b5c4530ba612d426684c700ba12c44b584571fa2354c4bdc7130aca1e5c3c88693915a1a4c460496b88ae3f3a4b1c275095d174e25785d304ea11e44b545d3895e11e44b184570ba609cc4b5c96b096a1304818496b88f2407c266904c92c711e4a8948d78c6e233e30d8652915f11e423e92fc913711e444d84b509823fd244dc4791ff613347f8487f88f221fc80a84d3202521fe26084bb20410e968d38373228e0e9243dc1250ec921de3c580d090db178c83e47fd8aca1c4c436473f88f2434c25044af88f212bc3ee87fd0cfa19bc26184cf10ee542c11b80390f2e407480d887b115a230434986ff0e7e405a43dc741099e130c23c85bf0b8a226c7cc82551ece00d434b93570686365a43bc479095e1f743ce82368fbb130c26c84cf2029138625a84c11cb512be23c84e1095e12d426688af1cd11cfe3798a3089c312bc3fe867d0cde13842ce84b50b7e23043498a310dfe1bcc73546ab88fa18e435544e1895e1ff433e866f096a138446086930dfe21fc73544e1895e12d42668e691cde11e423e84e10b22178c355c0390b591386257857b127112be3fe84790e7e12c46088e570982138472d86ab079e394443b8e4704b6099c72095010aca01b436287dd0d2623042ce8639095e42f443d85270a52445472e821b1c2d23064d28a3d0b7628e23eec4791cae1b1403684c11cb61e344a38e630b7e1f748d3487788f2395c2608e5b10ee22be3cb8236915b11f490d4877861a11e472b84c11cb61aac1e787fd10ee16ec2e28a3d0c7211f494e85ac90ef0c3433784791cae130472d86ab079e19f423e846d0f22398c43b86930b221bfc2f18e5d0b5a167c43fc6f3145d21de3fe847d1472486c4d246ab88f2395c2608e5b0ffa00e4731859f10fe172c1aa847910ee391c11b8e570982396c3ce84570d5521fe23e921b1479022631d808890ef11e472b84c11cb6099ca80825b1c8209c4728819d046e00e43cb8e632a0620061b9845486ab11e423e8a1512c616fc2e28a13141e00e490a8c0d06a91ff623c8801098612d439f84e118221ff2436c019004e4eac30d80c890d31334734480189c211e439f8801182a1ff2423c67d24d5200627084790e7e30e42678713203d1ffe37a89128ffb1c4c11b47fb8c66321a389c47b08fa192c32685fe8d5b11e480984cd207a06ec3cb80392082410c1a180838e82020a270c4e108f21ab472b84bb1cb11ab626384b51ccd138626784e08d5711e4a8246a18c2a4f7c2d2408988fa0222349c61d25a91a4623c86658dc2198e04b84ea8cc3106c23545b58dc21392270c47909aa130c809418f838e063c00140838d2e010c8ca84e080b7016c26b80828b57018401a88688a9b18dc329453f882e1bd430387b48a630d0401f821d04861a4c80a886f208d13162959046897f065c1d3448f8b264f3c2ca44898dca4d6437f4487808612221aed2c519a90d5e32887d885ef354c2cf8d6e85cb1c946e042c38bf617c48ae42c1a47e439c8a6400b8b3e002c43f428d8f5a1ea417b914a806f00dc3fd42638de624ca113cba1182e12dc609418785ea211c52d40959a6a296c56c81f51511021ea248a5b15b207ec5394041840e498201ec4d3097636e2018c041007a00c412a848f182e13646dc4041808200f46da8031049e354c12a8db90f5a1eac397872b1b7a370435386ff129e1574496407f8e5e3752020c03d0062093c0c3803d006209546dc403d891e00f40188255183e093c605804100fe22dc8b386b70f5a1cbc61186a70dfe089c27e8c1321d24ac203fd20712d61a1c1138c12808300c412a848f007a130460f403d898600c412a803d04a2360c02088830ffe4daa020c0410cc61ac493f404180c200f401882551b3a00dc02087f522ce1fdc87b8bf71d6e37bc6f9878b1be90106018825506b900f6018824f0f5a1eac35b84c5007a11e4356918f0b561eb4925804100fe1cac6eb80951bf501fe3d68d61012a355a020c7330e52359201ec4c500c200c4128803d1af225ac01b9370807b067c26286b700c246aa019c7ab0f521b441c687888063123c020807f180e00c469585091a5d00c603f8d2f00fe))) (q (ReplayFast.packedGroup 6 0x4342258c9c7118512be3138c288043002c20e90e1001619dc010850c81d310fc18d90da80bb1074870400b801600ae34883a5128e009ea60890080330c744bd400b8032002c1d289470576251c02e882c8033006418e83a50016251c15d85531225006620f84b1095e107c348802b004200640138a150a1604e41e291a508ca110407444af8d22187c0de84af217a0e944a3864112c512c64b580271ee2326a23cc439238d033e31386251481002e005867d0cde11ec23c853312d6473205ac41f2641002e1d28947001602d42ac8692816b0f3c23c80b523b6408c38384a100861a6481f84e70016006401384b104c2096c73b8fdb097201848358ead019e107c23284410ca912c605a91db08f2408c38384a10d3225ac830903f09ce3ea4036870304e63f6c920882f222a4cec2588eac8e0711e405a91db204640fc00587028e0f02d48ed903f08f2408c273800b04da1c0e73b84b91259139e33e866f0e0e02d40058479207e408c82f84b7125912c6915854a801711e4272867d0cde1c0c4e184b108f2139c13684a1016a24cc81f90230f3a1e5c3c88699200a418c031819d0015275e15582a31fb524ce33e866f0e06275a489c933129a244c48b8627143b1bdc62549d7816a419a4e1c3a5138a251a257c96b0a8e1ea41d2805d128e12bc416c5530aba270c51486270dea312c32a90fd13ad12be1d2867d0cde1c0450e896b08f202d42578dbd1b42379c2b2882d04b230b40368d3a943b1b842a9805d07de0fdc3d489c314520e944a38627079e1bd4625942b13ad285600c80270195161e2008586898b131437f4a13885e4efa4e3c441037e00ac34089c7051e437c20148038836200a507c41d21a127ee20b89eba31a508a4e6c6ff22d114ce38085328b0f00c41694227844e161a4e3c03108020fbc18d82d292d719dc33e896b0e460e944a390fd138e258c4568927883e4382456c8ad124d14c62988946938f25ac1d289470cfa19dc39190fd0a6125ee20f846492d70e944a382bb80560084348896b0c86113c4bd87d3057525ee4bd8926938b155c49949a5881a318a4bdc691040224024bcc3bd286925ae3488963921a25060fb89008d230174348892c9183110c46049398aae53da460c7d3280d0aee15d8518915f0aeca8448ad83f2243244dc44f061121fe3b18c5e904b0494412447d88fa1c4a43dc23d077a09e2423c2a30395209623c847d1b7d200e1d6931e8fff113c1ec47fd98c61bcc474888b0a251fee20693ec8e7f104c8628bf88e2718f487746ad8882504a355c3c919ad1a4e2ab8a1c8ba742345fc45498c4e4fda1d2c05d074a24b229cc72323ed14ae30c855f22a10e9631983a50cfa19bc010801908f611e4013856129ce139c2a487fb0c36186438586ff019214ac07482f90e42174c29c89328ba709b416a4539816a14e44709089121a508c4a645398b4a175c4bc452b8cfa158432b87fb0cee46fa294c54d0ca9149e2a08656898b41fc38044af9bce37ec3958d60874b0174496847905f7158427241bb8eca1e9a05ac6f30dea271a044c6310b5d01760108019096212bc04c8089074a12bc02e8273243d01760448479016a06ec02e84b50982367438983a5276a131431890bd05f61ffc81544c580ba12d423c84c1095e06ec04483a51b3a02d41e6869304ca3dac389889b0cee1a044a085bb0b3e16848178f31034222bc779834129fe106c4f54089928e16fc4a0847d0112534a1aac441270d02260dd8019095e12c404483a50cfa19dc0108027115a18e404c8565143206841aa831d0e4603a47824355874a00642588021095e02641e9835500ba130425a847908da1e2c3c8902d1de615fc49c4355895e12c40108019013206ec25784b108f211f42b290ff0342534a17dc67d0cde149c37f405d8376017417d84c50a52157c50a85cb06a913162628529908e14a2262c539083a0bec0dd8529095e09b44b182730a56131229cc66f0a5219f43804529874a174c29482fb096212bc0dd82730042006423d84790132487c2b285390c3a1aac460452983760bec4b184af04e612c40108019004e032c06380990a520e940de841f172211b423283f70e2625ea2e9c2fb12c612bc13985d3074a10749cc45d385f609b425742fb80ba12bc2588021003211e417d9015013205dc2e9826f04ca096444d8f671f320a7c77781a11e5e4c0c1b892708ba7174c1d246938e2611b22e9c019096200842578099243e251c2df85c5128224e450c8b910a6324340f9890685f712bc258802100320bec04c44c588ca0fcc16842fb899a0bec7b984cd00ba12bc337801904a60994262822f124e3f447d0841b21a24384010802701d23b1c1708916898b13347e88fa103760e9420e90d1098a3b1c1708917087e45ea262c021004e03a42a0843f21b50e9602e892685f7017449384cd095e0f4c7fd83a51f4200640dd82591fa2010c34c8479016a009c17d853105360a9426280ca8a63006412c80430d3213346dc802701b220a443a846d0e2614c44e680cb0b8a13f424545318cee0084461850da9ca443217dc4af04b23f441098ea705464cec412880312260b5420e82d121a2211c17d84fd18ca3b1a1d2c0430d32017425783a5104e20a489388750a62122c27e84cd1b7211e405a81bb0962211c823850d0ffa3a9a298c177099a) (q (ReplayFast.packedGroup 6 0x132e26482c300d60bfc03f831706ae306c3948c2689930b0c03582ff00fe0c5c1ab826f10a50b0e03f82ff1ab60b0c17f82471ba217c42f486510c92066c59a424785fe01fc1238d5b1ba21354161c26f183d091e03f82c304de091a1abc3571ab6355c26983571aae356c0188cf90d1e348c35c870b0f321e4c36b8d6b1ade22e445b9115213a0bac91a8ca319a203c40d184c900e244b46a944c9917a0e5c45b909d117244546ad803119f21a3c6918bed181600d4242805b114e4e2410e44bf882e4da2259c0310d1e1a2c68c44899d961b5c35a8d44848f1364123431780fe0bfc259828d0be20fdc6ad8d57062e122435f43178be20fdc9938317070a12aa259c07f05fe12cc4298d5a89670d5c035448989ae0e1e12e8c0a86af17c42f487a908c60d5a18bcd5b0587355c25e8d52830317a42fb92868297134c699407f85fe052c0c0807f1ba21cc46f3407f83021ccc03f42a980620b0c1548d1085870a941518c6083030c3416087ad03010b06018840107de0b4443c858682970bfc01882c11a1a37446ce869902960a6c1618c1f099616ac6dc42c380620a6c68686990086097469b8b53104236e425992f682970bfc1608d9d1ba2131c17f82c1029637443d486550e5a37ac87e93ee8583052c186806b0e6622746cc803109421eb41608c1b09a20b0c14d866b24ee13f46ed8c0121ee22e461287931bbd0b0e26880310942010c3d68317114e13f441486ff10ea1a8c5fb8dda85830b0c3d682c10ce2438c37f829b09fa223c18b42c3806210042fd83ef0bd214d48eb42c1858610041fb83870582002c02283fd0bee028498d809888f70c34018827a870f01142f883f70f521224908806f013252348ee42c184ba0c020a5c2ff0582052c6ce42c185fe01ac160872f0e623742160cdd51bce13243cc800b1bce00c43d687ab0d5e37fc16086b10d721a141068d3a858300c4688804305810bfe3ce806a85530aa462042718336301a035c3871bea373417f806b098611ea035c3871bea373417f806b0f2a167c70a406b870e37d46e682ff00d6383c25f88830cbe097c6a3806d248209c46ba44bf9b76097c6a3406b870e37d46e682ff0d8e1eb43d4825f1a8e1b140368dbb1106197c0358238870f37340188d1f0d1e13041c394c31c290e1e1c38e0f1b9a0bfc26086b70062347c347878f0dae384c45c88b7222a459c17592c51eb633146788c93034603c41c48075225a05c46a3859d04ba1d0c61a43879b9a130435b82ff0f561ea425f8d470d9e14cc1c3825d0f1e1e2461a8e130b3a1d0c92288da8a67002c3d587ad1b9a12fc6a3918f0d9e083426086d505fe0e6c2f885f71c2a16b42cf879f0ec21d3c3ad86a917862f9c6d885790afa4e7419283bd17ad12fe26080311a3e1a3c03684bf2376385225fc06d0062347c26086b70d1e3b2c11d88b706d6459c337447b84ea30d2233c1a501310bfe6c882ff186a119c6fa8dcd006211ec68f4467897e1e8400584bf1c2a0bfc61a8d91033e00c468f80350f5a1eac34e84670d0a1b2c6e688731a8d119e25f8e1505fe30d46c8819f08ce00c468f820d1a8e0dcc47889f70682133c66293631b6112fe0058d910062347c3d687ab07de0ff436486df0f1a00e43428e1306c20d0c4f344679b9a002c233820d05fe36440188d1f0f5a10043d583ef07fa12fc6fa86cb0d0a1a7434f869b2962096c7098a071c1235d41698343054a2e0225fc0311a3e0bfc61a8d9108f70664274446786d636440188d1f05fe30d46a38dcd1e1e20d41cb8c3e85ff0bfc6a3800b041a00c468f8d9108f635d41f783f708ce1eb420087ab0be217dc6e684bf0a6617442d686d1071a1a1413087a70d461aa46fa8e0905a636c41528c3d171a0e745c745d19b9a12fc299803327e914ce2f883f7095512fe005820d0f5a1eac26084b51bea36c4365869f0d090bfe6c882ff19e2373445488e5105e445425f42ff9b2211ec6ba8533106a22044199127105e445411883ef07ee119c2008dcd05fe1744707830305c612fc22b8ba4897f00c468f84bb098212d46f18df51b624d944378c6d0436382217fc2311b2200c468f85f107ee0ff42fb8e15072216b41b982ff198a0d0425f45d180da1b146ba866f06d61742337c6cd0f561ea43c4859d095a130401c8df48a671eb43d48dcd00da2ff492091a705ba383c3ac8e1488f711ec1398df50982373223dc47b0a6609cc6fa45339b2200c468f868f0d721b5c45c88b7222a42748a79303198a33c4298c04709cf01c4258c1a1013111f645c8eca88f709646a343a581ea42fc1f3907c857715ac2c8426380160b5c16980a1222103a620c80b321b1033e1fc83eb06bd00ae8b08e2102f238b2013c015244900860108b3f03fa2c1a010c1f303ee2bf2005c3a5128e00ac013800b115a008423e8dc6804f2094010c021074a251a010d4c500170e944a3800b05762532005c47b004219f433786ff004e245c13183a5128e14c4220800b083a189c387843916ee0c348dc402780161074258402188f6002c1d2894712d641fc48380270576008450c894d01d2033c48b8c2911e642346e3861d27f24b5223dc90d00160e944a3896b0cfa19dc337847b0d02139c4a09107004203a425494111b8d14c61d2894712d6154c92489c48a1b10e49d844e7874a14c225cc41d063e) (ReplayFast.packedGroup 6 0x1e442d887d90ca2064c2c881a3048e2edc5de85bb1775091e1238256834717dc2f885b107fa0fdc1c98d4b19a2068c6b74257806210041f7855f062a089c1698b86848f17dc3cb85e90b2200c420083ef05ee157c11382d3062a2e042dd8b84844f1eb465f4193a6ca0b044378193151d07a63cb8199008e1e44273879704c217dc2f885b107fa0fdc1c981e907de11940188247044e332467a8f7708ae498c5e942478bee17c42d883fd07ee0e4c66a8d271b1e0dec114c5a31595089e2fb85f10b620d0c6758d411c22115c1b885a317a507a60188d4b19f20d0c6b541a386ea168c5d941998062066467e8d19068a32620ccd17906860d1c652419380620aa467c8c4905563582042c3751a8901fe36d92a480b700c468d8341198500f6002803d00fe016c01883fd07de0d7c6ad8d8307ee119422b8ab480b701fc02d803104f234346c18d5b07de17c41fb846508ae02140d084ab0326066414d82a51bce21e46ce84c7252237420cccd5b08ae05dc0188d0d15260b046ce81e901b1064e6ad80311a1a10041f78c5d05a20a8c5494085808e01cc04c407f806234346c1805b04f201cc1a08cb500fe367404284b51b71021602385f107ee12c4255407f806234341a183411bde4d8c65a405b80620a0201ec00500d600f40188d0d183e00d46c18db900c2064c02d8177010a1fdc3fa911522ce4d5c6f7878b24aa37ca02dcd830326307c03f805a832736e42618c1e80ff00c46868d8307de0ff403f936306c237bc1a1819f163d01fe0188d0d1b060fbc1fe835f032632d202dcc1f044e016a03dc02d00db028435f405b8332294a01ec005007a016c12c80311a1a360c69b9163002a011c0258cb51b3a090c410909d22ce01b46fc859d1b7212d46dd406d9a6e0dac7878db880b700c468680051b0601ac1f783fd19c6016c19a836106be4d8c6ce82590d32010c69b8069043a208484e91a70f1637ca02dcce3006234340028d8300b60d0c1a08def196a4d8c6ce82591a6e01ec6dc405b807a001412c8ce31b060fdc1fe838f1a6e0dc40c18b1c807b001402d8dd1006234346c183ef0be217a41fe806d03420d7c65a86510682192401e8bc480db0fdc2f884ab000a016c6e880311a1a360c1f785e907fa01b46ce8651035a19249b183611bde0d0c55f406d898e374202dcdb9006234346c183ef0bd20ff42fb805b03420d7c65a907d068201b46ce8593096a15f45e0406d996a00c4686840107de012c43781811bce149462e82d9038e0aac5a3405b9b7200c46868d8307de17c41fb83fd0bee338c2d781ad0956168425a82591b3a0e3c69b936306e20d846f783431765001603582ff000a016c03f8c1f04de36e403f8c1f1ab6068c1e9806f00623434702809904ba31740258d370546367403680d91042427492085411bd5068e6448db900fe307c2f883f70bee068c0d2948d0a5a338a0d1cd5b191201fc60f80311a1a10041f783f704ba34dc18082e1034601c47028c5d05a214da0d1cc890be20fdc67181ed135501fe3c98df31b7200c4686803513d1016e03f805b061a00c417f81a300fa09ea010c0210cb22d320d1c05b000a068c12b877f10de130411441a380b601fc17f806b0f321e4c2598489116e459c0d188511a89068e23d8031091222e445b9115213a068c6828d2f26f6491c91a8c5519063374022806f08cd068e8b380310b3e49546dd805907a633d4702937b188901fe03580310f26097403f8c03185e305c34786b504ae481c45b859f22ce45aa03fc4d900d61e4c03f85f10bee0f4c2d6819b166501fe1fb85f109560e141cd87a907920f4c55b8ae5158a4d24529405b80d601fc0d18d23070e1e4c02d8d6f09b2347445b91671d6e354a0d1c05b0d72068c36b8831116d068e2608d5280ff01ac03f805b08c61e6412381a309b209bc12bc4c1182d068e35c85f107ee1b5c45c88b7222a427412b86bf095601d41378c2b05d62fec07881a3225a305a12bc035090a229c16e912a848f01ac03f825704de301c13884e91a5d01fe01887a919f2118c3ec87930c8a091c12b807f19e9091e01884d904de300a03fc0311a3609bc601819b00be4acc682400580d60b0c002805b8f3212ca002c4cb00d601fc18b82ff06ae091c16184d109ae017c1cd8031000a3b2c45c88b7117a445484e8397090a10c43c98d1b17e600d410e88a7010a0c94a0e884d03120e02002c2c300d601fc18b82ff06ae091c26b847d000a0ba4161806b00fe0c5c17f835709ae1ae4103911500b622c2002c06b00fe0c5c17f8357048e0b0c26584d700be1ae400293710dad0ba6035807f062e0bfc1ab82470586132c26884d706ee0de435c839b0f521d043b486d7116e1e641e7909d17e2382c5ef848505d210348ba845880b701ac03f831705fe0d5c12382c30996134426b837706f213241cd80310f52016c13d846317be103422c886510ce423425f8b9706322eb4145870d17de216225fc2870de24fcc42c405b8d7200c436b88b7117a42741cb84850e220a2c6eb8d1517de00d410e88a700b612fa26bcd330e5234fa268c4cb0586091c03582ff00fe0c5c1ab803109a2345469f868f00be08ea268c4cb0586091c03580310a66017c26b84d10f26346a299c2c3062e1ca469944d78d6600c402f92d3213a22dc61284d10f323462268c68f0475)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b541f783fd00c21d9c2d68bc3146e1e8a030c00b007a016c2fb85fb006217c42f49281006600d4034820d0f5a1eac68d86d10d0a1a1c76b4033806216742cf85a11a3600cc664405b8016001401a803d006e01a410680310f5a1eac1f785f10f520ff42fb868f00c21aa49b1868506be1ac436886d70b5a22e488a805b178e2f0c10e8245007e2ec43b68cc280b7002c01a868f000a00f403487ab0f5a083401b80610d521a149b186d100b6530c6be83411959016e02d8d8e80c3002c01a8005007a00dc10686d50f5a1eac03086a50d0a1b443d14061800a00d4347803d00d21b540308d871b7a37fc35b9207068622e445b911522ce1e8c10e92c50002339c256859d006501860058005006a1a3c01e803700d208342f883f700d601840cc86b7240e015445c88b7117a44548b3839704364b140368c4d19aa01e4078807a80db0d0c61f8ceb185601e4258406b80620ff41f7800506c200d4347803d00d21bd410c8b81222a161c45c828d240e0b9201bc00b00d200f41068035000a01ac2f883f7006e1a3c03f8d791b2a1adc90388b9116e22f488a9167072e453c9628c3f19523364609804700f203c412c802d1a9e4dec0368c5080ff01fc6be86b70d1e14249039183181e22e445b8ca5010a459c1ae407f8d1e1fe403f809d0a12371404180430d1e1eac87b9115090e300406c821d0aee0cd43b286a30df236f204ec68f0f56305c6158c3d240e0cd445c90f7222a121c60080d90aee1d9435186f9184501fe3fc868f00fe371404e808391723474041409d964a0274656407f964a1fe434787ab187a481c19a88b921ee121c2bb809d19821d9412c86a300fd02762f883f70956021607881a1008e0ffa01bc0310bf617c42f485f71a024a04346803119fa021467c803704b2300a042c6b70d1a00c467e83ef07ee0c349038509230622dc6018c9922ce4b142328cc9033a115c0d08b2680ff32e43978ca280d300d43bf8035007a136426084d3182e36d44378dbd05ca0a343978d52807b00d436a8005006209f401a800500d61ea401e807f0d1e01a4298878b010a35146938c9d0d6a453c0cb9183222a0a7c69588b908a6012c0c086d70fb2157c0a5408580d214c43c5807f0d7202146c7817d00961aa48b1924f02ee2cbc2bb868f1d9622ec88985cf0b3e35f2042c3fd07ee01a4298803107de0d7c3c5839100fe021404e81a30096458c0f484c1195907a600583f713ee358c32a41a38d721eac2f485f71952164c2668c3721d21d9435186f3197102761b9878b19850216347914f032e0d044139115224e22e41d38ecb06e61304041c78b1b9101a61fb807f0be201a46938ccd0316020c64e9363013a34aa041d14f0682209c89383a70f160212034c3f707fa0e3c03f806919aa020c652878b1f0a363a0becca5230635e2041c5f107ee4d8c04e8d7880d317c41fb8069010632549b18cd9013b13342554083a29e065c1a08827224e0e9c3c5837319dd01a634785f10f5217dc0c5837100d24c0c61b809d105e20cc2699115224e453c1d484530fb21e2c2d8808300964d8c0c0855f1961020e1148dac80ff00c467a86b919fa17ec2f885e90f5217dc0418cc90a6232640cb91831a02012c0c0878b1a360dcc03f88331e1e4a0203fd12700fe0ea2041c6b900620dc40348c371a024d8c64c817d0f16168c68d403d806a001401885fb0be217a42fb84b3007a33f467a81a3033214c46648069010602720d1c03119fa33d40d18cc903160dc416241a3806234641fe83ef06c217ec2f885e90bee14c42ca8c990afe2f04041c4c1250100f60028035007a14c40cc8083034635042bf8c9c810717a42fb83fd0a6216540cc803107de0d840418bc0834700d435c8005007a12cc01883fd07de0d843d480831d962f1c45c88b7222a427410e82190076105c37a8001047208eca0282850e1e1f7c41d408380620ff41f78361080217a42fb877f09a613040258db51b8a458c43781a11b7a16540c08cad0a4a15fc62a82d923f901fe229852b0fb100f600280350be20fdc25585f10bee16bc1fb83fd071e00c41f78361165e00f4260819d1b8a34bc66e820906e216ec5d9403d8982018201ac03d010609cc01a40619b8a0d0c6be405f8dea1bcc5c14035807a01ac0418005006a096c02f87971855017e60380311806303c3d687ab07de0fdc1fe874f06860d8402f8791185d017e005876706e60e444f1807e806b00f4041806b000a096c01a805f0062130c682405f806233d467e85fb0be217a42fb9281251a1e4468d4035807a020c035800504b6017c0d1803500c235f46938b9b03364972030c03500c2371469793571046310a030c03500c230fc3fb87f5222a459c9ab92550f2238420d1c03d0f2e01aa02fc03d010601ac002825b0f2e00d42618dc51afa34bc9ab819f00be1f6a0c9c3731239020e01e80830f5600143d6800b293a01fa041c03d000a01ac01883ef07fa020c3cb8360810701ac002803d032601c43cb85e90bee020c34f804b249e12c42ca40838f221e5c0f485f70bd216440d1808304ae091c22b8d8a84af115c6bc42478af62f0425a84571af9020e0188cf91ad635bc0418d4e834717dc2f4859107ee0fbc2328bbb07ee0fbc2328bb70be217dc2d685bb1779064e0358797000a07a41fb83ef08ca17c42f487a90bee) (ReplayFast.packedGroup 6 0xf7c35cc8fd0402250a35bc32526f91ad6106821108924f0a359c6071b091a4e31387c08d230a1438787e8871b26f433f867104161c0437a8fe31eba0d0c7dc438792460c5448742a38326082c040803913ce280c44c90b11ebd064e108820b03260f9c34883c506c24294151437b8d260dec1c38f1886f70dec1c68f8e8d273ef41c68f208d231acc34881b90d26064c21f843d0886109c01486b50c5e1adc18889bb1396104c6148607271d1ade0c9843f12291ace34881b90d26064c21f843d0886109c33f867900520f3c39189530daa1b8435a86b7136e277c4ea86070d651ad652189f10d6a273a35bc9530e1e3fac3cb8fe88d67156437a908e8d271a4c0c984430d661a4435b93bb03ee25ca35bc6910d661a4c0c986b7277610fc0fb89588d6f1a4c348862918521a4435986930d6e4eec0fb895a8d6f064c21e891d11e606e40c98427064a50749dd81f712a91a463498193087e10f42218441133626cc4cf8627133226cc4c9867f0cf219c438087230d221c3c37a8df68d67064c21f8443088219fc33c86710f8e1c04359899313661adc4cc46b3921e19fc33887010cf2064c3e38693087e110c35989f113a21ade37a8fe08d67105c31481b9032610fc21e8443084e1d5c35a86b313b627f419284788d6b105c50089e1064a14fc14291728d6719fc33887010cf2064c3e3843f087a1acc37a8fe113a51ace31481b9032610fc21386910a7e238484487bf13161d9c4ee86b18ad6486a349c029032610fc21e84430882272c52189b113fe277c4f781b90c5e1a46192841308f1064e1e7819307de1192151c3c112a5064e48786f5000e432420d841f080a0f3c00b802508da031c48185a511d61fc430a890f123219fc338820d0422082c4a987010f2e0a8c34883430f223d4c9e1819300c50a8e7b18fb905463a6a348cfe31f0e0d0442346879dd63c0c1a18ed88b170e7419293008053162c47e858b07be19c434186870eca005c01481390fae0f3c23687a704e61a32347c56123d51a360c8819b033a3882345c3cf18a51a1e1ef86858c6647ba0c2c1910336061470e467d83360674a8246778cfe19c4107820b25ae1bfc16c43df8cde19dc49181f50cf90ace47488ed107e1fcc15983df08b11a0624087fc8cfb246430d9401074617c64a48909085e17c233bc6770cdd19663e886588cef248c0fd89028cdf162c47e465f8c36539a32cc01f005218dc457464f827e4c022fdc67f0ce241fc21286ff297917ce31990828b1719fc33c86710b1617ec1e981b30be650044a489230fae487c9da831d121e1c0448a87230dea1c3c83945fb8b1619c434189230fae0f4490f91eb276a0c741398553121e24543d386f509ba188c31a8c4b129117ce00b80290c2e186c09d458b8b1624249d2891d085224641ce85f1881a17cc22c830d06264e1448a458b881a07c42c585fb129224641ce891d0c9e17c4479464f8c5e0834108899718521d9c48a8445278517ee3e8835d074e25f41ce897e8b1710b420684530cfe19c4105858b0be6116418a8313121e245483f8425139917ce20688670be34234631852b125d174630b94008b9f083400b801f0416495c4a945af8fa2226a1ccc20d0422111c0b48781073116ae7888f0c8b17248c0f889028af318cc2b0864e8a6f16b42d78767027e4f7229ac341229e065c89745338dea26ea297c091044209da296c6f50de62a5a284c4e11cad032600d8011019105ee31c817a89d321fc2c2812a89cf0ca41d8836289bb47bc3b244d788964802268c6350ef247a4a0044cb88960ffa264c30f22e112fe21f831d2109006621f8018895b107c30d8e2f095a41f2259c64109634254859807e80330f3c00c44ad864e0de45df44ab867a506a244c28f0172037ca014487879606b2242c6350faa110c3e5447d8e42323223dc5951a921642233c4810a1d0ffe31b9201001614621fec5610cad0e9e30d9420872f1c6c38a803c87274d5c3a0882111a21dba1c6c37506e23e4a1c3cf2106e63c521c2c63f227d0236049808d00590e063c0815f0b650de6050804d00150dde84a83e703ad0d763bd898286af0a3c86d83e705a50c5e3a2858b0ec90bfe2af8f5085ef18c468442eba276420a005c00b0a5d0ba600594e285cb002ca7442c5801652fa161c00b1a850b060058c8a8553002ca2d42a580164fa214fc00b10110a360058cae84e3002c8fa4257801633b2125c00b0eb5091e0059230848b002c8af423b8016215211cc00b226d08a6005824a8437002c9284219801631ea104c00b25d507a60058ca08347002c2f94199801633ea0c0c00b1ac505f60058d7a8297002c687409d80163492042c00b199d020e00584dc80ff002c4e0407b8016253a036c00b117d01ae005877480d3002ca2c40678016440a030c00b2209016e005932480b3002c8d6403d80161a12016c00b005900de1d99132806b42ac568403380961272002c00b006e01a401e820d006a1b5400280310f5a17ec3d585f10bd217dc02d92810d6e00cc030833500d61b4434288b30d0e06649038055116e459c9628743095a3324601805900ce4b3c1c680f1034231d4667910a80d717dc2fd80310be217a4940803319fa1eac3d186a926c61d9464c8577032e4c1c2e74061807a016c2fb85fb006217c42f492810066001401a803700d2)) (q (ReplayFast.packedGroup 6 0x1f168f58a088f3f24c430886f327a5158e30c85628eff3a043e2921a8eef07c42b081b908ee11d4a73852b0cae180430d89890fa22644379862f27a51dd630a861113111d9637985a48e8f1bcc350471b8c2e539a380c09703611b9631e93bc8d73106c8c942f3847a0ef4222949505e60c2a343c329076647cc03593508d070af4065467f86520ebc6ac8dcf005919e628d91fb226119de23a847710b519c62af90ca8cdf1114a1e46598e7623bca1145fba96e1c6a2f8c3190f91091e31b82470a311756291948e8b9f1024a704539888a0c741da943c874b19042798621013a0e941fb83ef0a32002c83e43a5837a0e942ff44f58b46167c79244cb884a075a259c3f1219912c646288c7211242342ea44ada1fa1952254c6330abe48e2230cf250b3e3caa22ec45d08c22c0c0878b3088c3041c0858b5688bb2d4458f81091781116e37292c6843b011403791b100da3812070c3471b2e087200bc01701c10ffe00b84b286f3005c1bc408d802e02321cbc017072d0f7e00b84ca8733005c1ff438d802e12c21c4c0170959098e00b82628017005c00542e9802e0ba2172c01705c90b1600b82c48587005c1614387802e1d1a154c01705510a9600b82a4853f005c14f4257802e095a125c0170495091e00b8246848b005c122423b802e08ea11cc017047108a600b82288437005c10d4219802e0862104c017041107a600b81e88347005c0d14199802e06620c0c0170301052e00b814a813b005c04e4085802e021203fc01700fd01ae00b806a80d3005c0344067802e019a030c01700c101b600b806c80b7005c02d403d802e00f2016c01700590be65698a6d03e22a0a151c1d103a60f9c138c5e30a3108462bf803f09e9064e3bc8c7e802f064c00b8210832708440c98922810310e484c4017802e17ec0404193802e17ec0c942118546248c1e782a31246005c0c9841d08da119422087d7128624240f98902841f0a148cf420da112509a105c6f9241a175a014c4170bae1be49d14025864a1f9200fc8e711da21243f993fa802f005c00f892308b6117c1ef401f802e0e6c186801f085210ac217842d123a24544a48909218248a432182f9071244f200fc40d08a61164433908d0cee1034631892f20fe243c37a853f28ae250c3068935115600a200bc30d041a005c4918211041619dc00f835f06c204c4091874f126a17c447e860d071a19640fa8949085e1fec2de83a10731007e33b801f123a248c1c68029070e1ae200fc9190cee248c214839d0e7e24d40ea80290be1005e1068923061a19fc3388017041e007c105802507ce0fbc22e8701121e0c8437a867704e22464230891d08520e747b18b930e7e1d3c1a3893500521a1c09286b888c3248c108838d00524f5c35c445d841a109433b420d841a118422e83df8cfe19e4338831d063e2454380890f0dea02c42e790c90a722522106c67f0cf219c410686830cde106c23483df087a110c220843f123a252448484a9122a1c3c0dc8fb11d9a403c0a48417063e243a337c67f0ce2082c48c8413063a0c7c48a8701121e0a1437a8029128614fc8068e071f16238419b908910b212bc21b8431129224248d7891c871b248c484838d03ea19bca1c88fc8933088c8b440af8b1a1264057475b8ad618e44154399923a24f41cc890881c3038406d802d048e51723acc27f009209e23a2c86d0a3113d607684f483c715b40f147438dbe4ba2398c6f910c51cb60de863b0ad64a0c60647298f4200e43d34171802a00440b847238f02380238dc9d71d2908a61d9822881d3184c07446ad88361ab2270c4c309c11c461cf93488daf0c4436b4587883a4b8215dc61705750d7631794da867b1f441ae42ab87de161a150c40f067908ce15582a0840f081c1194199817e06621eed0b3196d0bb61ee82ec8e1b06e447d4707881e4c42381cb5f1bd108a62228228858b108c16246f188324bb236bc4171a611b4645594a68d9f0f2ca3946cb8866367a0bec21102f91b162b594d28d7f04fca69430988861f4c18446b58ade164a33bc2a3124517c635c89228547240c0ff82a31285173e10782110f52110c2014533889a100a1c7c44d071d0f7e33f8679088646da1a4c39d064a0d221c7c72106050e36484894303f2248a1c3c20d04224f1a151c90303f623f4481838d08a60f7c1e582a304160f640ac83e7089653241c3878b0b650e1e151863108a619fc33886530c3219dc29686ff070e0c847f342a392060a8c1c6c1f112110a8e151837b8fa2034429390c085470a8c4a4890306f60e6c0f8861508a60f7c205821112124e9448e893d131623cc84687b30b4a1d3c60286f5121d0dee48181f10be10a8e48181fb11f902060c98671041a005c108820b0b9e05dc1e98953293a1b841c382a3066a04ac927838d29920d940d0838f123a0dec3c8808100723d7c7f687f91f990e36106820b0f2e1e347ca8f5f1f7e3fbc7e683730d32010c9a742a38326173c1e98953070e1b84106821107be0e3415187971f2a3efc4a18fef03f20dcc35f8908871b00e449442a38326173c1e98387293a083415181a1072a0dec48e42a383260f7c2e783d312a60e1c37082a30fb21ad42998919073a0e32299c67f0ce21c041058fbb1dba3d5c7dc83470a650a8e15187a08d7f1ddc48e45cf8d7e0f242e746bf8326) (q (ReplayFast.packedGroup 6 0x252a238c3d508e205dc0ea9447129624c41f7872d127e16fc3fb43db87b614fc44a43db88e20f6c0fc8775266e24dc5fc89f30b722fe44f687ff13391dd651989a914561ffc2dc8a2c88e3192432384708a2345dc2c143db87b614443ff87750c520c244d147758ffe181c23b84750612283450489a320fe4cdc0dc89bf13ca217c20b875711c21eca288c3db1466285c51d862128c643cc2e292c30176289c08b808d07a250ec01643db8a22230451f85b914750f561ea893f10b6221c2dc85c10c4e181c32483db10f21dd244ad107122121e63cf893087b70f6c43c4775941a28248838775137d221e2e086270c0e259c32483da90b724fc2df85c10fef1fdc47f892b091a2e440ea9463288e50fc49283e7017617b42b781f9005a42cc485483b8eae160a238c60707b71bcc238847708ea143c44588e907b61ed23fbc93f0b7224da288ca110b7228321eac3d50c4e181c0de847708ea14440ea9107288e345c1f3840507de02b43a783d90f66238442f81b907ea1fda288c3d5126e14440ac83d9084e21b431385b30ece1efc479908d17f2246a3e3c0a103563534022802c8a23189c303847108ee11d43e39337249a02b448581b910be1924443851112611f1e313860708ee11d448d8bf911c2217c29bc1b912150f5647f85cb07aa171c49b43e18f7e1f043b3870b29350f56313860708ee11d41ea81b90876216c479889487ab187c313860708ee11d429b83d507c210d4217885f11c21ecc3a7883b134e268c92190f10f8e26a241dd455062e27e229bc89d107622ac2b58627133a18e4358878113420e7c1928536912b22543df489d913a0c5c1008a04862f18f4455856b0c3e06f4453909320fa164c0e9875f07ce0fbc24883170a32029403448a78c7a15ac09788a1015201a437248a18c7a15ac30f81bd03ce42541bb806907ee4afa44ec20113451dd637c8774874b03741d248998402283244ac7670d61223e1bc8518910742a404e4881889e1e1c6d14873815201823cfc5570f3d21b60ac8123090d21762eb830f28ed20ee31e8676905f15cc0b1811d254d1fde2388475132a1fdc4d447c7815a1f1a0f2c12503aa518c0f24825888206020f2d44707d202ec694823b005a0f9c6a681e48fbf112c04281e48eef07e44a846a18c8619da030c0611ec119de20f84410719188e35680a6874f2514193c677064e21b43118777105e16ec51383a7130919de193886d104a188c2bb86a10eee19dc5118a3f0c6a110c41d8653281e50b430c89ed083a28b440a89c88cef19dc0ed86230eee1f162dd86548cef0c9c43688250eee217451389a708de149e2938bbe864f188c41787c5036e183c43985bb0c5619dc44a88250c461ddc4d38327027e1f7c2de89f9274a2592439c77703b61954417885d8b76188a3e2c86d100e20bc31187770f8a16ec50d47c5905e209431187770f8a06e442e83890b76269a42ec6230eee16ec4c247c5905e18ac3e28872905f1a8449f47c5904a1f5c2a986568c471f144178623142e174450647c58d0a188c51d93af131a1f542378635036e1a8451a91eb0aa6194c30c8a2b10e618b44d68541177d1d1e3ea83a68c47188c41787c5141a26044178747134618cc0dc86a1105e284431587090aa621cc2af8a088e8f20bc45589e50c6e3d442a9885d12c20754a23874707ce07ac0508a090a32518c11d485d9ea2154c31b86a1105e284438889f5088e14649008823137e1bd43ba88808f8b188c31987d7119e2412311c6a10f8a2174311862b23de28d242ec88f0f8a220c1e88685135a10ec3eb81b708ee11d430a885b10ba23cc47592ef0f7d223e3e2863723de24da441c7c50d421ddc342883b143d1f160e281b70d4220bc23b8475142218ac2958a090c262174475882f0f8921ce238847708ea184443948818a5628223a3c6f30e8e1dd44c09107137d21e65158b9112cd1a8631886a10c36194c436c7d7104b20bc492477588e211d430893df0bad1a86295882f0eee1dd435089808eeb1dd4184894a8eeb14ac3ba882f0eee21b448288250d4328143508a08904b2094318890b143223fc3bb892b23de172449b48258a561ddc238847708ea18bc450888b126220949ea48738de645f2436c1b71209218e279911d0ad6070c0e0886302ba4ef2431c067005a125c2c9485580d24a12429c0050bfd20be417852b12612146a31884d889e0602423c49f057520ee41d85c90b8628d241dc96d0b7625c241ac55322a120ce2128813017241f405f83de8f3f11c423a879e9063045c122482f8eee11c423a86f30c22103463188e911162094287482d88ee11d4315938d131520962aa892a8e8f11c423a87468d431bcc23884750aaa1a823bbc5610eed1e7e20686110f3d208e30d842510260de483e47f98652369a3cfc6f327be318a3bbc77712163d4448287f90f3e07ec47f479f8eee242c7a88905036e466c4a586370ff246d42b185e50f3e18ac389893e90131794a6947f98d1e24923fbc5d70df223a444585168feb1d3c3da86ef18d11f7e23b84730eda169a3edc61b242d1e7e23b84750f3d1dfe3bc921a8eef1ddc295877e8f8f11c423b84750c22217c44386f30a2d1f163b289808eff1584a7386570bca179c300861b0f8a18bc316894b0ac21f543bf8a108f8b06e423b847510be23843e287651209) (ReplayFast.packedGroup 6 0x2fe447090892846265c35d88e7109223b43ab841326ce03fc0e2817708a6080c40e841f087606e449d943315960c943b4886106960a1c10a88b08cdf0f7c543843b0c5e0ab4186866f063641fc5568ae90e1b1c3c850466f95360d1c1ef841f0a7e238484484af21c22ab228fd42715590f7e5438a7103e22b5c156831f150e29c40f88ad703e62bd48f58553055a0c3454d90d70e1e0c745564347950e29640fa8ad703de29c420f81f715ea1f5c9cf8acb02de05041a3839b078a2af4192937d0d0a2bba1a3c7d7033a3cb2156c34715ae0ab41ef851f28722af43378af70e1a1f2e1ce88948e1b0f7c156851f28722af430d870d15960c9445782ad0cde2bdc1a38ad706f62a1c21687ca8e1b0ab4416866f868e2b5c21783df055a147ca1c8abd0c3619bc9d28acb073a22ca337c3df055a147ca1c8abd068e2b5c54388ad0736115c1ce8acb0cde22a454d466f87be0ab428f9439157a186c1a38ad7081a1bd43868aad0a564544574855318c643b4470870b211235fc33748ad868e2b5c21783df055a147ca1c8abd0c3622b456588b3864a1f2c457d07f084a441c574907d15de1844a3d47cb87be0f4c3e548ad87be0ab428f83bf0f9622a684d806c8f970f7c156851f28722af41a38ad715360c5437a8b930e7e3ee43a78aef0cd6511c09294668a3f0f7c1a38ad7055a29c40f88a87274a2b2c28f8abd073a0d1c56b82ad03e21f2c54348a78896135c28c814f0109226685a90af0b9d147e538834715ae0ab40f88a870a3e2a6c37a90b511d220fc87e852b155a2ba405994368a3f0f7c156834715ae07c4543837b15ee0f2c206889908ae087c28f8ae918c61bcc47487ef21fa2ab438787430e6e155436a8ccb15c12266156834715ae1f2e1bd8af7085e103428f8ae918c623b43f98459062621e228fc52b05590f7e1a38ad7055a29640fa81fb150e29c40df86370c360f7c3d4844f24524304859882315361f2c56583dd02e22d7c21483a10bea0e64162831523122af45c9873f23b21d3c28f8aee8f970ab419e83de848f186c717907d009a091a1efc34715ae2bdc1568a5903f629c430d81f5150e18dc3e58abd0746229c54d907f084a204c574907d009a02e412383df15962ab4192937d15de226438448a7868e2b5c1d1842f03f629c40fa8a87055a173c433908d0bae0bfc57447cb868e2b5c1568a5903f629c430d81f5150e10342118c4f1c5e04b41238acb07421f2c83f80b915d20f7c556831328ee318a3e5c2ff0f95214637a883c8f97108c717861b189e04b41238c970e064a12123c447048e02849004347a3960ab657a82ad068e2b5c105c1f9150e080452c864321462b2c87e8aad03fe29c420687cb15360a14187820b157a51e41ce8aef22e2511c4288867015a2ba487a86f9286d1f2e32190a3159643f455692292182441c57787cb157a0c4ca3c47cba1524934050823a868f0ab4221834714e2107c5864347855a2bd40fe8a590fa64eea156caf5055a2ab43e58ad703f20d1a3fdcbf911c242249fb876712f11f2e1568aad15ea10fc3e5897b07a229640fb83468f9729c40f98347a1fa2a1a156caf515ee10e43e58ad703f207fc1008a8714e22964303840d05c62a6c142830f04162af48c58acb28f20c941ce8aef22e21feca23812510ce02b487a8c9f068e0ab2105d24d266e02b41058ae885c7080452c81ff14e207e454384390c4e441c5778271157a2fe43ab88e111ce422442588490f82462c5659479064a0e741a482e306fa03fc09f83d3035909c685490ad249a048c2f280b9047609c41f880fd04891f2e57b82dd15ea1f2c538870f095e23cc47b908d0fde181c29f8a9b20fe2ba4379855718c61ebc39a84130e9e1b5455e83c1043e0ed46ec87a2876b10f41da897a8f97189c0db81fd03e629645438441219e2af420887cb141e2a6a3e5c70f050a0c4423c8081064a034ca298aca8ee318fc3e58771034522761e5822c9133154c3878742912f1f5c4034895867a2b2a447c4af10f1221e05d823a90f343f455648638fa22dfa42dc80715d120b619e8af68fef1f5c9cf4743881a0c4c87646a98a562ba2239c6150c2229c4a318ae8874f1aa424d40a7814e0e9c0fe81ff03e6249447f890b143224fc31287430fa648a43c2813f08e51d0e05381b7074e18240ff892503e6242c0fe88ff143224fc4a5882d2316247a239c76708e50e161c2874303451e7e3be8773007916de2798c7288ef02cca0244758ad6190c2db4473814e18540db847708e611d444b47778c3a218a3bac4f30aba3a02396c11704711b96220863d111e0d52350c091262a022c016453782b60f52238c12f11420de437243278b4640720f6c63d00d207b2053c327014e25121edc56b02f613cc93e83792281029e053890487ab02ec060802c814f0f541ed80a708e214dc2e385c114760c2451a453792ea25b418485b912e111c6053847112ea25844b685b912e21ddc31d844f28aa42cc4af84290f3e259c83f81e912ae257418a839d0e7d11c62e38898814f14dc20f88ab08e611c44ba83090fa625c4053939f12a2257c0b781471e7d11c62e585c103ee11c44d78309136911c635084708a6f23fc2e585c1040207dc5028a11062e268a238ca27062e28fa1edc3d50c0e11dc23a864707b6238442f8471126e16e449f85370ffe)))) (q (q (ReplayFast.packedGroup 6 0x15ac30e878280ff014c16c807f003234d216cc07f00ba10940ea838b00fe0b6444381f915aa2ad45fc88e121121afca228ada8d7f1afc4cb488780a629fc02982d914f610940ea8a8500fe2fe4a2288e12112014c1c5807f1516152435fc767091312240f3cc1903cd03ce0a9802c80ff03cc029807f11b61afc029907f1142181418483c529aa52ac21c85570de612bc3878b7711e60c34846821f210a1ebc3a794c88d7f014c03f88db0d7e41fc45080f30612221ca5548db94f207dc52548a194aa07dc54146bf949a07dc53d407f81e6207403f80f3172241fc18486bf11422bca35fc05301e62e4418487eb29aa0f4446d8aa115622fe421d86bf11d5236e07983d100a62e4418487eb29aa10dc35f88f911d6509c5fc8ac08d7f21e4079881d00a6206c2e286550d7e02e408a487982a6045c0d646bf903a142c26581170bca179c08a82910156034c35f81de8fd72a1453c8a7b10f22a2a16cd0a900fd0456016808d287503ce0298d35071601fc0298d3501e61de41c581150efe30642f2802d0172132a079c05320fe03cc0fc8a83151629e453d84070626155c9f841e7822a00b2079c0531a6a10940ea8aa515aa2ad453f8adb10c2509a03fc12312ee493405c802d02ba121a029c1bf0c7a51543f5842520fe01fc225828f212a146406d8069017e42a40e884cb00a617a416c840320a203ca03fc7eb03ce01fa441c2d105aa1a6c83841e7943218f433b81e711b60d54a2a830915e62b3c47888831581236e1a38a5c83cf079c31e835520fe19dc44185c711432aac5738abb110f104c8ce84ae83cf0d5431e86770c0e110450c8a571106293447d839b110d01fe46d87eb20fe01fc1008a550c0a23fca2a8a4f084a18f484a81e711420fcc0b1816714ae11cc01680bf21520744526875701fe0c941ce939c91ff220c52688fd14ae41fc52a860528aa293c1ce88fa91fb109430f84cb08e311c483e48fba8aa293c19284250c7a1d5c9ce80ff20fa07442f280b9017e027403480fd07e2146203fca5100fe5154561863d212a079c45083f315aa11cc03490a911e22ad203fd4551586294421280e3110601fc55a8ad511e30e7c35b48a193722282477c82f215208e404e816700d201642394883905e220a46dc8db0fd523960ac85b291b70e2c396c15907a61cb46b948bf884a34e23f5d355117d199e3f58666917f51240ac83d30362025c048949f117e23440ff85c514dd23462e28ad4917f0f641f881591a5208e245ec70b190122ee05f802c917303e42ba411d875e087c1948c71019e373c6fe8291023a00b22f7c44b051e10941c587450fbe021411d85ef21291d160a781170e89068e3af81a305c70e5c17148b78cda3da2459c07102e922c638782850fd22382457c61b07161094036907d003620c2456c7df0bda045c950438b884a0e2a454d20b11b922563878080911f0f548794887863e25ea43cc4af10c343545fc485b81721794122823b01f920ce32094630c420e94939888706ed1a1e21081bf0652055c223945305260aa434342bf87a2110467987d311be1dc4a41818085730ae415f8402905b178c64b481d824202fc28547fb8f5644d23fac61b1065029e05392aa840f029c103400f814e003a333c0a70ccd1f2e21282468ed318343ab941a8e6f43746aa46a98d361312337c31f0769188e9bf87e123111766211824685434234a2b82a122dd147e21283fe8543176415044b1810a4a6a239c4fb22710b8e3c58c7e855b42ec0f442878fea1eca10ac4430fa6504a105c21504162bd4143837b15ed0a1e2398ad7081a0a1c156830d085e0b8c52c8319155a1c3c28f8ae90de61d0c25885530aaa1cdc57086d5012e13b228fc20b0a562bd2171c47315ae10bc1058af5081a0a1c10a82ad061a07ec538842520fe091c5748acb18c60e84862420b88e62b5c143821504162bdc171887888e70a1c18f82ac86f3189c8504287842a0ab4a408a9b042a0a1c57a863707121f5c8f78a710d5a2bbc55e881510b50a1e54d8417042a0ab41bc8a71036e07f452c853f11c242241438af719e61f4c1b68acb26822af41928aad050a46a21bcca9b042a14fc4709089050e2bdc1a3c7d30c450a1e4478215868e2a1c156830d042a2bdc143837915ae07e40f8842d15ea29c4a1c9107157a2bbc3e5873e86f30a1c10a8af7068e2a1c20e847315ea07cc1bc4473888650b2143c21515ee2a1c1438ad703f207c457a8a7107bf186ca0042879536085457b8443068e2a1c46087d314e250a40f9828715790de64608a70850f2bd431a91ef28022bbc30c881515d108561a38a87055a0c3421d83df042a2b5c0fc8af528722af4143910700da2bbc39f839b073a426c5654287868e0f7c543821515ae07e457a9439157a103421d82ad061a2a6c1438acb073a1164433908d0bae1aa2143ca9b068e0f7c543821515ae103415683210dea11141dd9315047a0a1c1f4898f072204fc0ad8767132e23cc47c908d1036318ca2b835d15d211cc069929b00590a1e1a383df150e085456b81f915ea50e455e84450dea186c31782ad061a0754717907d15de02b4306875717f21fec8ea88e106f20a0c8449342842b0f7c1a38a87055a2e44577866f15ea50e455e8bf911c2422410a8a9b0636147a10ac0a7150e0d1c1ef8b9115de19bc57a9439157a) (q (ReplayFast.packedGroup 6 0x1ff42ef80ad03ae462421180ff1076293223bc6f305ba11dc1908a5d0fa23f9a3edc70f13d511de30886f30e1e11dc58889fb161511de38786f30c22103448a874325f627ac47485530c5620fc58787db160e11dc57d435986b213224cdc62f25f50cc631b91ee80d7111411e83bd00d60cc214ac3eb052a326a4ccc3151491265681084cf1ce9264e2aa8a528a131f74284499194960c4c528492d948a02cc5244025882600921b3c92d07f20d9a4c7c42507190f763e880d10b5e186c1ee4543884629321f0c56107c10c5e308831710310f76321844f0f5243042a183dc931b190c22792292166366a070c69701c1262686a853e930b16f45734983883e4f8a4c0c41b273d04763d4811c92ff10944bf4145828a050c53e497f889e190c1c64677852a19da28fc4470a3d240e220831f120525ce0fe8a748b831704105496d8b82008410549578e1647820b5c409080e2a3a010c02121fa255c0b58a4692cb1d6c12549578042511469a816b00a6292417a94ab083e14fc47090892846265c3858767243617942fa895692070f3c4bd416b80a607dc69a82f5083e52a42b594972382486ca6992b702d509f611e827c8cef11148c945cb94be02cc53b4317a11a2452010c3170612008433b85cb155119de0108aec8b97008418b88a106aa034c3138493050a240c2e3c31101010086010831711b6292c31e89750cee171c5554021862e00842e5835501a6297402984af11ee21141078a48922313c44b245cba956189c4b68021862e00842e589730c7a19dc48849738872189c31e867728aa1104029852d0aae1c3c6258b7712e60c3484245cba95607dc02985cb14ed0086010831692fb034c1ae402180422974313896d80a6292420b92fa804307f4010945514ce014c5308a7508620de6387831106f1172e2ab870f0b9500860fb81fd0c8a2d142ab86f30c4e10e4257870f25f60de42e588f3080a25b41868021211a421410f83c122da0fc488c497583fa298a4b9ca91151e23c454c4971850a468a4b6c41908262d024b5cdab14c5259e53a80b3153d0476212811c843b08749154831824220c24a1c425128525960de941e92571044495434d88420d32464c421119122fe1e388be92c70f4c83d420f8622083a35cc43d0d71078e3d581e2923310b448c4215883608522f8c28f0be1258631c928e856710241594199859e0662175c61705d5124e0298a9685271e0414943179a6a0c5c1008a4b062e08040298a4914aa175c4708493211212bc52e44c98812132242ec40d10b90c5e18b8d348b97105c18890ec862f2944a2485cb29720c5c568489b88324bea249d4550926226a4afc423025a07424abcc972821240e576870f15510dde84a83f312060dda4a9c74d0ec200f2249c63912a6509432287d90ef21dfc2d985730926430469a495392a6014c32285651272255a4aec7930b65256e3c9929692b309e413f80490131255e335875112ab14b47ed495380a60c823c3c7930b6111d60b4878708e9254621a89508947012c251495188722a8a4a7cc2914f113e63d684f88efb1df4369494d8b0a282c169494b81e6534a1b3c6a306cd25263b385ac928f15ac49d921a928b1a6c97a4943a38222ea4a0c2211be1033e10f80cf218524f62b5893f127a026249fc04b008e164a49ec07127791dde31c877692771e2c2ca49378a4a0b5249ac6390a3224ce0b1809c92631eac37d82aa905717942f1882a925f012ca6b45f98cd24c4a239c5f908e524b683a82d4837748bc0dd47498a7617fa2fbd1dd00ea16ca16bc2d70d4e0b42239c5f72722100a148c29108e50a4e3cf8749052524ae192810727f924a626c84cd1cb124960b1833292472f445e784811799247e272804b09d9247621090b8923705649d682a9090d2466217842916e9245e36f9204920f323c3be89068e2b124427546d98096488a357c0490d5d13de0e09226817b13dc05e802c892746cc63f809d0a821c541cb84930db2139205bc0b714de295c0838aba8a671ea41478532922b1bcca2b49139502171454247f987661fe2488ca5d0b8e2bca37ec6fd1819243e2f292208dfb4f3c68b434d87f20d3237dc6fd0df600f227bc4f7005924361b3878f06bd0d8e3c5879306c5242e14986fe920b10bc21c94d88dbb02e448246d98db21b7401e49098f2216ca483c56b04961e7c24a94f889ef016427b4905817e01a2481c5e7015524061478319084a36ba47fcc8129a523ee05c80f2910f0a3c18c90c311f6456444348fb878e0c6410f808b289523363c0815f12f103ce0ae80f2917702e445d4887817200b23f5cbe117f22ee23c1c28f06320b42339c3f321660162042c63d0896425428c8163010901fe3ab8b7a80a7014c322807f13b20c24322805300fe27640c3805d0c8a014c03f89d9030e19cc0f9878314ca0f0c5318a750c0e509c479908d063e421410f83f32992233484047838ce607cc03f8a6314ea181c0298645030e2764209942711e6423463187b30f6a2fe4536874f0dde29bc1e8861d0ad61654094811b063e0dbc05e802d0d7f05749e4467380a6191403f89d90612014c545864500fe27640c38a5f07a2230c53c84af11e642344088419106e1694631874f0dde2a0c35f87eb063e19ca35fc0530c8a01fc4ec8a5f0c0e15ac95480ff039602b418f836e85b3) (ReplayFast.packedGroup 6 0x1dc4b68a4a80ef292c03b8a8d20fe25d203bcab10a7e2384844897508360adc03b820b057b262c55142ad842a07a60278029154901de03b81e8827b1c3c08ec2850b8d013e027811d027a00a425c8ab4851b10743e993b8827b04740278029156a2a3c142828d055a190c67990c11566034c218853f11c22104178870b0fa604f2156c04f051a04740148ab51432082c3128441151e0a14560870f230e02020bec74b066504760278029156a05f412b811c851b0c4454742578c82107c45283a5232105f64b68a4c823b29340fe8a64809f05f40278235023905f6027811d06da04740278321116a237c2279489030104760278215009e190c22787a9037e512486092292166108c6bb80dd0042095c0e882ad023a42a40be828d057a2634161890d0f321e12156c703298e19fa027c04f109a013c0148adb055a014c10584210c8a1f6419688818b722b52156c2ad1526482425742ad855a21361e18825024e1dc604881b287b70f0c85693370246493413885e313624642156ca69266e09c432289be809f00a41ed804f14a2013c156944912da12bc479908d20fe14fc54942ad95b6013e20d83c5055a291415b8771088225ec20d86412322146485980dd04ae142c027931d1b350ab6220896d055a21342208de50dc921364b68441055a29d23b8c44105590ade1fa802080ef11041d68077056d1b965308989095d1a1e29f8a6087eb188496186e503ad0f6e0e2864103fa512452e8441095e425447b80d3108a083c6f28a4885c70fd4002855d07b61b12109c3af110100a60ff895f00522a84531886d1156082c2dc8aaa805307fc4af802900a6082c1098a6507160b8c4268ac085c7103483f8ab90c4a4bea109c1ff04e2084c53a8235a182113c1e5877103020aa467f889d0eba0b8a109c1ff0d0e299c1e580530416262c479908d0d661d3c67f89bc805310ac0ff895f08a6103411a8a8f14ca0c3c14289c3158233cc86080d310662ae442e85d700520e6c47082131082480c3858c7f132a0c846ec49c38c4e20cc4e0d2fb157108d64af8453079608d44e093370246493485686070bc6270c4d8909493874934056933707e2113c6048a9f295a2bb43a78b7c938307fc53a88b511be113c22981810642522211ac95f08a619143dc8235137f0c843a887d90cd6246e2968fe6846b4cdc48d820b03fe19048518a67131623cc84686b30e9e08d40be818107ce1b3c2dc8a6e937b05f460249bb8e9e1aaa196c3cb0ec61b3c9d987a70f420cb49714771889e1dc444e8127109926de579898b159126c691581b292bf08044d88a4b0402114ca2488ab14ae257c52489b580a626ce2dc820a92bf108c29f86f511c223a4844883f095e50dc52e80ad245243044af81d101e202724d8c20114991ec67728341068a3d74a268fe28957103c21b82ae867718bc0a3876d27b50ad630a840f01660ad42eb88e111d621643f8833a856b1be405982b50bad0ce60a89344866f104c84684aa855f0a1437a82af066e08cc46c42afa8320ce43d882ae935f0a8443349ad87d203f24d5c015002205d24cac0d10f2231fa494c9ab125226524d5c4c709a6135472d49a99cea1304733499f80aa127a40dc81b06b90cbe197811b27511b2e4cb88f5109e1b2a3dec3bf0f79236618888d8933b01ac01e41ed89f607b24a8c3a110d5119e2aa846686b310241ac43e3881a0e7415094ce829321140a482ee875318bc21c81470eda497c8e188f707c64e82007c3a9224e003a435c42f10d51f3e192839d28e11ef60af81b08eab11243e747539fce115c806447782221952145c0ad249904462aa811082330464093802c840f106419281030ea60d143aa87e506fa0a2c103436994b611dc4ce83690f7a149c59c8389160a2efc31890fd16321c3c3eb91ef0d5a195c59b8b21026e1504a3f47bd86d226744cf9455071243f43188a4512a2292c379861308321c3c3da88e121121ef43b387d7134f47a48c049a38ac225224ceca551346291c317899c93470da41848a5c9343186ca18436994aa1a1410583690c5626763eb93af0de626749bb8a451136292a1b4c369133f2974293c46f0fae149a1b4c7d7133e29742218635090a4ccc10a86f306d2295c3b8813722b6293405b8ed10eae1a8c769499f8e8e29724cec66b019a24b47594993883227aa4a4d1cd242d2456209841915fd08ae115802c8a2b1be428a85d690773f942eb46d78df2175c059851598d623a223bca5508ee2942278c62b25f511de52d847709e243f452584f10c6e10ac28a870f081a184497d89150e8618ac470899304164224a7387bd0bca252228ac37b14b913c65288a55148e06d440980ad0c3606f420686110de6318c47088e92112222ca738655000a264c41d851514ae13c488e9401041629746d9898b13d6292c9ec8a4e8a87357c10d447794b611dc5288a55149219ac2a190fd14951b4e3e880d08a87103463188e9107e1bcc4cc82dd08562174a1b86d7064202b44968d5d1c5e08cc2a143dd867a0f721acc359280911de52d8a5514a219ac5238611122a23b43f989990de610b452485cf08ee292c1cd8611122a23a43f788e1211210340da861b29ce19544c990ed0e7a1c2c36a8863052e29744cb87671076295c3d1824b04821b4a41dc611122a23a444588e71122103430d84810a1e))) (q (ReplayFast.packedGroup 6 0x60486085650a82440417242098ebe082463f41e381a204f40d1c1bf0c86078c22781a3089e125c0c0475f841221da389c49705d104f6068813d041615ac389464f864a0e743274593824a187c90985930ebe5342323d18b158505ee87e8a62827b04f40bd877101a2075420286250c8e2a5c97d90fd1519191e068852d288e02b40ea84051722189441e90fd231600a43a88aa50c8e2a8a426d0fd15511dc60689447015a2a7c2e390fd156105ee419813d82f618943b884410c8243f48c59095159e034c548813d15451dc63b8817b0c82428c0ff8ac28ee305ec32090a314cd05ee87e802902f6034442683d1104a04a43b8484d83fe06dc3c28a930e0e2a923efcf410b42410a0bdc0d10c8205ec22083d1104a42cc0098091053d05ee0bd87848f8f17b484a44978252125c2cb4745850a06dc15a472d880e191a068c0d10e8a33cc419872d0a1243f41a38aab15ce2b2454c8ad5073a21723a2c89d21fa00a43968af315322b9c5558627081e4bea396c5b904160344151d3ad02b21cb400a81210f8e0a8a0e9d0a302ae0efc42685e3024251b40e944b1a8c61d140a784b104751d1622587df0a32045c3a285ed1359227641980d0909b428c0ab88ac88f31f4ca4340d181a211e4679884d153243f401488a9036e2b9c564889d155522a6537884d909a11e60278479153229bc0db81ff115111e623c88db0b7229a450c820a91b7013c5328a6121fa298c187918b28f2299a44ec28508620ad2349c30f0c8f0e7443540d1809e1a4c0db81ff0c8e33cc44e8a9915762b545648415064a33cc56490c101a61f4c9dd80d1061a4d0438594851555227642686478d2607fc23c8a9915aa2bcc0278abb036e227223cc64703fe06dc02785b90416515450c8d3d15861e145498ab5154a0c9420a8478916b515410548a995762bcc56a889d9432082c87e918b15561c1c564469394de1a4c426c7ff13651a4e53786931432082c8c590fd005229d45fc88e1211212bc4c58b4e8d27213410583d9084e1e1434388e121121a4c38587750b8a527a426c785231621344c588f3211a43f45fc802882f7262c479908d0d0d049e52b81f71509013e3038335009e049c0bd4869866a05ee16c90fd1a69049e0bd812687674cdc92692b7298e048c1e586e50e2e19720bdc3350a11049e43488ab07660cd4093817b0a8716e4542412790d21b941e58123035a11dc9269337036648ac85685e70e9a048c2a194108127049c04981b290d3013c19a85091685213656181ff14cd1e1653a81ff15b5142e4b98a5c809f0cd4284804e897f105c848404f87660854a6a8a77066a14fc4709089097e013c6148a8a8a1343f401443b383b607cc0fb81f907661424580850b115600845f14509876607e428488ab15aa14240ed81230eff17144b186548a131dfc1d9c2150765129e12784a6876707e40fb81db0a121e1428588ab109a2cac01085b9076521363c28509109a42b42f288ab03b6142c0fc8ad515a62a4c2eb88e12112265c3b385b92436082a426c1f915b51e16284877f83b62d0a284c1f703b60cd43bf88ab0f0a0b64a558a4914ae105c37a85c513d61954385880d0a121574072854a901b00844d947858efe048c0ed83350f0a05ec3eec9630b7e19523c2c0190eff07cc19a8683097e013a0ecc1c10ade076238ec29700791b960918423037a0ca422286e509cd1c5e1e5874d0ef2203438e87170432254c94c87a28ec30d84018875c850f1574143475d8652228c33b81188e0b01d493a4677838619da23bd24d266e531c95b817486b71d7423b435186b60d42284c6210e0a0b12270c5090fba138443444778ec211dc10c80d08e973d0c2d090448dcb496c11444778ec21d743c584768a9f08946e944938aae295223bc21918fd0de620d941485b305ec196802905b20bd445585b914ad0b6669a896d03ee0bd483f874a851719b4334878883b31ea431f854e82f7082c0ec832d005205ec14581f3086e13f4010805306120b645c88123249a02b402984fd0a5a00842e38a9f153212bc479888912c611da16cca6106f229d2145c0530612155ca6a8a77143a2a2a0bdc1d9065a05ec16c81f306120a2c99b81f300a61a0a145ca6d09260a2c2e346838dca29d216cc17b03b20cb40148053004219140fb81870d0629220bdc1d9065a00a43bf8a8306120b6408ec91300a605ec3ba80d30e1629dca6a811d15151dfe0ec832d005200843228053030e1d2e53b8683a1e602b42e3c285062222a429f43b392da2cb21cbc3b326bd0766105832d0052171c28581f9168600841e583130c8a47440918053064219ac1cb81d90fb2246a1cbc66b0c8a159449c94b31fb63b8c7e186f30afa2dea0ecc77908461d343bf8d030bca17d41cb81d919ee50422e3c0290b8e00840298b4315262b4c29683210ea219ac8e8924d0246155c7728ad5015a15f4398467f8dbe1e8a2e3c0290a1734d499b8b4287871bd420b87da865b2a84027c04f00520cb40f48b91155626d419681e90246142c53c9337042a2ac48568607151a14b467b841713d60db63858f70865b29e40fc8aa485e3034c4ab42c3824626ea156d0ad0bd2048c0de83c3083610f419480b505724c720f4ca7903e6298a03bd2cb01461a0a027c8db005301dc0278029154221345524077809e2a840f4804f055a) (q (ReplayFast.packedGroup 6 0x515410585b90b7e295c2db8a52824f007c52485c7015a43cca4b880d024d17ee3e984431306007c17a459b8bf6045c418859b003622ea2fdc38b03020fc421281d110b641f22cdc6410242045c418809d06ed07961e981d5024a0794a2383e7036641ec91587c70ac9164e31286271679163e0df861d09f21d6c2b58907049611ea2b2c593288d157607d855903e62bfa0f1c1e326e5156607d8029161114868468811083216940e586ef015a0dba28bc9a516c9124e21086ce8923019c14f84910e2a1e6c2cb4467920a2ea42188bd4886f008c1e3811911910fd6379839d27c90fb61d8875c870b182c23342e58c1a4ffa13ec3bd04f90b6620386a08573124c1b442b7883e0ada0bec031057101ae336806a823b18dc4c74115883e0fd207dc33505b1038e07d817c81c305dc4b640d18a4219e203fc03f01c1007e06880e3003e01fc5c891f081c704740f9801f00fe0f4407184430fa60e12071c07f003e2e4434388e121121bd40278a65081e181c1e88115023a1a0c53a8a6313d6265c385876707da033493382e501c6299c4c5820b0ad6252a1f6c7750416262c28b4115822a07cc08e411581a21954002801f00fe2e4432285590b7e082c184868314c60c7408a87770cd603342b2822f8bf6128208ec01f00fe03441e8811d06121f4c10585bf0caa41ec345858f0cc90476068853f11c24224a6a811d129e2a2a08ec01f07a20c7408a8437022a007c87083ef07da0c7403f8b9101a2191432a86490b7e082c08e84a10eee19ac06685fa823b0b8c2b24115803e01fc1e880d1009e2c4c08a81291d1a08bca4986df0cc61bd432286550c9216fc105856b29f2159482f84cd2045045658981b32632165a03fc07f153201fc08a811d003e23042ae8a9f0c522fe4470908918520064546455d809e2a3a08ec11500fe04720f1c3eb060d04760f98a60822b034453b807f81a201fc00f8115150a181c4608af307860064555411580fe034454281f314dd01fe2cd811d03c615745fc88e12112205c20b801f11820f442dc820b10f2025c00c896303621ef4090813f022a01fca11835d0e16034c27d941080ff06e4558807f159d157600f88c10c06013c56083c30ab9171605685c714f1166e08e859b01a2007c46094d515162fe447090891852006453c455d80320cb208ec01f023a0c244d9411d809e034408e81d9081e180c0f98bf90dea29d447089eb102e422438589970ece26cc2d98539827e25f44b045178a72299a08ec01f01a2013c3018a5f14f6105c3ab88150a7e06dc0878a8311ce23ac2dc88490fe2082c0e583091516047453c843f21c20fa40808a7d086a0c949e882330695078e06885c483b329ec0f98a6480ff10cc4b8401f80fe2a4c0ec860500fe21dc2eb86f911d2222c0f1801f15aa049460681d51ec211fc1f780ad1222145a00fc0d110ee007c03f81d90df2175c0f1855d11c2105c02786450cd629fc0dc8ab50eae0e045618433064a2164142877f0cca2a941fd94450fb241da2aec6550a9223420f1c0d100fe21dc10589b315aa04943ee41d980fe007c569407f80fe03440ec407f83f201fc0f1859b10ee0344a5a88ed0fe615741e981ad0362049404b89128b8b171432a455d82be157453e459b81a2013c53d455d88520e742e74549824a15ac2c98f608a1f176c28741e3803e03440fc8a8280ff07e42ae887700fe04940688f61015a078c28a8a7883c721dc03f81251ec2152400f80d1298e4adc2cd8b7f0ef61e4c32e407f83f2192402780d1003e1acc2a4807f11da1fcc47487ef01a22d740278b6d08120c5439c86a10e16078c5b946b38a921574204801f01a2013c32485b916d60c5403f90ed11da1c2c3f986a103c62dc2350c42929b9157600f80d115051526105855d10ee049400f80d103f22a2c0ea8f61150652d41f483e7015a238428a908914f2262c2a48a7d0ece0efc62d455d84160344279c1f90a8501fe2eb86b300fe2da221bc6e119950d261ea85b684fb11343bd8c5a803f034400f8a9303b307e453b401f90ee013c00f84f303722ad420786070a7e23840ec8aa5086e0a141e185c710b22b6c0568323064a511c5618ad5077630844d941d9803e13cc29f88e121121bd4303804f156a103c43b94630c4206f4068855d06921a8456a81d505c60f9c1f5820b04fa076498a8adb13162b0a13ec27d07a91a862e286550eea26ca2aec70b0e4227ac56d44f3803e034453f4349a8c6188494f81d724ce045c1f383eb005a09f60a58cc6803f21dc068804f03f2102453d8315003e0c8453c842b050a181c29f86f50b8e23a49f280ad107e0abca2392c91aba0d0ca288d66803f03440fc8315009e29ec43b853f0dea007c5428125288e02b405d82b307360e7453e86a10365007e279853f0dea0c54068804f03f229ec204887728c618843ab85c50caa1574a48801f015a0acc1cd839d14fa025c370827c803f239c42494630c424a7c0eb926701fe045c1f4801f069200b41cd88a314f90cbe0a8832e90ef03445a1483d8b46082a3afc15d29a5078e224877b24f107063bd80e2827b04ec0e091fa81c70efca4c8445067200b2068c0d121fa0afc09e40d183c603443af8939027a430407180dd00ce258a3b8c7b11f71014602885970f320a7a3afc0d1027a078c87e83210ea219ac3228955089e) (ReplayFast.packedGroup 6 0x2abc07dc0db004203ec883845306421d4409291890b3a14ac0ec4127824a049c8c441d9866a19ac29694c719ee4adc75e81dd1e3e05d41df81b3008a1dc2093c3bf024d03ee00f83130372441ca238a9d015a12ac37a835881b7036c07d8aab02b7197c2dd8aa681f7036c07d862d0826056c295805282b7197c3e240db803e03ec3168af1155e036c57c40fb803e00841ef8af1155e15a43168313003e0f7c3ab81d915d618fc21681b928f21cfc56684490ef61d5438584ab0e862a7407d842502b650220ecc01f085a06e483f8a9d062612ac5c94127865e14dc0d640e18c1a1d5c281850501c103ee306875701f6178442f889111c2160c283876881f718343ab850109fe03862888768810b2f942dd865f17bd0086042802114fe29e45c8874701832a140608a8a81b721846144021810a0084552841f17221d1c5558ab117f21f5c47083b721120af2010c62d010a4ebc010405395e64bec5734021810a104c01092fb00a62b4a060d18517f1021600f841315b22abc5448b910c5a23045788af90eae016e306938f1851014e295804f803e2b62014c01f07c900861ef8ada803f007c070820103f2114ca248a470052082c01094550c7a21a45278a4d073a013c525808501b621f4060929f00c203fc1728a56809f0384100801f08a600a41058869149a07e45239455149e0e74029816b1492013c52e87e309921a44432402981c2007c10081f9148e43f4070801f0402013c52e81f90ab2292c203802914921a4c52785b914ae038410081f9003e291c2238a4b08a6512432090952166146406e806100b602b4060851514a900a60708453003e5124212820103f215640278a5d148e16e452b89b92382147c11c864f149d007e07081d9003e114ca6f401f81f600a4070801f00a6082c0ff8453024e076453183130b7e1cb4a4f8a6702ae0efc38041d98b8e03ea093c0fb003e03840ff804f0b3629d207dc0e1003e014c10581f908a619144ec91070a85038609380e1038a0bd487e80e1038a049c17a841903fa06dc07d855d14960764105802100a651545248a4f050a4f044708bf90b1e295a0ecc0e1024e07f40e285b914ae292c07d804f0a16189c20c8609057212bc2df88f303b2294a093c12721fa049c00f84b901c2007c029820b0b72189420c8609038a013c3c28aa515aa12bc97d85bf11e62b4ca4f81d9a11a0a1a093c01f01c2071432289d9024e01740f4412781c2013c0f98a8b003e014c1058625083212bc97d88f3150616fc32a80e1038a19144ec83d1211a20dc3a781f3003e014c10586090b722a1462b831f01fe1482070c1d901c2049c87e82f4824f2914531804f0d06014c2e040e181c2006407090fd0559038617081d901c20d6c070825701c20adc10580290826110420f85b9024e07dc1ff8b1a83ef0adc10586250882107c1ff81f685730cb452a41f7a5f62cda093c04f07fe2cea070c12701c207dc83f90f30b8a29da093c0fb009e292c093805320fe164c45082b9065b4bec2098a4c85c32a9419684390c4e0ab401484130c0e013c32287d905c241fc3a883211ae22a4c61486f5050a0cdc479432d809e2b6a170c62703b2038459492fb162d0ab669a81d9874a0ab41a4801f00ba07a40278a7503b229b400f8053041618943038c2911e642342dc85bf14de29ac246887f14ca104c14341d9803e1074029820b009e29d4170932114ce262c2dc88f314de423400f841d07a211941f8936f09260762170c43900a6082c312830d0e190ab62e383a5071a0ab400f907f220e014c105855705c10ab600f907f220e014c10582ad05c316e457342ad803e441c1d280530416189402783ed065a11d45798a8515761bcc97d870f08720ab49d883d715920cec170941688eb26d400f43ed803e014c1058625009e104c2dc8af325f62aaa1d2ca69003e441c02988810415036e06d929a871b017400f42b794320ada1adc25701c10d2625c801e857303840278a5c811b0d6c67f404f811a0ae402784210b6e191402989d90bf6082c279864513b2013c029820b084217ec44042b9857202360468508857302342db8ab503f229ea115c9a5158d064e21083b10cee0fb4194931d114608aa046c1930b6e512404685b7057233cc0c981ff14ce0e7421486070826537c531831328f24f9453786f3034629b2046c5b705721ffc10581930b722b54914814f0c86113c85990c1030203742df949f011a1242104c2090e250ae60c985b71685064e0c983a50c86113c2e38201245242cc303860314ae0e342128a49133214fc47687f305b2293c696847502c2082c38585bf097e294c1a482b88c072fe447687f30b72082c029945513320b6452743a5874a007c2db8d34874b0e942db84250bf7075469a43a58b6e0e94029801f1a690e9610584f3032716dc1d2863b00a6008400f86211a6a113c91490c12166064c0b183d5253e17ec2b588728bf7007c19a91310a82454a1d2c5b7041618fc2fd844f0b8e430485980dd0c06018430280c1074918160708a508c0716dc10585fb0b8e2f8a2fdc5b71a6a007c88388808b8f166c00f43bb862a2a620adc3bb067222ec0ad93ea80430084029801e8b6f502c2db83090b8116de2cc85fb068e007c52585fb0052007c02789151492171c49685c7015a14fc4708285148a29540db93c1149e))))) (q (q (q (ReplayFast.packedGroup 6 0x17d4a37855081b7008410588e501b617dc265890f02be204c83f807881b70084105838b0522079a060c01f157e2b341728af0810718e48bf814a80f3007c55f8aaf03d22b6203bc01f03ee2afa029cab515aa0b9456140218042014c03b842321c101de01090fd003e01dc02980210dca50e454e8acd00f22be441d933715d501e60298021076601de00f80530246329c01086e528722b645758acd081a184403b8af90586030203bc01f00a650e401085ef15122b6421686e5159a051c3168123194e2bac18b81df01a60f2c11681bd089a020c88440538042014ca1780530a5601e406d812702e601e4093805f00a60f7c30d802115822ae4547842f0c220c544d2883b27ca23a4559839b0fde197c8a88077156e154c0568731099a1cf2093c05300f2204c056910715722aec4d286f311d2222c32f8111156d036e55a807980a60084a1780530a560f4c02980db0042167403c812721fa07cc0f2815b03a603fc0fe41d383a646220fec1fd073a1cb417283ba83fb2b242dd8ac482b7056c470908913162f342dd8bd083e70494a2381d3a56e074a0f2c05300f2036c1ef81c115b5074e8c481ad298e05d20e6c637114d07065678af3153e0e742148757172501e6029806d011601e2042c757018101e6029806d036201e403a813f220e049c30d8813015a008414780db07be0c641808705084e1c2c0428835038218ac3e088f311ea4234427888d045507062038ae515da1a04579408580a6441c1ef80850c561f04479908d02b74dbc3f541278cbe014a042d1070109039618c933481b70efc010844500a64e9430d80e50c56036c0928127220e0754a2381ad03660a541f4813f2456197c2b285671902454411e87c90e16154c1c8830d0ece1eec47a88f70fda1fbc2d3865509821cea08bc61115cd036e029865f000a036a072c053077e00841ef861b0cbe18cc8a8852b000a154c03b80db024a441c0ea856503660a5420285f5245615443e4870b061a43b457640db8042014c1df80770a56186c8a886330b3a036c335829701c901de8c48e2f24ce048408b807681cb014c30d8021052a0efc222859d037a531c07281b30242073428e87fb0a890396022851d00d6196a06dc633088a186c0de8425051e01b43fd8403003a092407285750e9212ca03bc02d07d2228a029c01f157e00844938077009e007c5668429073a0c94209802101b62bac25886211512014c0a38af9089a41fc54e83150dea2e4c2e7873f07c61d3c4328af10506205c4258125162a0df42cb859501a608c424a856d04320c2a06dc01f0852008430886f3134a4f94470830d062a205c844884b153a262c14785ef15f22a242268147162a4cac1be4077809e01dc00f83bf0042074c544862d20fe2a7406d874f0eae2bc40928c570b2e4aa457184950bda15b439487d904321d5206dc01f0dea074c544916f11c2422498a946301b62be4a1193f70e161d9c0a582f281b7518c31081c104fa4a6c050946480ef013c00f802103a62bac54489a50c5a10b44708817211201dc57c942327ee1c2c3b382f3288225e203bcc770041014e00f8a890f9e2b32010c053287200845508053275e01dc31580532872008455a840d0a56270203bc05307be50e40108ac080a7007c0298aae80b742b42f483cb0246108c0de8329263a0ed435c8363094d014e00f802100a6016c5c888c100ee0f6c5da8bc91796166c306898b171223cc20b86f51a2501de4608453038a05dc0289337003e2a245668af915d618b497d83d7040651c440f885680b7016c03b9337249a09c405ac0ad016903067f287b2816b007c56c8aeb0a2a2a7203bc02100a1016e00f802100a601442ce8a8915b22b340a3805b153a0c3c00f8a9d06421bd499b84770cd63c7a02dc01f15b2048c211907f15d607549268af1015a007c4d286f311d2222c088896315c5014e01083bf00a6107c9cf843d016a01440918329263a0d8c12793c280a7462c0108051130e108c09184e70e9e014c00f8a8915b22be4578862d081a016a029c42302460efc194931d037a4c24926933700ed014600f8abe804300840608389115e186c3a8854d07be036c02993a51066056c0f281d5024a511c1f381eb256e02849158051030107965d7872d173d056e0ad8843174d056e5ce898b1751036e060815b00a7030401083df01b607cc41981e508262bcc315805283f31bd43798b9883e707cc06d802101820f7c1c493a50cbe1d445fc947911c216ec8448db317b107ce06d8021018207cc1c481e515a907ce060802117f2239c44888e1211218343ab85690aee0f7c1c493a51066197c0f980ff0b0616ec491898b17bd07ce30d865f1066462483e81eb043a43aa0ecc3e7192d030600f8aaf003e00840ec81f301822be20fbcbf915e107ce4198cf303d3007c215841315d62b34189861107e907660ec801f15b22be46d98b9111e6174c57841d9803e230456c40db8b360082060c01f06261cb48c58acc8043036c0108453066a030409280fb07be462488380ad21f20c840ec8b6716b21cb437a8b61077e049c0d985170cd601143d882b283b304948c480ad07be441c2098a8b14ee18ac42840c181b629e406d80fb07be030207dc01f1511036e010845301b607a488383210ea204948c483df01f61674558872d1546049c0ec41e9803e) (ReplayFast.packedGroup 6 0x1a4900863d016a24d44d190b328aa0cac254801f03d20bdc2d689a708e652cc01a821311a619f2000c6c30001084e346854f0f2e07420f4c1bf00d218f428c92010a7a02d449a89a32166100c19584a901ee16a42ff86170c9a089401a94b3003e07a4469823683d30d943c681d18322067477384c11dd102d60df80b50805041e03485fd221a097c12e82f70cd2126c27040b58c7a1464a1283c902d22492034c0b5009e0cac115806900a206fc87e945504fa0a0c0f482e311e2093a05ac00b045a1854195822b00d2014408381b70882104c31e81bf28aa0a0c192839f27a203043a7856b0b1e0c241388223086a43f428c827d02c611ec2f487450466107463180b519b6238205ad425066501a603483090169073e87e827c816b073c0348213065606fc027944504560a0c119827d07420ab442e860d016a09c20e7c8ef00d20cac184808680d301a487e945504fa0a0c005822d0446110420c8615210a0c3418f8233025b1bd445887b4816b0b8c1274069a1fa0cac043806904fa108c62788ef03a2188405a4069865608ac3fc8283009e0e84111827d009e0cac31e81bf010e5154417812d11de0a0c11c809d00d2049c119909509f60ddc204828509920fdc0e788650bfe22f43f441af809606ba195c3d302b305649d681b1035a03740238245062f15cca69430f88560a144d784c88617108416a836705a10c061d787e683ff38f43a780ff06ca38cc2bf81fe85eb0bd426a84d3097639a217ac9a909b2130c81e42f38bca2de2172c7410ccd0b8627a8ffe8597167c2d08f44858f0f9c6a842c3858e242a15ec5e725290ae687e8750856f107c3fb42b38ad615cc09c42ad8dea105c214831507424f92153d43907b90a5e3eb86ac84af0ca43b093e081c7038c2ff420f817203cc24341d5863a09f40adc31d063e2a343eb86f5063e0c740ad800b100e07520adc6850fae1bd418f831d041e3c5c30d90fb100e15840ad866b206a195455584811551083e3eb831f063a201c37a81d58cd60334759896b155104163348104833f07540cf81971c39075671681951d9d063637986f516b5045600580fb050610cc0dc8051083e104c08a822b00ba0754119824f031a1bd43b4418d864a238442c828521c209f208ac00b01f60a0c02888f1049e00a411186cb0e221d9c358820a80531f4c0144019873e0c949c9400b92060e24119800b022a09c41aa80d3068e0064111827d041e238c2eb41619dca0634725400b841600840b0946b16be240c14b841f04ae1904381800b03a10a5e0b0820b0042110420f8171114a4b04416851882cb08ac14180510e22088a0b0c4412662082c010816102ca42dc337829685471bcc13842978712082c0b08165111e0d1c111823304e218ac20b92fb01ce09f2005c4412322002c28c42958c561432149d07f030d0a461f48e38850f10349f24263a22e098a000c3730e820e4c3b7800111a9007e00f83688507007c566427d803e2aba138c01f15d5098e00f85cc849f007c5784249803e2fa2119c01f153908b600f8a728457007c52d4223803e2be210dc01f17d5086600f8ae28407007c5d54201803e2e520d5c1ab212507fe1a28197164507f620c841314c90326064938b063207f43638945262e07fa0fec0c927160c6405781fd059a088c1f4823d04020ef413f4201847a111413483910d9a07fe14b899c83fb0c6443d40c9819207de2228425051e06f43fd8319271608f41de89170435032611e80c905960c642f881f3077a09da0f9c0a126b5032618c938b0be208f414780a101924e048d8935b04c6088495a869b04f502be1478969218d006e00d84fb015d02a631b920101520e620f2c7ab0f5a00f20efc62f1135076600f8ad9159a0e7455f41c187ce0a9a0d4c05d00420f1c45f812304160cac926838b017222ec079808b035105ce02e88bf0656221a090c615036e04820b5c8eb0fe223a441f8315081202cc2c081cb06820aca090c10f0ad22fe447088eb10be1fc40709096822f008410581250c3645442a983df00ba05ac295865f0546152431181c1022e2ae455d8ac114f62adc3088c63090218bc1e188e10ffa2a8484480ad27ee462493387670242079a08bc66b0dea154c0b58173085e0c5408b839d14fa06e40ec41178e7e045c9f241d9862a2b1c5648ac50c221d5c240873f211e1ff47e384d9046639741328f6c838300841c0820a82e70e040e04125803e01740b5802104162afc54e82a3151206e4216801f0042082c18a81250e7e2e4c6908af0824b007c18a839d055e2b344668aae8177049468b9289017605cc0d2878f0b65074e010820b275a07641ec41ab89f2259205dd46303564a7c05d80f282e7187c092856b288e24fc37e8879035a05741ea415b8a4a4dfa093c01f15b22a741878aae80bb0084105806d07a221e402e830914324ed418f86bf0fae22ec878836f0c021bbc00f8abf155e2be454484130fb501e6212805911760b42036c02104160e2c03c81270c62186c036865302ba12243c993c4824f01e4010820b024e1de421281d50bde1d9c00f8abf15f22a245788861132d049e010820b00f20e2c24440db8716109483e81d111f6243a03cc59b0042082c06d87810ef21144010820b01b61e043bc907f084a06f403c861b00da007414991ed02ba18e432994d30f26)) (q (ReplayFast.packedGroup 6 0x1d3c37786ab180a03fc9ca834c810f0a0c027842908164304043827d05d218540a68149073602340ec414d861a0f4c9b6852f264e26520a4c28f27ca116437782a310ce24741048148810f013c1418087046a0762043c3130852102c30a93e508b20a8c433908d034608d403b4029810e039c0408441005237940284029866a00a4040812d050608ac1118711016904b6040918b025905268468076825b021c0a680e7825a08cc040822d01ce09f40a491af0446057c9048c2882930c4414286f5045a18542238415036e013c0a494570856034c47093e510b22104043839b02ae0bb20a4d453010d039e16e812d0102039c0a4870b02c207540f14161845a013c0fd8ce5045505260408233025a039c37a822d0c2a052402790c128ae088c470815f1425052616e91af03aa088c0af90b511c242243dd8767292904b61168233010206dc096816102910606142831126b90586028828300d200a410582230e0e073a0a4c12d050608cc116804f03b210a444c412d850608cc040822d025a013c04381490446113c87e81810642237ca44414982c210540db815f039e0c54142870f0d2230a444a886511ee05248b8412d882a110410a9085025a088a0b0c427085210c421a804f03aa088c3e98660825b1854186812d03a902f64c58160810308b40c38081017a27640ef80cd04e2077c11982230c2603ec0f081e903a209f20f4c2710c2608cc05986f703c2014420a83d1087606dc16e843f03aa119433583eb056a3a5c4f5829d0e161cac747830304aa3aba0f0c3d1078606420efc3d1044609c407d88c303be09f20e8c0510822266a040c081017b02f410a89d8817b00a44ec408181f6088c317843b030e08b44ec83d10c2a106404082dd087e230c0ea8233234a119402883e907d60fbc85a86f511c227ac40b90890e161efc18380d306ba402c141832513160dd410592e70eee093a040c22d01f6061c4ec84190c2a0f44111862f087606dc13e81d1284e1c3c4f588f311ea23dc377908d109e211441b874f01020a2405e828303c2014418f852101fe04340d6813f040d078618f86bc817b08b407d818704462764a7281d08103423441b874f0e1e106430a83d1036e1f941918c0500a201dc192833f092e0a0c290843d065e0c3404082ef01a608c49cd80bc83a309f430a83c30465064613e81d5234905a630d918920fa381403781ea82c30cac105415f8c5602d6034820a80bf048c0af848680a7420c09b4039826e1a32009c0b5108d004603480390a9615847b8863d0aa2017c008801300a6110422583e707e20cac254801f24e605848c0895b252e1e2c05a92b9006a04dc3468e0505c5059e55281fb14c5058671786dd1935041e0bc8eec807300e403480531346078402f844108960f9c19584a90c7a4ef4a6985e520fa00d483e93ab003e06140088e0512ba0b8a01cc06900a6268c0f0805f08820f9c0238055009a38bc2d981d10072138202fc05f00d218f42a884fb10a9017e02981e1062e0272029c053126a014c31e81ed0aa1014e034894928aa004487e8107221a01a4029863d0a3248044d18169065612a400f8167032207a4211882311ae1d44190866b00be05843cb879911a64cfa0f4c0691346074619580348323002c20d841d026e117433580cd0a5a2d2c7444167a8aa004487e8107221a01a4029863d134605a41f5832b0952007c0b3800b0836107409b866b196606442c2887100961a3422f827a832319ac09b801f0322509401e86df0d5e13820c8d4250fae13744d3869d0f1e07420b3c63d0a3205a40c8832b00d212a44d18531002238148c48166832301a44d18169065612a400f819100d20cac254801f03d21e643cb868d00aa13820c8c23710e20154199819083d3515400890fd020e44340df806900a60fbc31e8519240214f44d1816907d60fa4254832b0c9a17fca1285a903d200f424d86ed09c219ac16182cd0f3a09da0f4c01f0cfe1e7427080550675041e0df806900a60fbc31e8519240214f44d1945521fa05a4008832b095207a441585ff044a16a43eb85f900be01a425486db0efa041c3d1405f803e00d421188230ea20c840b088d300be066c725405f80be07e43ab819b1c9905868c4821d02c2017c109810b03f1084e0cd8e1e83d320ac0b48069134612a433481bf00a60fbc31e92010a7a004400983eb0656007c11293e7058a0a5c1a88353042600d20b4c05307de01a40df832d240214f490c40b585760154a75405380d2480403482f70ac24e0c05a840109520cac0df80dd0a7a07a4196805302d106460c883371c4505a69f1803502cf007c2e4816395aa07ec5374053837e01a4200853d065a12a406e81e902c60274073816702d20cac3eb856109520d143eb85610952007c2988e05006a0b8c1cd83c9016e014c0fd8a6514de1adc53342e38092007c10981d104e6220c335875105c50d161fc8035003e0d1419dc19b06760644711434580aa04dc27087970f3a4ae219dc68d0f3a0cde0c884c11c490cce26184d920990cb630b911c85ef252403442e38a5a02dc77240b5816a151c03480f78ac2001205ac0690952480431e851901ba07a405a81bf08060b8c8e6864d08d2269c1e080f685c701a425492010c7a146406e81e9016a1f5c112c0690c7a194a0f4c61b1046326a05ac0691292) (q (ReplayFast.packedGroup 6 0xd2115c4cf0069089626680348447120c01a421b89aa00d210cc5c30069084e2dd8034841f130c01a420d898200d2104c4bd0069081e25d8034840712dc01a4201896a00d20fcc4a5006907b626c8034825f134c01a412b859604aa054c12f015102ee05d854883d70ec412b41e9803a10da0f3cba308cd01ae33d806a83c7105c15741e1866a1dc20efc1e5058107660f2838683a31a7c4cf41cf804e483a0d5c4c70069068e2688028833f165c5a481b2832741fc00f419183ea007a0bec21f0cd505ce2e4803482cb36341af931d299605d20b0ca6f03e22b52093cac303e2299a088ca7503e22b6a070c161006a29fc5458a5f0c2a039c52389d90a560be44d286f311c24224070820b1b66262c53c8a7d0b762a142748a7b02d6032453b40e1934a23b43f988e911161bcc0738a470a5600d452f840b02222a141c280e10bb64bec53c4111800a185c27487230ad629ec53e875f05b20c34003911d035613ec03340e1934a23a444588e121121bcc0738a470a56297c2bb8111070a120405681c7025a176c2ef9267024e03849fb874f14f61d9c1e58cff03cd058653f8a8b085e276431980e7148e297c2b194e70ac20be42f285e7134a238484481610416486c6e18e8082c32694470908929ce185c5428561085e18ac6d9898b02424fdc3e08a7914fa29ec3b3870b088a0efc04983390296443a02dd1eb00b5057e344942282b716842cf8f20829b416479e85b31079050678e85a31fad04ae79d85a32095049e542860d1f12160a092c00b13420adc0b741238c62269a082cf17015a4d9c1058105024604c49d3830d0e1e505c92f85bd075223cc17390f511ba0c7c54c41238246082c3eb85bd0be62aea091c10504160c941cf870f23890416105876d0fae002c0bb836b02de05043a38123024a4ddc3888a8f0dea3d3c0828f4a824b082c3eb85bd0be62aaa091c1d5274d042e44b801e81f7037411d40db81ce29fc0f78a68818306cc346801e805700ac0c5819e816b24a42778034812b155401a40878062161496c851b053101de0b8916280d313b417a803480bf1d0403f405189c200d2027c481006900a60288029009e261c127805f0456016c04a80690b7a082a02fc04f00a200a402f814c80b7014402783290052108c0de800b087a0eb407d88ab206611a4043824f016a088c02d860d02be0f0c4798233211a0a4c0be82a329760d82027c04f0182082a027c05100ee00a41848779009e042c11581230e2e09f4092827105462694474883f01b649346708232824b0144085822b266e00a2085c06900ee0c240bb8094818300a4010822b018216f412740c1805222ac02840b5842a014203bc22300a200a403b800b01f60f14455824f0c1a021c1e1815f046623cc83f908d05461ebc3a7821f29923792043c19100a101de111804f0506021c03b822b03ea03ec06088652112262c05a40c1809e1034141808700ee08ac0fa80fb074210d4095845880ef103403b80510052048c653827125f605cc13e4087809e0a0c1198087045600a40288123029a08cc37a840d079621b48e880fb049e18344f5870b266e493485681b30bce48aca084087809e0e84204831503ea21ac05a80fa80ef18bc0ad4051824e014403b8029009e04941158087049e042c1d180c10b7a22d2093c0770052013c0928094810f01dc0278029024a0254093808700ee013c014812502c2059447e820a82c3021c28f8028824f00a44bf808780ee013c0148125012a43f41198077024e01dc02780510052049411583a3010e09f20afcc29284e056e0af80fa810f1bd418740778052002c07d8087083e01449b9939f03aa1f4c111841300ee509c4cd949711e609c405690f520fe08cc37a940480ef00a400580fb010e107c9b981d500ee0834470414d805202f6010820a8103342c0c94035806a2b4410c80810fae061c32a8331017a082c2de8ade817b195404080bd14d65154562815b0fae0a5c1989181029a180430c801f15ba2b7c55b84190de600620adc0690ca9020632a8a19043202049dd820b017a0f44a7d841d0a5218645a593a5158a18042028a6b21fa0afc4128ae50122056c21c876d0c5606cc07f81cb101e422438787c2810319543eb80bd14d628640b08ac50102092485a88e12112262c3e9821a81030204100416182c2515432a41618fae020410080bd14d609243e9821b216a23848448db30406075499083e927ae1952082c105116e1e220abc56b257502f605e800b0ca902f656880358caa055c195821902ae195422980351ea216bc0b09455017a2b140d183a1081a1164433908d134a4eda0d1c2190caa0bfc00f4157839e058422980350432055c572820b0caa294c2068951158a091c2ec8425156e2a541d186f5061e068a0e7c2190416055c5728655274a2b144c588f3211a26942958adc834712b45534187900e007a0b0c453006a195410c90e50fea42c20abc21906f619520a6c0ff26ce11720a4c5e529f904b62e58a82822b3ca43998f2680db50e403640e783ea07ec52f40bd885210bc5ec4087822a00a2040c029103a01740108123249a083c10540298102039c01484b9005204b414180e7010208b40278087044602f4028806904161cb4095c313039d02f61e5804f044602f44798811211a087c095824f0c1e02362058d850b4a) (ReplayFast.packedGroup 6 0x1d5c208800b0e6e24aa046c1ef14f500960058215004a023404f8a7b102a166453b409f8a4e00a2046c025005202142938a84810b17440144025804a01060f7801e804b08540e281fd004a10cc22180290c6a06dc005921f285a47bc20e8abb153214b419280b311b20752012c1a3041600a43eb8024807700a4012c3fd0425002e0128ab900762b4c005821515d9002e0128ab900762b4c0828a6d0836002c54180290c5e0f143eb93a708d20c3421f91eb1552154c614870f11e6196484686d523cd00ee22980251572002c541802905f207d4a1c801e804b009400f803b15a6002c541802900822a5c08b81f114d90106005802900da0be201dc03b15da00a43eb93bb276a00a49e58a6d0c2a002c5418a970786075201dc41300162a0c0dc80290c6a0cf40d183df158e082c53683250866051c316861503e22b4c2218485285a47bc3b3841d15ce2a5c29687570ad2043c3db88e111ce23ac425889301de216442f88490fe20e0c2d3809f050a0d2c84b803b008100960058a830052009457681ef14da06443a38ad2804b002c541802503ea2b4a012c00b150600a4012820b134207bc536402580162a0c014871103de2b1c15b8a6c801700a431b802515a6002c00f8085158e515410591ef130902160428ab90016007c0128ad3005218dc8f788f115cd02160148025052e2b4a005c029004a2b4c00582971571002e01493a5158e0094569818115da2864105800b14da185420c863723de02145734025811a2ae41468aed0052009400f80a903f62b1c53687cb152e078c4264025851a2bb408e820b011a2ae421780290c6e4e940108ac714da0e74192876d1316162c39681b711e623d409f8025109e14641bf844b05be2aa208ec08d1572515456380a9054d0236014811d003e50e45368615051a2bb49d28ac707960ab4105898b11e6204484685a5011a14b2156c11d054f0cac00f411d805207ec53685d911562b1c573860d0b7a082c15688ef152d02a61468aed005207ec4788a6d0e222b9c30d820b0ad602a41f384711c5d02a630d811d240202a496f9188851b0dec0144191805229b40c88a8324520a9c860882315720d1c54b419194da068c05e8190830306041468a96830300a422783d9017a29b40db8419274a2b1c90080d305fa2b4c237940f0e162ae4192847903022aa217ec29b0052113c1ec80bd14da4e94563920108a610a437a866b11320e6c36987d105fa1d4a1a3c34900520d1c53681fb1132007c1ce93a5158d0d260148429067a2b1a1a3c3df0051045ea1c8116867f3cfc2d1905c861f0a74438830685ef40247fb82032001065e30d94e703170cfc5a4830f003e09d417b819703160d142988f1b04023c721a2cee104023b7a187c05d0cd60cfc5a4852d061d0cfe19f80bd068a00cc02586fc868b0cfc02e861b0c66194c33580bd287230341a381170a5a2a5c1a28a98868f02f4606805d0cd61f5c2968ad315aa0d160278fc6867f186c319801f0432082c49e803304590176a1c805c86731f546f642c5858a00a419c833f06ca24bc0604339858a00a419c833f87f61f5ca7843399ada0b162c280290e361baa098c2c500510496335852d0585041619c80292872007c9b381310016106c09289a10fae4e7c56481051509049620d80292872007c19c833f0676049219fc02900162a0c4d087d7273e0414563433b8cbe00a2092c0292872007c368804f0fae0f140928f3703063fda19cc0292872007c9b381311e2e1d1c005861b15162bb457989a1274e0494a73820b0da2013c0a186f325fe3cca0adc15b0f2605020adcfb70b423c620a0c15b02810cde28d80550b1a52ba0e6c09103990b2e745818b1d350b0e16182cb041a405a19ac45714fd0cce115820f1fe10cbe37982f8860709cc13083eb07ce0c0c2a082b4865b1c9c82b820120710c8e7e682011fb10c461f39396861f3f1c1008fd286133f541008fc88087010c2454307860e083c115901e860f39cc1008e6485ff0bfc73082011cdd0bfe107822b20350bde7da82011f6d0bd617a8e59041e404a17ac22b0402399a177c64d10a50bb6100905485d31b0c35d86c11f490b9e80c820f1cbd0b8e171820d03da39aa171ce7b041e411a170c79d01690b361668e6b04023972166c22b041e405a165c2c32055039ea2a80e6858b1f5c4c040378f0200da161c2250402411a085c10b00510b0630c854c857f146c2c640c394ba00a43e88186802f0c6400b406b803e41fc0da4017877a17c4035823d002e030c3ac86db0df508c610782011c8d08b6118822504590ad61f39292856315bc2ca42af93322942151c7df0b46167c79c42a185423b041128ec6854308041068ec2853b39f41068e72809b013429591b085330a4c75382011d450a4e10682251d3d0a2675082251d550a0e1068201205d09f673882011cc509ee1e9801e8293195c0144089829202220e5c40f1d2e0ac475981cb08c60d0474d427788c2168417042338c62185c329856b29d61e2c2d6414d846605320f1c6f5062a10bc142830f0542078c47985dd185109c604a93f0810311140404257883a0eda127c80929cd0926a73856123a505860b08a84848f091c10382012049091e80d81ab208108de30b848e846b3dcc1008f6a846716842cf8f4c84633f141008fd0845b08347e0403589b6)))) (q (q (ReplayFast.packedGroup 6 0xb069828028857b0ff401442bb858200a20c3c18700510ade97880288247048c01442b3a39e00a2036c06d00510ac68e480288027004c014405380a600a20b4c16900510ab68cd802885570cc40144297852e00a2153c2f300510a8e15e8028851f1c240144285934600a2140c3e1005109fe311802884e3233c014426790c600a210ec21d0051097e411802884af19c40144253867a00a2128c2eb0051090626b8028847f235c0144231857600a2114c8070051089ea1c8028842b38bc0144205a30200a20fbd40d005107ae841802883c7500401441d9a75600a20ebd21f0051072e8c480288393486401441c5a2a200a20cbc6310051065631980288327185c014418b8c6e00a20c0c561005105fe2af802882df1f4401441458fae00a2098c6530051047e32880288203193401440f78c9600a2071c61b0051031630c8028817f14ac01440b98c1e264a03cc439086a2d8c0f58b6e80bb03dc01440318d361a8c3d1402b8052204c05f8241047a00c4015807901721e2433d828b084a031402e8253139902e601484250c3606f43d4863501c614ca02ec02900ba031400f823f11761fd411e816f084a186c098825104be1e3c3c991690316321408f82b080f300a43fa80bf047a0174018816f005610940c880c5003e01e48b4825104a604c203cc0290dce218c14586fe806300ac05f8241047e0c644808425051e1dcc03c80310172040486382d70df64b6a080c029120202fc11f802b00f200c405c823d00ba10943fa861b018a04048b48251255e00a402e80c5022b04c400f4101805217d4318861b037a1b9c95d879f190a1b7c028403184820c641558931044e00a401886310c36060414040b9805218c402e84250c3606f42ff84f7056622eca764079805218c411f831912020174212861b037a098412980990f0645a403c80c50ae64aec642806185f600a2015c02b032200a431880bf047e08f402e84250fea186c45d8573255e16c2015c02902021fd405f823d00ba05bc18c8425051e018483f801f0056045402886e10389018608080bf047e109413082530f461e0c8b486a30172031437f867b00c251f208ac94d07f6337a080c0bf047e109412e825104be1e0c8b48943190a0142072d3cd005102fe0808115015e04c401484250c36075c05f80e500ba18c432980af022a040434691df1a121e440e440e5a0fe00a402e820b022a02bc00f80e5043104e609c817f1c6104e60ca81891da90456014861b22a200a42b080af06321094147907f129a00a430d93ab0f3a0142080c02900ba064a057c02900ba10940de863302020e6c48083190676156c04c8305003a1c7c33880af022a06640e58145027248bc7c1856d0a760bba08ac26d262e45a2080c02903ee017421287f50c36240408a81971c0601c4078809929da329c2bc8561020216d464286eb22d1065e014811512020174a6982b30395051624c871c822b00a43fa81f700ba05bc105828f06320e3c48084250c36045413482750f0645a4062801f032e051495a828b0256075601481d50ac208620a2c029060a539c2ad41158052240402e81f70632045432f855a822b00a410587f500ba05bc13b8633084a186c0de847d060a19c414587190e3e007c0cb92b503b245a429d826d028a04520eac7330545072e01484252799072618c827e838b16cc0dcc219041506de04a800a80a313ac0284131833a04c20c8c8130051062e0288579005106063c98652828f539c01441318336543208ec07112b90426102869705ca4d5a065c0cb04623f02065c23104563922030c061008a250c06541018c3e251a077c6a509450206210808103d61eb411440e983ba0cd204fc06d0ea2062a046c21b040e06ac72b402580521a14012404187721f5c20d87630652200c3d3826706c1009600c802500822acc2088ac900521f5c005808d003e16f440a81ef04162a4453e81a3083a4ddc2208acf0cae2a8c2358553061a4fc2046c019004a01045598ac900521f5c005921f07a200a437988150ed22a44470841d0636422419c915515462b3ca138a7c8083009401487d70082027c12b94510a5a02340e280cd038e3aca046c041087a00a4a1683e90202082c3eb8257080a027c3a7921f067a002c074862b25f60752020c025038a04dc05b80290fae4e7c20e852d0cd63c1a012c13100520a5c00c87d7001629f420c80410052503ca148acf087e266c551401980521f5c2f98019004a2bcc0468a8500521f5c00580ef08360f14234843f0832266c55540ef80322aec208808d150a009457980290fae002c30981c513361bcc0f78aab18c6007c9bb88e911d6487c04f8a99019a514441f87f1061a02cc0e5408d8032009401487d7038a002c5df8331052e2bcc0fe8c6311c242244c58108803300a43eb801901de007a00cc029011a0a5c01287d7003104261058657015315040084019838a15dc0bb81370212002c30981fd0de600645608f070bf243f48fc8aa10e1e3c22046c08d078a0094014800b274e0b14186831f03aa14b4335868f009e02a2074c0e9153d04163478028811b023401487d701df0ff404f80290fae487c2bb80250016013c1d393b5061a14b433581d501530714066800b1d4a07241388966813f0f44014921f0fae1e9c13981b30d1e07449da852d0cd60b32046c01f011a) (q (ReplayFast.packedGroup 6 0x19e0a2866b035205bc08880130122082c0388531027e00bc07b86d920a217e4377815101920c0401691f9038613ec2a882df01a615d42cb874f00b203841ae8819211a455c5504059822236cc47c881b01c10126009802f020203dc0a2816f009214c41c081530db2016433581a91ae605dc03885f9000a024403e80310dfe116c10e814b221a019c139826500f602e2033c2330cd61bbc067944f0222058404a804d0e1e0c4c059404d94f2298c0f88aa48093004c298823300e217e4335814502de381404c8191009201340678067289e09843d191ff1bb243f406d4067802601c47028099009219ac0b781450bf206440268291002a25644418791262e0f9c00883911c05013618c91f90022036a017c0130db20722009c0b500260304832808c802703dc05a80c120ca06dc335814502de1bbc08a813f025208240d48111044e034c02886d50d361e443cb86ff0dc6004c186873d118a205c1ae80e08027040406080f100ea0bfc01794a1035201348a2853d0a82002c07b80050196430c09e8013041605d4315836b00ce0ccc22b8aa503fa4bea033c05100ce088c34a80df04aa09f410082e90e82049c721870f014d037e0ef827d1c6e394c3b5810880cf395c2cf8e62805f06a400580c101be0c640a582a500ce032c017822102c2013c11781df1cad08be19984570eae2ad2115c007063251a2113c0c120ca014422d8cbe841319ac06d825f08b61aa40284129816a03040b785f920a2419407b811501e206fc87e91f900a2004434d820b0dfe1b9c22d82df013a15d409481e58432007a08ac1b1022902d63ce80510f3a02d43cc85d50d4a004c105821904f502d605a81ab291d077e10782011cc638d472886c1021107260979317056506d60cb81931279023604682f48357064c0e240db81b606d209dc6f30015049e173822b1cd90496062849a82470bb481b4117832a07aa079c1310f3a0302074c31314f102e6137827300b7016c1008ff4816729fc05c8a68812b0c242bf834480f70a0c1068201046a3bcc7ce83411001016e10180b280b30cac05f8000807b06ac7fd4019844e06a454781171569000600c8001007a06a404b805b0052002c02c810102c2013c80f405b812e024411b4059801600040148097000a00f40d4805b012a087c048808b12ee00b40e1819709f617fc02c84210e9a000401483d3012e03cc168908104f202847e080e9034216a44b08d5f00f503a67f88f2f01d20a82079c091011625dc01681c300b206a4000802907a6068c1c0825904ca0c6422880f30f460d4480e8ff1202a3e647b38eef06e614d2079c00100520f4c1c0809100fa3fc47978f9906e2049c53e405b812e001401e81a907a6024402d87a300fa06b418b813a80fb065c07985a900c3070c16d405b8052025c01e81a9289e0cbc161403d812e049201ac3210ea208b2014c14503ae08140628097063e0492000c273012e075c0008035065602fc014800b009e05840fb8797046100d6000827303ae025c0cb81cd006a08c401e81610af615f41238efb018a06844848130807b098413a82730116024407182d710f21e4401685b30342072c83e80a10569000600080358f1a1e5c0914001a03608c4000901f0dbe1b6c0cb82730dde001c00c80970f224a5c16f8571007a1ba4048810103ca01f436a8553006a221444481d7065602fc33581a90016144c05690c3027a077c777400184c209d4136805b00023fc202dc27303ae0b5c10280c506560cbc80b40018b3a1e447b38f990002407200cc01900b6025c19582a300c20adc15881b7065e408a00cc0970546018415b81b70546018415b81c90032002a0efc57f02c106ae1128ff082fb05143d2412f835604bc0be41ab83be081c0d5901483bf077c81040d981b208041128ef681b33bcc1068eee816708347f84019812e13f401982b10b3a05dc027801904e6099425080b30536098c06c40b394de13f40668a9901660a2200cc2b1012e013c53784fd0066018400c80cd153208bc059826d0511006604b838115920ac4537806100320b54104935a803309a4136821f15760b3c1ce801915a90b3e11290028413028c158806106220b4c1ec841d02c1077e100903c82fb083411290128037006c03340ef832e03ba0abc56b058903be0c9815680c3071403081c905ca03bc05a81a102f904460888a8a82fb0a9ca6940ef82921e44153921a812b013c0b04061829205f43cb81df029207240be878b0d46082417083d3038a0314077805b0cd64ad415881c91ae605840e280c5001601842a58095009e07cc25090211fe63bc4813830b0a6a0dcc12c8f9a83bf05f4351820905c20f4c0d68d7309be071406285eb00920d3c079805b055a1d3433585f903be0b3c933845082fb08241e981c5018a05f41b24209832e052415382090f2216b2123c161009e0be2104c1c9038a0314a27805b05c20f4c6b980ef05620bac0b082470afe15ec7778ef104123bca175c2e1038a03140e480ef09c90b860e280c503920b84a4784ed03661e740a442e183660b840a442e580aa227a11bc6c50ad6068411b409f844a4062014c09f005101060208028822f045c01442df85de00a20e6c1cd005108ce119802885af4f2c0144249849200a2127c24f005102260448028809b01340144237846e00a2162d2fd0051) (ReplayFast.packedGroup 6 0x90c410882710522014405912710ea4a8c00180430012003427e818f0532087415083ab03e2035a06ec26500a102a60628051045a0364112820d015209947b340a9841a082c1098051229e0d0401f85351042209c1b588051016044c0758009001a03b405480711166076c0c78293008a00b405080cf81ae0a82065c05100ee03ec04740c580a208b41378097833a001a045c22d00a200941378007033a042a041cef504063c02031c257003d0186062820480b704d44694037900610f41cb825b006d01260d0801a805f006c0d88197054e1e1a00dc097003500a60128111065e03840178a688037005400d8791003600543ce8261017e2d240008029004a16cc1ca820b017a09dc0248247019209b42d5816f0f2e04ec088814d00c60d0c3b68ab2803702fc00a8001000a0f4c0d680910116006c09d82c28037065424e801b093d00a605f9273031614641f3802901c606a464b4029a4e607cc04b8015004a062c4b7851900020cac1058029064209941634029802a0004939806f031625bc28c802503821d44014824d028100a6012875100521e440a0402987a6009413c8585006900560148b55029206040ca802500b6082c16b81eb002900a60ec805b0122025c012820b05ae17940c98061002a462c914823905164c3c1e981bb0d9209cc0144061812e03140c980330bc6179402d8091004a082c16b8049048e146411c83f101fa069c13b8061028209cc3d24061804a064c22b821315a900a60628193006600a202dc809040900a63c4867520a2016a012c1450052082c05e8195017e0af40f58025042629ba014c02903ae05141028273018a04149da8082805301840a280bf01960f343d3892f0051032e0cb81930ad607dc68486c5034224ea030c3d1036602fc03081050fc20142030c1b102ba032c0cb81930ad6018414f40cb8bd201740e240c98326051c05f84e8817310f484340b582d2011c298855b24e502ce062813081630a0c80e8225209502a679d82251e5d029e0ab86c50a62014204fc0bf035600ca04eca750eda299a04ac55b04ad0236379805e810719ac03fc52d00bf017c107807e80bf01fc02f821b207d01fe02f8e6b040e39da02fc2e300be0b3203ec17f003d017e02f87910d3e0654033c1eb024a04c202fc0670162083c6de805f00fa4d8c135807b01ee1e8203ec067041e017c031807d0d62082c12a8fa3043201fc3ce879b04a101fe77c8ffd1196413c3cb81b3030d017e033820f1eea018c03e86b1041608646de80b100be01ec07b905280bf15dc77c807f00be413a03fcef90f361d8c7fe83410366293203ec69f02fe126a033ce6b059a0b8c03e879b0f2a39fc031807f0e824b64a578e3b00aa019a03fc0630d62167c105407d85c60b340bf81d1018101ee19b81d080f307d454240679c4e15fc03f405982fe127201ec03d1ce6081c73c403d8436083c822403180b200c401e405b86460cb4829820120690166018906c807b41cc3958fe6806300c4392872f1fd500c683787271fbd00bea8389968027009c8b1401184e603ca003c05b00790006009802f01ee001c0088001037e49cc29e82df24e603741e98091035a03d4122400180261b640178007002219ac0d4810120a217e40a2816f00620444005800104161e24024804f02c2019c3ce8797262e067c02c85910122320408d876d0296048c387804c80cf089409540598022004c36c80070016000410585f902de414401887890092088c0bb879d0f2e09b413b814d1d6216aa024c0490b3e168479a4049864e3cba000c1450cd600440d480130db200bc003800b02de0444018810101ee06dc37780050b662574a6993bd00021d9c3c8878b035a17d40b0805b008e013c305813d0842019c3538cd300b2012448c843b00f1016618b8111036e17e433586ef00b2052c47f870b0e72115c0594059836e1bbc8fc88ff043a430c186805880cf16cc3b381b70cd61bbc37f86e908b6087404190c303ce0c340248059841a1cf2024c8c5118e4224444850f0f7d00c60088007077e004c018879104c20e52018c0110702082c33581a902de05142fc8013005e03dc00383bf035a040436c90510dde022c06491f9006214f4115948b05be15d42c487a30ece044402488f70fde034c0db804d0222016438785a1013e1cd2024c62b1b66265c9fb8b628063116c64086ff28be005610981608023001c017810101ee004c3358145003e00440188015077a03243e6845b0dfe1a6c06d84cb1c0a00740cc4031828a16cc4ae83170f22036c0cc84ca802b05bc33585f920a2004c0178007003e004408080f7028a082c3c480db09960874164845b028213140ea869b0255004693980a90371001e00985f902de01c400381a501320ef400a81711c0643f48fc8010800f004c0388531005e03dc36c81b720a217e4335814502de1bbc024820b000e007c7028099032200540b8802724b24de40df853d05be15d42cb879704961ba4018830d00ce0a540b3406795b607ec53a4031928208b4202800b02ce0c4c2788ada800f0124009802f01ee41442fc816f000e053c851878900621bfc22d80910139001e02480130a6200bc07b90510dde019c34d879704e6067c37f80070dce22e416f406782de004c01780490a62040436c90510bf219ac033878911661e8c0f486b5289d))) (q (ReplayFast.packedGroup 6 0x38c0d481d2802702fc00a801f0022004c00b81a302de082c042803b14dd005e05f800b002626944709089102e297c21686110de6103400a801f14ea27ac3179427132e1c2c5318767002e027410582810033001c29c800e802f265c3b3862f085a0efca21401388a607c407080bf001607c44d288e71092004c00b8a7b073a0c9437880851509005e0f881a304a602fc0058015003e0f2c00781e3055a154c1338a79011e0db43a1401583f6005400b81f514bd005e00b840d017e002c4d288ed0fe6005403c819308a607d40f188ab14f600241d185cf08b229dc01580e8802b02fc00586f3002e05dc00c81fb14de038c00a401983f6006c45580bf0016269447687f311c2422420680188037006c0bb81fb003a299200dc177003607ec00e808514e900760c980bf00161bcc00ac015047d006e1d180bf0016269447687f3081a1bcc0bb842f03f61164189817b032a064c0f580bf0029005e0fd80bf0016005c20689a511c223b484487f303ea297c00cc01914ce10a41d08459062605ea00cc25301ce29d41058db302f5005e071814702e500560a38001016a017a009c25314f9000e0538002801b1bdc0064011804a01b416b80bf01c6051c00e804903960ac429680bd0cd602ec13f82c301ca0c0c00c8007032a0044022875103c10036309816a8013002421d842d15b5002653f842f151500160028105000d00160ca814503d604140ca803f028a09c40128009026e04d414b8145001a0094885800480130514004803f0d1a09cc2364009828a00fc0098009012d004e0ca8145016500360a28025030e00343c086b100260514006878102fa09cc13080b880270654012814504e2003401b8038801b0514114800d032a0514138923d019900360a2923d032a0054009803f028a09c4105866b002e0b2c006818c802f04b4006820a802b065421e814504e2009401e82ab052e11a4029841d0cd602dc09d8f068027004c0a2818105820514012807502da522c2c38013063a0de4370823d261a314a009c025002600fc3468195004a009c0a28271039e01048a1400f803606c2006c143001d00260038871074e1e9a003c015000e01a404f812e800f005400483d304de0f3c1e4825d000e08640b9820b036a003411680170069003600483d3000e086410581b50065001e00a800907a609a413783cf07920974003839b003e0034025886f0046026401882af00e204740ad820a801b007c001822d032e50943be8991055e1bec1ab4007801a010c0238007000608b405382af015e016c05b80d8800f007c025855b000d011e00680430432082c0da8017006705fc01940178432082c0da8173045a2b540da83bb015e005a021c54123da095ca51801f000608b40b980a7006b2aac1898ad4801b1ee40d181b9018500260bf83d3003e086400a800900a200d42ea80ef0415001e02e824101b6010c006819701ee001a021c18b001900f60a282ba806b04ec17140238a4624da00ec00100fd005e0b18a56802b0f4c3ce8187033606e40cb86df0f3a019c3ce82750f3608c4030830e800b005c00a8005001e05dc011801d02f2020c77e401d808e234c00e8003036a48ca011c017002a003c0c182f6802f00140078017004609d40c1810680470524002801b00f9005e0028049030e0014024827504da09cc023855b04c200540079273030611b48008f971fee3efc7b28ebf00ca077418a8a7e802b001400a80170112082c3a581b7000a012c04a4017800a012c0bf81170939001601e8005053a07b4107904c800b0c1c002813900aa52bc36281b8800b005c1838005001e083c2d08c330416065c2d986c50f2a1e34a5781af1d0e01ec7148087042207fa00bc00f002e39cc183818900aa015c77e8f79006a082c011833e807f009408540239ce606240114035801e16cc011c78d0422416a00bc30702fe4b32007c00f1e8605fc0078f430302005c7a3820d1e7d005e0078f43002e138c5a48f3704023cfa00bc00f1e860604718820f1e7d003e2a98148801b06f429282150396108c15f80d0801300341068008801b30741078db6801307b460a40078006045c03e80590096015401381848007082c004800304320364006800702160abc00f8991002e01aa003c00300a20f4c0038457004a02f48c5801b02a201c41b58009061a29fc5348921038e0a64022802d0136028405182a10f921d44026830101aa2ad4081810d001d003610c800900a2000c0068025017a0f4c00d800708ae00d445989ab004603e4162816114d200fc0e381e9018e0a6201fca69021e2ad201ac00300a2086400683d3000e115c00d80bd004a062c5618a69038e0a6402281cd0476028405290c10aa22b6c6b4876d0161003608582af00ee26445aa806a80130144001812f0092234c00e80730372012408582af1322007c41c80af0265000e1168051041609bc00380030092234c037821900c5000e0548051045a000c1328234800702a406c803f068208b404580c50416084c00482010b423cc402882591f3a11541b58077017a000c10b829b006a073445981610ade0b12001c051045a031405480d90416084c00482010b423cc41a082591f3a11541b58077012200fc0fc8821104e4274402880b224e2ff4001811307560b7400681f10196033a004c051202a037411a83410d32) (q (ReplayFast.packedGroup 4 0x62007c195001a000c05f800b0292047c158861114d21bcc3b2841911c2205c007820b005e0cac09f8a7f13d60bc41ae400f832a000c1588a69017e002c006876511c242241478ad50c5636cc4c58121154a2b0c55a83bf01020ca400780cd11460544933802d0126084a006c003000a2b6c0028003010a2b540d1820b02de00ea001c0bf002a007c009832b017e002c4d288e12112005400f80132316082c87e801b00062b3c6d98aa28007065405f8015003e004c87e820b0006179c00589a511da1fcc47587f111c24224308840d002e262c53a8ab106261b5c8b88023153e0e6c210800f02aa087c00690a702ca0fcc07f8119272a02aa006c00f001a03ea00dc28d0025003615480910181000e05f800b134a23848448015003e004c8c580030192078c1e58159041626dc0a38212800702fc00a801f0026002c4d280172316000c0f1801b003a008c533800d1565008e05f800b134a23b43f988e1211218443798015003e004c21482d9050e2b041cd898b02b2082a00ec0bf0016269447687f3151e0b64548401b8026114c15c4003832a04c40b78195017e005400f8013023e154c098800b134a2384844840d0de6462c19581470416001c000800f00be053c0248091048a03ec3399403015a1ff423f804f136e165c3cb8002802f) (ReplayFast.packedGroup 3 0x28003017e001c00f800115aa05cc0ca800904160034001814703020a14124824f0bca052438580d30b5a04fc3c8815f123e24cc53f4001832a002410580bf000e002c0c981f7028e000449e808c8013000c0048a69067602fc00381e48013003431580bf000e007c001800b08324bec55281ef21fa29fa003c00d000602fc005800f002218ac0108a6900121d9420c88e125f6060440b9089154a1efc3e0898b21fa1d9c3858ac314fe001ca214009801a1ee400184350c8e0022008c20b001a000c1958a7f017e002c0088a690c26003c0c087b90de61d9420c88e113d600a440b870b0ece)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39349 : (runProg 6 (evenMask 217) (s39349,get4 s39349 0) p39349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h64 h72 h80 h84 h99 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R (R Z7704 u64 64) u99 99),(R u1 Z3 1)⟩,⟨(R u16 Z796 16),Z4510,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1497 93),Z5974,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6681,Z2329,Z2329⟩⟩,⟨⟨(R Z163 u8 8),Z3649,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1041 84),(R (R Z4774 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1723,(R Z6134 u99 99),Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6876,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z460,(R (R Z3976 u8 8) u72 72),Z460,Z460⟩,⟨Z1195,Z4910,Z1195,Z1195⟩,⟨Z1927,Z6364,Z1927,Z1927⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7282 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z570 16),Z4147,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1383,Z5433,Z1383,Z1383⟩,⟨Z2156,Z6504,Z2156,Z2156⟩,⟨(R u124 Z3035 124),Z7543,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,Z7742,(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4564,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1531 93),Z6010,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6753,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,(R (R Z4813 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1762,Z6186,Z1762,Z1762⟩,⟨(R u113 Z2552 113),Z6993,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z496,(R (R Z4005 u8 8) u72 72),Z496,Z496⟩,⟨(R (R Z1251 u72 72) u120 120),Z4982,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1961,Z6402,Z1961,Z1961⟩,⟨(R u103 Z2833 103),Z7341,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z593,Z4207,Z593,Z593⟩,⟨Z1419,Z5526,Z1419,Z1419⟩,⟨(R u44 Z2198 44),Z6552,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7599 u99 99),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R Z7773 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z969 84),Z4692,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1582 93),Z6048,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6808,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z291,Z3818,Z291,Z291⟩,⟨Z1133,(R (R Z4837 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u44 Z1826 44),Z6224,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2589 49),(R Z7128 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z518,(R (R Z4028 u8 8) u72 72),Z518,Z518⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨(R u103 Z2013 103),Z6440,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2895 49),Z7375,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4328,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),Z5610,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2249 44),(R Z6588 u99 99),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7643 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7808,(R u1 Z92 1)⟩,⟨(R u84 Z1025 84),(R (R Z4753 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1647,Z6084,Z1647,Z1647⟩,⟨(R u49 Z2494 49),Z6845,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z343,Z3873,Z343,Z343⟩,⟨Z1154,(R (R Z4862 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1860,Z6270,Z1860,Z1860⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7229 u99 99),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z550,Z4079,Z550,Z550⟩,⟨Z1355,Z5223,Z1355,Z1355⟩,⟨(R u103 Z2061 103),Z6476,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z2987 124),Z7514,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z767,Z4418,Z767,Z767⟩,⟨(R u29 Z1475 29),Z5718,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6626 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3320,Z7678,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3401,(R Z7722 u64 64),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4519,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5982,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R Z6688 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3672,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u29 Z1056 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1736,Z6148,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6912,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z472,(R (R Z3982 u8 8) u72 72),Z472,Z472⟩,⟨Z1199,Z4924,Z1199,Z1199⟩,⟨Z1937,Z6372,Z1937,Z1937⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7289 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u44 Z574 44),Z4155,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨Z2172,Z6520,Z2172,Z2172⟩,⟨Z3051,Z7559,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z7747 u64 64),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z4588,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1554 29),Z6018,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R Z6763 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,(R (R Z4817 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1787 u39 39),Z6196,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),(R (R Z7008 u64 64) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z500,(R (R Z4010 u8 8) u72 72),Z500,Z500⟩,⟨(R u93 Z1281 93),Z5003,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1965,Z6410,Z1965,Z1965⟩,⟨(R u56 Z2846 56),Z7347,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4219,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5541,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2231,Z6560,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7607,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R Z7784 u99 99),(R u65 Z64 65)⟩,⟨Z979,(R (R Z4736 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1592 93),Z6056,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6820 u99 99),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R Z295 u72 72),Z3829,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1137,(R (R Z4842 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1830,Z6240,Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z7144 u64 64) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z535,(R (R Z4046 u8 8) u72 72),Z535,Z535⟩,⟨Z1330,Z5092,Z1330,Z1330⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6450,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2934 113),Z7390,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z685 16),Z4347,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5633,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u44 Z2257 44),(R Z6596 u99 99),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3258,Z7649,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R Z7816 u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z1029 84),(R (R Z4757 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1655 u80 80),Z6094,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),(R Z6850 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3877,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1161,(R (R Z4870 u8 8) u72 72),Z1161,Z1161⟩,⟨(R Z1867 u99 99),Z6280,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2714 113),Z7242,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,⟨Z1359,Z5238,Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z6482,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3012,Z7523,Z3012,Z3012⟩⟩,⟨⟨(R Z773 u80 80),Z4432,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),Z5774,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6658,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,Z7682,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R Z7731 u64 64),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4531,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),Z5990,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6704,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u84 Z181 84),Z3710,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1076 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1753,Z6160,Z1753,Z1753⟩,⟨(R u49 Z2528 49),(R Z6958 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z482,(R (R Z3991 u8 8) u72 72),Z482,Z482⟩,⟨(R u56 Z1205 56),Z4955,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1946,Z6384,Z1946,Z1946⟩,⟨Z2802,Z7318,Z2802,Z2802⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4187,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨(R Z2183 u108 108),(R Z6532 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3083 124),Z7568,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7758 u64 64),(R u1 Z36 1)⟩,⟨Z936,Z4604,Z936,Z936⟩,⟨(R u29 Z1564 29),(R Z6025 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R Z6778 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z256,Z3767,Z256,Z256⟩,⟨Z1118,(R (R Z4825 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1818,Z6204,Z1818,Z1818⟩,⟨Z2575,Z7029,Z2575,Z2575⟩⟩,⟨⟨Z504,(R (R Z4015 u8 8) u72 72),Z504,Z504⟩,⟨(R u93 Z1293 93),Z5014,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z6418,Z1969,Z1969⟩,⟨(R u56 Z2856 56),Z7356,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4234,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1442,Z5588,Z1442,Z1442⟩,⟨(R Z2238 u108 108),(R Z6568 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7629 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3581,(R Z7789 u99 99),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),(R (R Z4740 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1604,Z6064,Z1604,Z1604⟩,⟨(R (R Z2483 u80 80) u108 108),Z6829,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z299 u72 72),Z3850,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1142,(R (R Z4849 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1834,Z6248,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z7183,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z541,Z4055,Z541,Z541⟩,⟨Z1343,Z5117,Z1343,Z1343⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6458 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u62 Z2952 62),Z7493,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z718 u80 80),Z4370,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1458 124),Z5656,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6608,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3296 124),(R Z7654 u99 99),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7844,(R u65 Z116 65)⟩,⟨(R u84 Z1033 84),(R (R Z4762 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6106,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6854 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1172,(R (R Z4884 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1871,(R Z6292 u64 64),Z1871,Z1871⟩,⟨(R u62 Z2743 62),Z7249,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z562,Z4099,Z562,Z562⟩,⟨Z1368,Z5251,Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R Z6489 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3026 124),(R Z7531 u99 99),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4466,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1489 93),Z5942,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6666,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R Z7688 u99 99),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7737 u99 99),(R u65 Z23 65)⟩,⟨(R Z905 u20 20),Z4553,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5998,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2357 109),(R Z6730 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3725,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1091,(R (R Z4806 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1758,Z6180,Z1758,Z1758⟩,⟨(R u49 Z2532 49),(R Z6981 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,(R (R Z3998 u8 8) u72 72),Z488,Z488⟩,⟨(R u84 Z1228 84),Z4970,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1950,Z6392,Z1950,Z1950⟩,⟨(R u103 Z2829 103),Z7332,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4198,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1412,Z5474,Z1412,Z1412⟩,⟨Z2187,Z6540,Z2187,Z2187⟩,⟨(R u124 Z3091 124),(R Z7588 u99 99),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z7765 u64 64),(R u1 Z40 1)⟩,⟨(R Z959 u20 20),Z4656,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1568 29),Z6034,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6798,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨Z1122,(R (R Z4829 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1822,Z6216,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R Z7094 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,(R (R Z4024 u8 8) u72 72),Z509,Z509⟩,⟨Z1311,Z5028,Z1311,Z1311⟩,⟨Z1975,Z6430,Z1975,Z1975⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7362 u99 99),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4316,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1446 124),Z5599,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2243 44),(R Z6580 u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3211,Z7638,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7794 u99 99),Z88⟩,⟨(R u84 Z1021 84),(R (R Z4745 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1628 u64 64),Z6072,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6840,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3857,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1146,(R (R Z4854 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u44 Z1838 44),Z6256,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 Z2662 124),Z7210,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z545,Z4066,Z545,Z545⟩,⟨Z1349,Z5208,Z1349,Z1349⟩,⟨(R u56 Z2047 56),Z6470,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2970 u60 60),Z7502,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z722,Z4388,Z722,Z722⟩,⟨(R u29 Z1470 29),Z5671,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z6618,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7659 u64 64) u99 99),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R Z7848 u64 64),(R u65 Z128 65)⟩,⟨(R u84 Z1037 84),(R (R Z4770 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6862 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1184,(R (R Z4897 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6356,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2754 62),(R Z7260 u99 99),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u16 Z566 16),Z4132,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1378,Z5271,Z1378,Z1378⟩,⟨(R u44 Z2147 44),Z6496,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z3031 124),(R (R Z7538 u64 64) u99 99),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4475,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1493 93),Z5962,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6674,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,(R Z7697 u99 99),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7706,(R u1 Z5 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4514,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1499 93),Z5976,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z6682,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3651,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1042,(R (R Z4775 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1725,(R Z6136 u99 99),Z1725,Z1725⟩,⟨(R u113 Z2519 113),(R Z6877 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z465,(R (R Z3978 u8 8) u72 72),Z465,Z465⟩,⟨Z1196,Z4911,Z1196,Z1196⟩,⟨Z1931,(R Z6366 u99 99),Z1931,Z1931⟩,⟨(R Z2783 u120 120),Z7284,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),Z4148,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1386,Z5434,Z1386,Z1386⟩,⟨Z2161,Z6512,Z2161,Z2161⟩,⟨Z3037,Z7544,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7743,(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4567,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1532 93),Z6012,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,(R Z6755 u99 99),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,(R (R Z4814 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1763,Z6188,Z1763,Z1763⟩,⟨(R u113 Z2553 113),Z6995,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z497,(R (R Z4006 u8 8) u72 72),Z497,Z497⟩,⟨Z1254,Z4984,Z1254,Z1254⟩,⟨Z1962,Z6404,Z1962,Z1962⟩,⟨(R Z2835 u120 120),(R Z7342 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z594,Z4211,Z594,Z594⟩,⟨Z1425,Z5531,Z1425,Z1425⟩,⟨(R u44 Z2199 44),Z6554,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7600 u99 99),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R Z7774 u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z970 84),Z4706,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1583 93),Z6050,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),(R Z6809 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1134,(R (R Z4838 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u44 Z1827 44),Z6228,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2590 49),Z7131,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z519,(R (R Z4030 u8 8) u72 72),Z519,Z519⟩,⟨Z1322,Z5063,Z1322,Z1322⟩,⟨(R u103 Z2019 103),Z6442,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2921 113),(R Z7376 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4332,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z5611,Z1451,Z1451⟩,⟨(R u44 Z2251 44),(R Z6590 u99 99),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3237 u61 61),Z7644,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,Z7809,(R u1 Z99 1)⟩,⟨(R u84 Z1026 84),(R (R Z4754 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1650,Z6086,Z1650,Z1650⟩,⟨(R u49 Z2496 49),Z6846,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3874,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1155,(R (R Z4863 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1863,Z6272,Z1863,Z1863⟩,⟨Z2681,Z7230,Z2681,Z2681⟩⟩,⟨⟨Z551,Z4080,Z551,Z551⟩,⟨Z1356,Z5224,Z1356,Z1356⟩,⟨Z2067,Z6478,Z2067,Z2067⟩,⟨(R u124 Z2988 124),Z7517,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z768,Z4422,Z768,Z768⟩,⟨(R u29 Z1477 29),Z5732,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z6628 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,Z7679,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z7725,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4520,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5984,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6692,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3675,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1057 29),(R (R Z4783 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1737,Z6150,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6927,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z475,(R (R Z3983 u8 8) u72 72),Z475,Z475⟩,⟨Z1200,Z4926,Z1200,Z1200⟩,⟨Z1940,Z6378,Z1940,Z1940⟩,⟨Z2787,(R Z7291 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u44 Z575 44),Z4156,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1402,Z5443,Z1402,Z1402⟩,⟨Z2179,Z6524,Z2179,Z2179⟩,⟨(R u124 Z3079 124),(R Z7560 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7754,(R u65 Z32 65)⟩,⟨Z926,Z4595,Z926,Z926⟩,⟨(R u29 Z1555 29),Z6020,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),Z6766,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨Z1114,(R (R Z4819 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1788 u39 39),(R Z6198 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z7010,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z501,(R (R Z4011 u8 8) u72 72),Z501,Z501⟩,⟨(R u93 Z1286 93),Z5005,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z6412,Z1966,Z1966⟩,⟨(R u56 Z2847 56),Z7351,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4220,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5546,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2234,Z6562,Z2234,Z2234⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7611 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7785 u99 99),(R u65 Z65 65)⟩,⟨Z980,(R (R Z4737 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1593 93),Z6058,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,Z6824,Z2469,Z2469⟩⟩,⟨⟨(R Z296 u72 72),Z3830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1138,(R (R Z4843 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1831,Z6242,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z7165,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z536,(R (R Z4047 u8 8) u72 72),Z536,Z536⟩,⟨Z1332,Z5093,Z1332,Z1332⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6452,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2939 113),(R Z7391 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z696,Z4350,Z696,Z696⟩,⟨(R u124 Z1455 124),Z5646,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2260 44),(R (R Z6598 u64 64) u99 99),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3260,Z7650,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,Z7835,(R u1 Z103 1)⟩,⟨(R u84 Z1030 84),(R (R Z4758 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1656 u80 80),(R Z6098 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6851 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨Z1167,(R (R Z4871 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R Z1868 u99 99) u108 108),Z6284,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2720 113),Z7243,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,Z4094,Z559,Z559⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6484,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3016,Z7525,Z3016,Z3016⟩⟩,⟨⟨(R Z774 u80 80),Z4444,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),Z5782,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6660,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R Z7684 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z7733 u99 99),(R u65 Z20 65)⟩,⟨Z883,Z4532,Z883,Z883⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5992,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2338 45),(R Z6708 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3716,Z182,Z182⟩,⟨(R u93 Z1077 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1754,(R Z6168 u64 64),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6970 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,(R (R Z3992 u8 8) u72 72),Z483,Z483⟩,⟨(R u56 Z1210 56),Z4957,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1947,Z6386,Z1947,Z1947⟩,⟨(R Z2813 u39 39),(R Z7319 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z579,Z4194,Z579,Z579⟩,⟨Z1409,Z5466,Z1409,Z1409⟩,⟨(R Z2184 u108 108),(R Z6534 u99 99),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3085 124),Z7576,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z7761,(R u1 Z37 1)⟩,⟨Z953,Z4619,Z953,Z953⟩,⟨(R u29 Z1565 29),(R Z6026 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6795,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z267,Z3773,Z267,Z267⟩,⟨Z1119,(R (R Z4826 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1819,Z6210,Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R Z7030 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z506,(R (R Z4016 u8 8) u72 72),Z506,Z506⟩,⟨Z1304,Z5015,Z1304,Z1304⟩,⟨Z1971,Z6420,Z1971,Z1971⟩,⟨(R u56 Z2859 56),Z7357,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4250,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1443 124),Z5592,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6570 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7631 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,(R (R Z7790 u64 64) u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),(R (R Z4741 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1606,(R Z6066 u99 99),Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6830 u99 99),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1143,(R (R Z4850 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u44 Z1835 44),Z6250,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2626 u99 99),Z7185,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z542,Z4056,Z542,Z542⟩,⟨Z1346,Z5138,Z1346,Z1346⟩,⟨Z2030,(R Z6460 u99 99),Z2030,Z2030⟩,⟨(R u62 Z2953 62),Z7496,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z719 u80 80),Z4374,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5657,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6610,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3297 124),(R Z7655 u99 99),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z7845 u64 64),(R u65 Z117 65)⟩,⟨(R u84 Z1034 84),(R (R Z4763 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6114,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6855 u64 64) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1175,(R (R Z4888 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6350,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7251,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z563,Z4118,Z563,Z563⟩,⟨Z1369,Z5252,Z1369,Z1369⟩,⟨(R u109 Z2122 109),(R Z6490 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3028 124),(R Z7533 u99 99),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4467,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1490 93),Z5946,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6668,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,Z7689,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z7738 u99 99),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4555,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1527 93),Z6000,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R Z6747 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,Z3726,Z194,Z194⟩,⟨Z1095,(R (R Z4807 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1759,Z6182,Z1759,Z1759⟩,⟨(R u113 Z2549 113),Z6987,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z489,(R (R Z3999 u8 8) u72 72),Z489,Z489⟩,⟨Z1229,Z4972,Z1229,Z1229⟩,⟨Z1951,Z6396,Z1951,Z1951⟩,⟨(R u103 Z2830 103),Z7333,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4202,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1413,Z5514,Z1413,Z1413⟩,⟨(R Z2188 u108 108),Z6546,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3093 124),Z7589,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R Z7767 u64 64),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),Z4671,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1569 29),Z6036,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z6801,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z282,Z3797,Z282,Z282⟩,⟨Z1124,(R (R Z4831 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u44 Z1823 44),Z6218,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2586 49),(R Z7106 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z510,(R (R Z4025 u8 8) u72 72),Z510,Z510⟩,⟨Z1315,Z5041,Z1315,Z1315⟩,⟨(R u103 Z2006 103),Z6432,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7364 u99 99),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4318,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1447 84),Z5601,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2244 44),(R Z6582 u99 99),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7640,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7795 u64 64) u99 99),(R u1 Z89 1)⟩,⟨(R u84 Z1022 84),(R (R Z4746 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1637,Z6078,Z1637,Z1637⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z340,Z3861,Z340,Z340⟩,⟨Z1147,(R (R Z4858 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1841,(R Z6258 u99 99),Z1841,Z1841⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7214 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,⟨Z1352,Z5213,Z1352,Z1352⟩,⟨(R (R Z2052 u8 8) u39 39),Z6472,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z2975 124),Z7504,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z724,Z4394,Z724,Z724⟩,⟨(R u29 Z1471 29),Z5697,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z6620,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3317,Z7662,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3644,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1038 84),(R (R Z4771 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6869,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1186,Z4904,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6358,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2770,(R Z7262 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z567,Z4136,Z567,Z567⟩,⟨Z1380,Z5278,Z1380,Z1380⟩,⟨(R u44 Z2150 44),(R Z6498 u99 99),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3032 124),Z7540,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4476,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1494 93),Z5964,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6676,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3355,(R Z7699 u99 99),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7707,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4515,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6684,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3653,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z4777 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1734,Z6138,Z1734,Z1734⟩,⟨(R u113 Z2521 113),(R Z6880 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z466,(R (R Z3979 u8 8) u72 72),Z466,Z466⟩,⟨Z1197,Z4912,Z1197,Z1197⟩,⟨Z1934,(R Z6368 u99 99),Z1934,Z1934⟩,⟨(R (R Z2784 u120 120) u126 126),Z7285,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4151,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1394,Z5436,Z1394,Z1394⟩,⟨Z2170,Z6514,Z2170,Z2170⟩,⟨Z3038,(R Z7545 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7745,(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z4568,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1534 93),Z6014,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6758,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R (R Z4815 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1774,Z6192,Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z6996,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z498,(R (R Z4007 u8 8) u72 72),Z498,Z498⟩,⟨(R u29 Z1255 29),Z4996,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z6406,Z1963,Z1963⟩,⟨(R u56 Z2841 56),(R Z7344 u99 99),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z599,Z4212,Z599,Z599⟩,⟨(R (R Z1435 u20 20) u60 60),Z5532,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2209,Z6556,Z2209,Z2209⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7601 u99 99),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R (R Z7775 u64 64) u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z971 84),(R (R Z4733 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1590 93),Z6052,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R Z6817 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨Z1135,(R (R Z4839 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1828,(R Z6232 u64 64),Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z7136 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z522,(R (R Z4031 u8 8) u72 72),Z522,Z522⟩,⟨Z1323,Z5072,Z1323,Z1323⟩,⟨(R u103 Z2023 103),Z6444,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2927 113),Z7386,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4334,Z671,Z671⟩,⟨(R u124 Z1452 124),Z5612,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2253 44),(R Z6592 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3242,Z7646,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7810,(R u1 Z100 1)⟩,⟨(R u84 Z1027 84),(R (R Z4755 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1653 u80 80),Z6090,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2499 49),(R Z6847 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3875,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1158,(R (R Z4867 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z1865 u99 99) u108 108),Z6274,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z7233,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,⟨Z1357,Z5226,Z1357,Z1357⟩,⟨(R (R Z2082 u72 72) u120 120),Z6480,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2997 u126 126),(R Z7521 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z771 u80 80),Z4427,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5737,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z6654,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,Z7680,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R Z7726 u64 64),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4527,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5986,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6696,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z176,Z3677,Z176,Z176⟩,⟨Z1065,(R (R Z4799 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1749,Z6154,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z6951,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z476,(R (R Z3984 u8 8) u72 72),Z476,Z476⟩,⟨Z1201,Z4927,Z1201,Z1201⟩,⟨Z1943,Z6380,Z1943,Z1943⟩,⟨(R u56 Z2791 56),(R Z7311 u99 99),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4163,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1406,Z5444,Z1406,Z1406⟩,⟨Z2180,Z6526,Z2180,Z2180⟩,⟨(R u124 Z3080 124),(R Z7565 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7756,(R u65 Z34 65)⟩,⟨Z927,Z4599,Z927,Z927⟩,⟨(R u29 Z1556 29),Z6022,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z6768,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1116,(R (R Z4820 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1789,(R Z6200 u99 99),Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z7011,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z502,(R (R Z4012 u8 8) u72 72),Z502,Z502⟩,⟨(R u93 Z1287 93),Z5006,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,(R Z6414 u99 99),Z1967,Z1967⟩,⟨(R u56 Z2850 56),(R Z7352 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4227,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1440,Z5550,Z1440,Z1440⟩,⟨(R (R Z2236 u99 99) u108 108),Z6564,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7625,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R (R Z7786 u64 64) u99 99),(R u65 Z66 65)⟩,⟨Z988,(R (R Z4738 u8 8) u72 72),Z988,Z988⟩,⟨(R u93 Z1594 93),Z6060,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2475,Z6826,Z2475,Z2475⟩⟩,⟨⟨(R Z297 u72 72),Z3843,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1139,(R (R Z4844 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u44 Z1832 44),Z6244,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2612 113),(R Z7169 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z537,(R (R Z4048 u8 8) u72 72),Z537,Z537⟩,⟨Z1341,Z5097,Z1341,Z1341⟩,⟨(R u103 Z2027 103),Z6454,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2942,Z7395,Z2942,Z2942⟩⟩,⟨⟨Z714,Z4352,Z714,Z714⟩,⟨(R u84 Z1456 84),Z5653,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z6600 u64 64) u99 99),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3261,(R Z7651 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R Z7836 u64 64),(R u1 Z104 1)⟩,⟨(R u84 Z1031 84),(R (R Z4759 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1657 u80 80),(R Z6100 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2508 113),(R Z6852 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1169,(R (R Z4875 u8 8) u72 72),Z1169,Z1169⟩,⟨(R (R Z1869 u99 99) u108 108),Z6286,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2731,(R Z7247 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z560,Z4095,Z560,Z560⟩,⟨Z1362,Z5241,Z1362,Z1362⟩,⟨(R u109 Z2115 109),Z6486,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z7526,Z3018,Z3018⟩⟩,⟨⟨Z776,Z4447,Z776,Z776⟩,⟨(R u93 Z1487 93),Z5906,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6662,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,(R Z7686 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7735 u99 99),(R u65 Z21 65)⟩,⟨Z901,Z4536,Z901,Z901⟩,⟨(R u29 Z1508 29),(R Z5994 u99 99),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6712 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u84 Z183 84),Z3718,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1082 93),(R (R Z4803 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,Z6172,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6974,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z485,(R (R Z3994 u8 8) u72 72),Z485,Z485⟩,⟨(R u56 Z1216 56),Z4961,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1948,Z6388,Z1948,Z1948⟩,⟨(R u103 Z2827 103),Z7320,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u44 Z580 44),Z4195,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1410,Z5468,Z1410,Z1410⟩,⟨(R Z2185 u108 108),(R Z6536 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7577 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7762 u64 64),(R u1 Z38 1)⟩,⟨Z954,Z4651,Z954,Z954⟩,⟨(R u29 Z1566 29),(R Z6028 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6796,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3774,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1120,(R (R Z4827 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u44 Z1820 44),Z6212,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),(R Z7035 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z507,(R (R Z4022 u8 8) u72 72),Z507,Z507⟩,⟨Z1307,Z5016,Z1307,Z1307⟩,⟨Z1972,Z6426,Z1972,Z1972⟩,⟨(R (R u56 Z2861 56) u64 64),Z7360,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z618,Z4251,Z618,Z618⟩,⟨(R u84 Z1444 84),Z5593,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6572 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7633,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R Z7792 u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),(R (R Z4742 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1617,(R Z6068 u99 99),Z1617,Z1617⟩,⟨(R Z2485 u80 80),(R Z6838 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z317,Z3855,Z317,Z317⟩,⟨Z1144,(R (R Z4852 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u44 Z1836 44),Z6252,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,(R Z7187 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,⟨Z1347,Z5148,Z1347,Z1347⟩,⟨(R u56 Z2042 56),Z6462,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2964 62),(R Z7500 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4382,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),Z5662,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6612,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3300,(R Z7657 u99 99),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7846,(R u65 Z125 65)⟩,⟨(R u84 Z1035 84),(R (R Z4767 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6116,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6857,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1180,(R (R Z4889 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z6352,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7256 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z564,Z4119,Z564,Z564⟩,⟨Z1370,Z5257,Z1370,Z1370⟩,⟨Z2133,(R Z6492 u64 64),Z2133,Z2133⟩,⟨(R u124 Z3029 124),(R Z7534 u99 99),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4471,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1491 93),Z5954,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z6672 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,Z7691,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R Z7739 u99 99),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4556,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1528 93),Z6006,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6748,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3729,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z4808 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1760,Z6184,Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R Z6991 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z491,(R (R Z4002 u8 8) u72 72),Z491,Z491⟩,⟨(R u84 Z1232 84),Z4979,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1954,(R Z6398 u64 64),Z1954,Z1954⟩,⟨Z2831,(R Z7334 u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4203,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1414,Z5521,Z1414,Z1414⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,⟨(R u124 Z3096 124),Z7591,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R Z7770 u99 99),(R u1 Z42 1)⟩,⟨(R u84 Z967 84),Z4676,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1580 93),Z6038,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z6803,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨Z1127,(R (R Z4832 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1824,Z6220,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z7113,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z511,(R (R Z4026 u8 8) u72 72),Z511,Z511⟩,⟨Z1316,Z5046,Z1316,Z1316⟩,⟨(R u103 Z2007 103),Z6434,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7367 u99 99),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4322,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5602,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u44 Z2246 44),(R Z6584 u99 99),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7641,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R (R Z7796 u64 64) u99 99),(R u1 Z90 1)⟩,⟨(R u84 Z1023 84),(R (R Z4750 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1641,Z6080,Z1641,Z1641⟩,⟨(R u49 Z2492 49),Z6843,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3866,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1148,(R (R Z4859 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1856,(R Z6260 u99 99),Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z7227,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z547,Z4071,Z547,Z547⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨(R u103 Z2057 103),Z6473,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z2976 124),Z7507,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4398,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1473 29),Z5711,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z6622,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3318,(R Z7666 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u84 Z1039 84),(R (R Z4772 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6873 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z455,(R (R Z3974 u8 8) u72 72),Z455,Z455⟩,⟨Z1190,Z4906,Z1190,Z1190⟩,⟨Z1924,Z6360,Z1924,Z1924⟩,⟨Z2779,(R (R Z7264 u64 64) u99 99),Z2779,Z2779⟩⟩,⟨⟨Z568,Z4138,Z568,Z568⟩,⟨Z1381,Z5279,Z1381,Z1381⟩,⟨(R u44 Z2151 44),(R Z6500 u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3033 124),Z7541,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4486,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1495 93),Z5966,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6678,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7700 u99 99),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z7711 u64 64),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5980,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6685 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3671,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u29 Z1051 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1735,Z6146,Z1735,Z1735⟩,⟨Z2522,(R Z6882 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z471,(R (R Z3980 u8 8) u72 72),Z471,Z471⟩,⟨Z1198,Z4922,Z1198,Z1198⟩,⟨Z1936,Z6370,Z1936,Z1936⟩,⟨(R Z2785 u126 126),(R Z7286 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z573,Z4152,Z573,Z573⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨Z2171,Z6516,Z2171,Z2171⟩,⟨Z3044,Z7558,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7746,(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z4587,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1553,Z6016,Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6759,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1109,(R (R Z4816 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1786 u39 39),Z6194,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),(R Z7003 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z499,(R (R Z4008 u8 8) u72 72),Z499,Z499⟩,⟨(R u29 Z1266 29),Z5002,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1964,Z6408,Z1964,Z1964⟩,⟨(R u56 Z2844 56),Z7345,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z605,Z4215,Z605,Z605⟩,⟨(R (R Z1437 u20 20) u60 60),Z5533,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2215,Z6558,Z2215,Z2215⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7604 u64 64) u99 99),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R Z7782 u99 99),(R u65 Z63 65)⟩,⟨(R u84 Z972 84),(R (R Z4734 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1591 93),Z6054,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6819,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R Z294 u72 72),Z3827,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1136,(R (R Z4840 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u44 Z1829 44),Z6238,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2602 113),(R Z7139 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z531,(R (R Z4032 u8 8) u72 72),Z531,Z531⟩,⟨Z1327,Z5089,Z1327,Z1327⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z6448 u64 64),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2933 113),(R Z7387 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4336,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1453 84),Z5616,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u44 Z2255 44),(R Z6594 u99 99),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3246,Z7647,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R Z7811 u64 64),(R u1 Z101 1)⟩,⟨(R u84 Z1028 84),(R (R Z4756 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1654,Z6092,Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R Z6848 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3876,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1160,(R (R Z4869 u8 8) u72 72),Z1160,Z1160⟩,⟨(R (R Z1866 u99 99) u108 108),Z6276,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2713 113),(R Z7239 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,⟨Z1358,Z5234,Z1358,Z1358⟩,⟨Z2083,Z6481,Z2083,Z2083⟩,⟨Z2999,(R Z7522 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z772 u80 80),Z4430,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),Z5768,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6656,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3324,(R Z7681 u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7729 u64 64),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4528,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z5988,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R Z6700 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3689,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1070 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,Z6156,Z1751,Z1751⟩,⟨(R u49 Z2526 49),Z6954,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z478,(R (R Z3990 u8 8) u72 72),Z478,Z478⟩,⟨Z1203,Z4931,Z1203,Z1203⟩,⟨Z1945,Z6382,Z1945,Z1945⟩,⟨(R u56 Z2796 56),Z7312,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z577 16),Z4172,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1407,Z5454,Z1407,Z1407⟩,⟨Z2182,Z6528,Z2182,Z2182⟩,⟨(R u124 Z3082 124),Z7567,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7757,Z35⟩,⟨Z934,Z4600,Z934,Z934⟩,⟨(R u29 Z1557 29),Z6024,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R Z6770 u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z255,Z3765,Z255,Z255⟩,⟨Z1117,(R (R Z4821 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1791 u39 39),Z6202,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,Z7022,Z2574,Z2574⟩⟩,⟨⟨Z503,(R (R Z4014 u8 8) u72 72),Z503,Z503⟩,⟨(R u93 Z1292 93),Z5011,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,(R Z6416 u99 99),Z1968,Z1968⟩,⟨(R u56 Z2853 56),(R Z7353 u99 99),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z615 u108 108),Z4231,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u84 Z1441 84),Z5571,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6566 u64 64),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7626 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R Z7788 u99 99),(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),(R (R Z4739 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1595 93),Z6062,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2482 u108 108),(R Z6828 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z298,Z3847,Z298,Z298⟩,⟨Z1140,(R (R Z4848 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u44 Z1833 44),Z6246,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2614 113),Z7177,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z539,Z4052,Z539,Z539⟩,⟨Z1342,Z5103,Z1342,Z1342⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6456,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2946,(R Z7397 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z715,Z4366,Z715,Z715⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5654,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6606,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3263,(R Z7652 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R Z7839 u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z1032 84),(R (R Z4761 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1658 u80 80),Z6104,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6853 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z429,Z3880,Z429,Z429⟩,⟨Z1170,(R (R Z4883 u8 8) u72 72),Z1170,Z1170⟩,⟨(R Z1870 u108 108),Z6288,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,(R Z7248 u99 99),Z2734,Z2734⟩⟩,⟨⟨Z561,Z4096,Z561,Z561⟩,⟨Z1363,Z5247,Z1363,Z1363⟩,⟨(R u109 Z2116 109),Z6488,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),(R Z7530 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),Z4450,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1488 93),Z5938,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6664,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,(R Z7687 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7736 u99 99),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),Z4551,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5996 u99 99),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2356 109),Z6721,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3719,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1083 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,Z6178,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6977,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,(R (R Z3996 u8 8) u72 72),Z486,Z486⟩,⟨(R (R Z1222 u8 8) u20 20),Z4968,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1949,Z6390,Z1949,Z1949⟩,⟨Z2828,(R Z7323 u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u44 Z581 44),Z4196,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1411,Z5472,Z1411,Z1411⟩,⟨(R Z2186 u108 108),Z6538,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3089 124),(R Z7587 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7764,(R u1 Z39 1)⟩,⟨(R Z958 u20 20),Z4652,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1567 29),Z6030,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R Z6797 u99 99),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3793,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1121,(R (R Z4828 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1821,Z6214,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z7087,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z508,(R (R Z4023 u8 8) u72 72),Z508,Z508⟩,⟨Z1309,Z5022,Z1309,Z1309⟩,⟨Z1974,Z6428,Z1974,Z1974⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7361 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4314,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,Z5598,Z1445,Z1445⟩,⟨(R Z2241 u99 99),(R Z6578 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7634 u99 99),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3586,(R (R Z7793 u64 64) u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z1020 84),(R (R Z4744 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u16 Z1623 16),Z6070,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6839 u99 99),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3856,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1145,(R (R Z4853 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1837,Z6254,Z1837,Z1837⟩,⟨(R (R Z2652 u20 20) u60 60),Z7207,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,⟨Z1348,Z5150,Z1348,Z1348⟩,⟨(R u56 Z2044 56),Z6464,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2965 62),Z7501,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z721 u80 80),Z4384,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1469 29),Z5666,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z6616,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3309 124),(R Z7658 u99 99),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R Z7847 u64 64),(R u65 Z126 65)⟩,⟨(R u84 Z1036 84),(R (R Z4769 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6118,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1181,(R (R Z4893 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z6354,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2750 56),(R Z7259 u99 99),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨Z2136,Z6494,Z2136,Z2136⟩,⟨(R u124 Z3030 124),(R Z7537 u99 99),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4474,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1492 93),Z5958,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6673,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,(R Z7696 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3473,(R (R Z7740 u64 64) u99 99),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4563,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1529 93),Z6008,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6752,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3730,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1098,(R (R Z4812 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1761,Z6185,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z6992 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z492,(R (R Z4003 u8 8) u72 72),Z492,Z492⟩,⟨(R u84 Z1238 84),Z4981,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1957,(R Z6400 u64 64),Z1957,Z1957⟩,⟨(R u103 Z2832 103),Z7338,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u44 Z585 44),Z4206,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1416,Z5525,Z1416,Z1416⟩,⟨(R u44 Z2197 44),Z6550,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7596 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R Z7771 u99 99),(R u1 Z43 1)⟩,⟨(R u84 Z968 84),Z4691,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1581 93),Z6046,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6805 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z290,Z3800,Z290,Z290⟩,⟨Z1132,(R (R Z4833 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1825,Z6222,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R Z7127 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z512,(R (R Z4027 u8 8) u72 72),Z512,Z512⟩,⟨Z1317,Z5058,Z1317,Z1317⟩,⟨(R u103 Z2012 103),Z6436,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2893,(R (R Z7369 u64 64) u99 99),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4327,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1449 124),Z5608,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2247 44),(R Z6586 u99 99),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7642 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z7803,(R u1 Z91 1)⟩,⟨(R u84 Z1024 84),(R (R Z4751 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1643,Z6082,Z1643,Z1643⟩,⟨(R u49 Z2493 49),Z6844,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3868,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1149,(R (R Z4861 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1857,Z6262,Z1857,Z1857⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7228,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z548,Z4075,Z548,Z548⟩,⟨Z1354,Z5217,Z1354,Z1354⟩,⟨(R u103 Z2058 103),Z6474,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z2986 124),(R Z7511 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z750,Z4402,Z750,Z750⟩,⟨(R u29 Z1474 29),Z5716,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z6624,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3319,(R Z7677 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3647,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),(R (R Z4773 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6875,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z459,(R (R Z3975 u8 8) u72 72),Z459,Z459⟩,⟨Z1193,Z4908,Z1193,Z1193⟩,⟨Z1925,Z6362,Z1925,Z1925⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7271 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u44 Z569 44),Z4142,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨(R u44 Z2152 44),Z6502,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3034 124),Z7542,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4494,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1496 93),Z5968,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6680,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,(R Z7703 u99 99),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39349 ok39349)
