import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s28775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 319523) (lf 7084324427007554584600) (lf 319523) (lf 319523)) (node (lf 516143) (lf 138000521658388) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 101166210285606) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403964941) (lf 8855220867485170778140) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874311) (lf 1130522264866586662) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856946257) (lf 7969885242734605287460) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11812323464) (lf 1080949679992627228) (lf 11812323464) (lf 11812323464)) (node (lf 16308953267) (lf 810743593928343592) (lf 16308953267) (lf 16308953267)) (node (lf 134154915709076) (lf 6125057697579801018376) (lf 134154915709076) (lf 134154915709076)) (node (lf 17248755897) (lf 891820483728162884) (lf 17248755897) (lf 17248755897))) (node (node (lf 118209782210711) (lf 1008905279020490804) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511056563710617616424) (lf 7896071253637961613364) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510338079) (lf 6789077440436839301140) (lf 6510338079) (lf 6510338079)) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682631049378) (lf 8264952076524132401176) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744825) (lf 11007123492) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129453998121) (lf 13153992772) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1206980094170578948) (lf 774708756306296856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6936768500368374268044) (lf 7896107269240841109532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 1130522266074546232) (lf 128106595147973) (lf 128106595147973)) (node (lf 1153054011731837104) (lf 1062946280223637542) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 29138736029701) (lf 1008895937332641822) (lf 29138736029701) (lf 29138736029701)) (node (lf 101716973740197) (lf 1080981565829988392) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 7969822176946659196936) (lf 135804653068439) (lf 135804653068439)) (node (lf 210014640652350) (lf 1153055659521900632) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48929945329673) (lf 963877535526600768) (lf 48929945329673) (lf 48929945329673)) (node (lf 499739) (lf 8855401025763917086774) (lf 499739) (lf 499739)) (node (lf 141302345490649) (lf 1153040261795479572) (lf 141302345490649) (lf 141302345490649)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 8855446045267516456984) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 2056272) (lf 1630403) (lf 1630403)) (node (lf 1126030764565946538) (lf 135255768875116) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 10537246853) (lf 1080947480969109528) (lf 10537246853) (lf 10537246853)) (node (lf 97318524477583) (lf 7379472335485979164702) (lf 97318524477583) (lf 97318524477583)) (node (lf 1605772) (lf 1130538759688732742) (lf 1605772) (lf 1605772)) (node (lf 2007221) (lf 1107986675215024184) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626117) (lf 810742494416699427) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 7379562415175108132908) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272279) (lf 1153040260990173192) (lf 15101272279) (lf 15101272279)) (lf 3326211)) (node (node (lf 972861642219094152) (lf 1080987063388209219) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466523) (lf 1130484879457419272) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 792724803948953622) (lf 1990887) (lf 1990887)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3162487) (lf 9597689991) (lf 9597689991)) (node (lf 10920940896786378440740) (lf 1008892084880736284) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12027736550504384708614) (lf 138000521789476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211051) (lf 1107982276363206692) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433743) (lf 878300893853155356) (lf 1433743) (lf 1433743)) (node (lf 132504104607919) (lf 8855247890182446678046) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761491) (lf 81372987424776) (lf 1761491) (lf 1761491)) (node (lf 17249001717) (lf 1108004267401068632) (lf 17249001717) (lf 17249001717))) (node (node (lf 84023517546404981246148614) (lf 864786796906020910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 7084369475098456277038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 9076536751577721241612) (lf 761939) (lf 761939)) (lf 3211535)) (node (node (lf 103364630364308) (lf 6641539518842936737816) (lf 103364630364308) (lf 103364630364308)) (node (lf 499741) (lf 1130522262853320712) (lf 499741) (lf 499741)) (node (lf 15906709733) (lf 9076770944255903072278) (lf 15906709733) (lf 15906709733)) (lf 3506497)))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 8855211858086892765208) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 137998642053140) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118569510) (lf 12349472824) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13490004101) (lf 3506559) (lf 13490004101) (lf 13490004101)) (node (lf 11068532857727317475340) (lf 7896017197248293535772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 101166882185272) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792662171728) (lf 9002983975657512042532) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3422724115) (lf 783713199668355102) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 900818886352863272) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254343) (lf 1153011673687425032) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153056760913395896) (lf 1044942872669454404) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 7896026205551489900690) (lf 900819985864613942) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 8265042163909842763828) (lf 12416639157) (lf 12416639157)) (node (lf 15101321431) (lf 101165002326036) (lf 15101321431) (lf 15101321431)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 7896026202248525037592) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 1441819) (lf 141300197695665) (lf 141300197695665)) (node (lf 13282128667113555558440) (lf 13288210502) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10537246859) (lf 810731500307120152) (lf 10537246859) (lf 10537246859)) (node (lf 8707709974640019669132) (lf 8855401011470265925660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1130512371275055172) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679219) (lf 8560118003799113007142) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 94568939094056) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 7084333445201925619756) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 882780299124572168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248952545)) (node (node (lf 10330573028832560988180) (lf 963880277192015939) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 8855337980866691924032) (lf 417835) (lf 417835)) (node (lf 17181712600) (lf 101165136543766) (lf 17181712600) (lf 17181712600)) (lf 3506477))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 6641539521041959993372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1459205866317692932) (lf 15570526312) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7584194661) (lf 792724804888477732) (lf 7584194661) (lf 7584194661))) (node (node (lf 25840603750407) (lf 711654507528044572) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971431) (lf 6641611579735509680158) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 138004279394384) (lf 16040648847) (lf 16040648847)) (node (lf 7986896951) (lf 1044942877501489220) (lf 7986896951) (lf 7986896951))) (node (node (lf 6641530511650192507012) (lf 878307491996762156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 7896107278036934131756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 6051171644292049518604) (lf 15101272279) (lf 15101272279)) (lf 3482023)) (node (node (lf 972878684850651272) (lf 6346382606463792283672) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056347) (lf 738675560167014408) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 828759098526203926) (lf 1925315) (lf 1925315)) (lf 3277113))) (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 3020251147) (lf 6715389547731715719196) (lf 3020251147) (lf 3020251147)) (node (lf 127008023060679) (lf 1130522264732368932) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927727) (lf 7969822192339821985828) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 878307490923020316) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686381) (lf 8855256897381701435422) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 82472499068936) (lf 14430134419) (lf 14430134419)) (node (lf 17249001657) (lf 1108013063494090856) (lf 17249001657) (lf 17249001657))) (node (node (lf 118207768879251) (lf 1008901984982138926) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 8855256906177794457646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 11812323342) (lf 1827027) (lf 1827027)) (lf 3277077)) (node (node (lf 10551816850382935736334) (lf 7895918115857467949080) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 1098963530357309448) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 101166076067876) (lf 16443613413) (lf 16443613413)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 7379481339386699038744) (lf 29140078370853) (lf 29140078370853)) (node (lf 864796144030826654) (lf 16845553686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257831) (lf 15973351534) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 702645107102547992) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 7379517370382741323804) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745221) (lf 138004279984232) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192107185) (lf 1153049058962374692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 819744752982736926) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 963870381587218472) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 1153012773199069192) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 972886377069412422) (lf 2056435) (lf 2056435))) (node (node (lf 1253401) (lf 1008906378532012067) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 8855446060660679245876) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 6789140490831622602772) (lf 14967038111) (lf 14967038111)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546759) (lf 7896071238244798824472) (lf 30239321546759) (lf 30239321546759)) (node (lf 1153027620231151792) (lf 16845832248) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175145189) (lf 14496235600) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537246859) (lf 864774695835664408) (lf 10537246859) (lf 10537246859)) (node (lf 61026049810471) (lf 864777994169024542) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258756) (lf 1044942876092203076) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7852679221) (lf 1153049059096592422) (lf 7852679221) (lf 7852679221))) (node (node (lf 10537312403) (lf 100066497314856) (lf 10537312403) (lf 10537312403)) (node (lf 9002839869819446395028) (lf 7084360466799689891884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 891787498379329544) (lf 53332287348809) (lf 53332287348809)) (lf 3162371)) (node (node (lf 101715094462613) (lf 1008916280780783688) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 8265105225299742343240) (lf 1548459) (lf 1548459)) (node (lf 942147) (lf 6125057705276382412822) (lf 942147) (lf 942147)) (lf 3506479))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 7895918118056491204636) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646789) (lf 16846323828) (lf 1646789) (lf 1646789)) (node (lf 132507057873069) (lf 8560036937906308562980) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480971) (lf 774704900767768604) (lf 10671480971) (lf 10671480971)) (node (lf 8781442908838841073806) (lf 7895990176750040891422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15973728398) (lf 1044953871208480856) (lf 15973728398) (lf 15973728398)) (node (lf 13798700558169410289718) (lf 1107994371796418630) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650343447) (lf 963864884029186092) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730988573316399126) (lf 8855401020266358947884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843417) (lf 11812306956) (lf 1843417) (lf 1843417)) (lf 3211529)) (node (node (lf 1302683) (lf 7084252369413516525592) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 828747552714588168) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 1044931880640380950) (lf 1876069) (lf 1876069)) (lf 3473723))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 8264916049926136627228) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 1130538757407031332) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194343) (lf 1153022670682914852) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722761) (lf 963859940924637212) (lf 9597722761) (lf 9597722761)) (node (lf 3691421747) (lf 8855301933377975222302) (lf 3691421747) (lf 3691421747)) (node (lf 14161584277) (lf 1153003977105915912) (lf 14161584277) (lf 14161584277)) (node (lf 17248985321) (lf 140753327489132) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615582834823) (lf 819754092724666420) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 8855301942174068244526) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 6789140487533087719438) (lf 1728667) (lf 1728667)) (lf 3408153)) (node (node (lf 86441664369572064459407374) (lf 810731499300388888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 16845488142) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 118758262374436) (lf 16443547813) (lf 16443547813)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 6715425574329711493144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1130511268676403222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781927) (lf 127555697705016) (lf 16577781927) (lf 16577781927))) (node (node (lf 765696608578928779) (lf 711652308504789016) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 130304007577765) (lf 7379562406379015110684) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 17181311131) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057856689) (lf 882802295128490022) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 29138736029715) (lf 900806791724818462) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987297813) (lf 963880277192015912) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 96766150705160) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 208914994659388) (lf 1153040265150922822) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 31337759301641) (lf 900825483422752832) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 7896107283534492270646) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348696) (lf 792724803814735892) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 8265042148516679974936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 13288128539) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 130856380121176) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 963853888912908312) (lf 11611119757) (lf 11611119757)) (node (lf 11142328850567594852390) (lf 1080950779504033822) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296242312) (lf 1130522267014070342) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443662517) (lf 1044936280431722552) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537345173) (lf 123156241842216) (lf 10537345173) (lf 10537345173)) (node (lf 31339772796967) (lf 8855247897879028072492) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054346977352) (lf 972852292208951304) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3227907)) (node (node (lf 101715094446217) (lf 1080981569252753494) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 16845766683) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 7969732112650693017622) (lf 1990885) (lf 1990885)) (lf 3391797))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 810733698323644444) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 2097403) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 972874287541846052) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222791) (lf 783712101566103580) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783085) (lf 7084360459103108497438) (lf 106114751783085) (lf 106114751783085)) (node (lf 184724396580936) (lf 140754334449752) (lf 184724396580936) (lf 184724396580936)) (node (lf 16577781943) (lf 129754184122448) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836371475) (lf 1080958479508570156) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 7379508373079091216430) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 7231862344203410636812) (lf 15101272265) (lf 15101272265)) (lf 3195149)) (node (node (lf 10478164998020038606868) (lf 8855139800492854706200) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 891797947497889800) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 140749300744214) (lf 7852630117) (lf 7852630117)) (lf 3375425))) (node (node (node (lf 9740205143286557491204) (lf 3473789) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 7084333436405832597532) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 138000521805862) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 8781532974780047196196) (lf 16040911023) (lf 16040911023))) (node (node (lf 96766553849992) (lf 1008892084880957468) (lf 96766553849992) (lf 96766553849992)) (node (lf 12282405043) (lf 8265105202209998159902) (lf 12282405043) (lf 12282405043)) (node (lf 134154915823812) (lf 101164197019656) (lf 134154915823812) (lf 134154915823812)) (node (lf 16443580601) (lf 140749837041720) (lf 16443580601) (lf 16443580601))) (node (node (lf 118208171532435) (lf 900827139937992756) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542185) (lf 8855446057362144362542) (lf 35737953542185) (lf 35737953542185)) (node (lf 761885) (lf 8560027918612425900046) (lf 761885) (lf 761885)) (lf 3440925)) (node (node (lf 999903581552459918) (lf 1008889885857480728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 10403086356) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 134151425392676) (lf 7986815079) (lf 7986815079)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 352291) (lf 7379472332187444281368) (lf 352291) (lf 352291)) (node (lf 516127) (lf 1130504671472320532) (lf 516127) (lf 516127)) (node (lf 7986798663) (lf 127554489745446) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268778631) (lf 3408255) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 6715425576528734748700) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1044926383417786406) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856913489) (lf 8560181053094384680996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11812307080) (lf 1080971123422527516) (lf 11812307080) (lf 11812307080)) (node (lf 16308920467) (lf 864786790262095912) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 792723703497785352) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 7969885260326791331908) (lf 15638143161) (lf 15638143161))) (node (node (lf 118209782145159) (lf 1080962877555081268) (lf 118209782145159) (lf 118209782145159)) (node (lf 11511025036863824265240) (lf 8265006135112823734324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778327) (lf 7969669061156398088212) (lf 778327) (lf 778327)) (lf 3408159))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 8855247886883911794712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 16845668388) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282160193960349040712) (lf 118760409858116) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1206988890263601156) (lf 783715955561054232) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8707709976289488486564) (lf 8265042150715703230492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 1044936279022436408) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011731804336) (lf 1098975077242667046) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 29139004465157) (lf 1008893184392585246) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 1080987063388209192) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 8560117987306438590472) (lf 135804116066455) (lf 135804116066455)) (lf 210014640521278)) (node (node (lf 48932092846101) (lf 1008911876090232867) (lf 48932092846101) (lf 48932092846101)) (node (lf 516147) (lf 8855446061760190873654) (lf 516147) (lf 516147)) (node (lf 15101313240) (lf 90170020102166) (lf 15101313240) (lf 15101313240)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652258) (lf 711654505716105244) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 14496235547) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 17181802604) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 1080953530968047640) (lf 11611119757) (lf 11611119757)) (node (lf 131403519221927) (lf 7895981169550786134046) (lf 131403519221927) (lf 131403519221927)) (node (lf 15839297676) (lf 118757658394704) (lf 15839297676) (lf 15839297676)) (node (lf 16443547829) (lf 140749837828152) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537312389) (lf 810742501865848876) (lf 10537312389) (lf 10537312389)) (node (lf 65424633258007) (lf 7896071249239915102252) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384969) (lf 1153049057083326472) (lf 14564384969) (lf 14564384969)) (lf 3375365)) (node (node (lf 972878684850667668) (lf 1080987068958376032) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056371) (lf 698140414741495816) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 6789149499130388987926) (lf 1892547) (lf 1892547)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 10920940888539839889416) (lf 1080949679992406044) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14430052551) (lf 828752501791981604) (lf 14430052551) (lf 14430052551)) (node (lf 62129856897071) (lf 140749300858916) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96217938911371) (lf 819744752848519196) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686383) (lf 7379517371482252951582) (lf 16174686383) (lf 16174686383)) (node (lf 1990867) (lf 6789068426640514777096) (lf 1990867) (lf 1990867)) (node (lf 16577896681) (lf 140751985311832) (lf 16577896681) (lf 16577896681))) (node (node (lf 84023517546408279781031942) (lf 878307492130979886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 7379517380278345973806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 1153011673955860492) (lf 761883) (lf 761883)) (lf 3244303)) (node (node (lf 103364630364300) (lf 6715326495137909162008) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953559221) (lf 1044920334828765192) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 1153040261929697302) (lf 16443580645) (lf 16443580645)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 6641611576436974796824) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 1130537656821645332) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1441872) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 8264952078723155656732) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 138001058758712) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657386792527921232) (lf 1153040262869221412) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3422740499) (lf 783715955963707422) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864371) (lf 963869282075574312) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 792724803009429512) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019664322756792) (lf 140750642348100) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7896026202252887867526) (lf 900827140072210486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 8855337974269622157364) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 118757188632596) (lf 1843423) (lf 1843423)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 8264961083723387158552) (lf 30239724216359) (lf 30239724216359)) (node (lf 869299194305118384) (lf 1441947) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13282160193960348811304) (lf 118760544075846) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11610988683) (lf 819744752580083736) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 8855446047466539712540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502109321) (lf 138001863278660) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986896947) (lf 1153022670817132582) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516071190675) (lf 95660598951971) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7379481350381815316524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 7969876220142187741192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248952513)) (node (node (lf 10330573028832560988168) (lf 963880284506996808) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11584834534455200006170) (lf 8265105220901695832128) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 942181) (lf 118757322850326) (lf 942181) (lf 942181)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 6715326497336932417564) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 16846225512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584194605) (lf 6789149506826970382372) (lf 7584194605) (lf 7584194605))) (node (node (lf 1215988393071165446) (lf 878288799225069596) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 131403384938639) (lf 6715398556030482104350) (lf 131403384938639) (lf 131403384938639)) (node (lf 15973728454) (lf 138004682096720) (lf 15973728454) (lf 15973728454)) (node (lf 7986798679) (lf 140750643134532) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 900814488306286627) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 8265042159511796252716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 6051198665889813790732) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 237595) (lf 6420169582758764707864) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 1130493675550572552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 891809493309505558) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 7181017131) (lf 7084324429206577840156) (lf 7181017131) (lf 7181017131)) (node (lf 118210990497927) (lf 1044925283906158628) (lf 118210990497927) (lf 118210990497927)) (node (lf 13503521126143666995246) (lf 8560118002699601379364) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480967) (lf 900809546141335580) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 7379562407478526738462) (lf 16174817457) (lf 16174817457)) (node (lf 16309182611) (lf 6124994647185017716744) (lf 16309182611) (lf 16309182611)) (node (lf 16577798361) (lf 140753059053672) (lf 16577798361) (lf 16577798361))) (node (node (lf 87421443301511) (lf 1008901980485607470) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 7379562416274619760686) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 17181032462) (lf 2056415) (lf 2056415)) (lf 3162391)) (node (node (lf 10551960965571011592206) (lf 8264852997332330070040) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 1107970729612066824) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 7895990173451506008088) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 738675561106538518) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 2097328) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 734172511369134104) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 7896026204447548293148) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 138005085290612) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303419363561) (lf 1153052357497307172) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 819741998096760862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1008906378532012072) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 828759097586679816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 1044943972181082182) (lf 2056427) (lf 2056427))) (node (node (lf 13745439023113) (lf 1008906383028650038) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 7379562420672666271798) (lf 12953526453) (lf 12953526453)) (node (lf 1826975) (lf 7231862348601457147924) (lf 1826975) (lf 1826975)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 56628003266567) (lf 8265006119719660945432) (lf 56628003266567) (lf 56628003266567)) (node (lf 1153027620231119024) (lf 13153894427) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16175145161) (lf 15570108496) (lf 16175145161) (lf 16175145161))) (node (node (lf 10537246853) (lf 878307490654584856) (lf 10537246853) (lf 10537246853)) (node (lf 61026049810447) (lf 900806791724859422) (lf 61026049810447) (lf 61026049810447)) (node (lf 972888033719779464) (lf 1130531062973005892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852564533) (lf 891813893100847160) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147925139) (lf 105564055535656) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 7379508371979579588652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 7969885227341442498568) (lf 53332287348761) (lf 53332287348761)) (lf 3187075)) (node (node (lf 119307280507029) (lf 1080973869248479267) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 8855401035659521736776) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 792723704437309462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162419))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 8264852999531353325596) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495621) (lf 16510050422) (lf 13490495621) (lf 13490495621)) (node (lf 15906726061) (lf 1153012775078117412) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222795) (lf 774708756574732316) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 8264925058224903012382) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783495310) (lf 1130531064315183192) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577880279) (lf 140750777352262) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836387863) (lf 1008900880973791267) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 8855446056262632734764) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777865) (lf 17181016076) (lf 1777865) (lf 1777865)) (lf 3293449)) (node (node (lf 1269907) (lf 7379400274593406222360) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 1130504670667014152) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 1071953478404653078) (lf 7852597349) (lf 7852597349)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 8855211860285916020764) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 140748495478820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192058031) (lf 7305793448880598712356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879440525) (lf 963856087936163868) (lf 11879440525) (lf 11879440525)) (node (lf 3557187603) (lf 7896107270340352737310) (lf 3557187603) (lf 3557187603)) (node (lf 16443449541) (lf 90169080578056) (lf 16443449541) (lf 16443449541)) (node (lf 17248985305) (lf 1099009162774216814) (lf 17248985305) (lf 17248985305))) (node (node (lf 118207768879239) (lf 864790095440904244) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558569) (lf 7896107279136445759534) (lf 35737953558569) (lf 35737953558569)) (node (lf 137453853360282) (lf 7231862345302922264590) (lf 137453853360282) (lf 137453853360282)) (lf 3424537)) (node (node (lf 855771350710796430) (lf 819738698689347608) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 738675560569667598) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 7084360455804573614104) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 1130522263792844822) (lf 175926223028284) (lf 175926223028284)) (node (lf 15503777959) (lf 129754720993336) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 89620398538776) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 7896071240443822080028) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874249) (lf 17181925552) (lf 57729796874249) (lf 57729796874249)) (node (lf 141303419347121) (lf 891809494383247398) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 29139004465171) (lf 900806791725080606) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 1008916274136809512) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 972874285662797832) (lf 135804250415303) (lf 135804250415303)) (node (lf 208914457788476) (lf 1044953867785797712) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 48929945346057) (lf 900827140743299136) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 8265042165009354391606) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 828759098391986196) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 8855337958876459368472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 13288824902) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 134154915053656) (lf 7449960523) (lf 7449960523))) (node (node (lf 1286285) (lf 1008889885857439768) (lf 1286285) (lf 1286285)) (node (lf 11142328842320922066958) (lf 6641602572536254922782) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1486246156182241290) (lf 1044943975603830854) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16443662517) (lf 1062950678941237304) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190661) (lf 123151745310760) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 7084369473998944649260) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346977304) (lf 1044909887320621064) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3260675)) (node (node (lf 119307280490633) (lf 1080981571400237142) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564827) (lf 138004682096667) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 8560027923010472411158) (lf 1876163) (lf 1876163)) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 57727112224777) (lf 864776894657396764) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 747687700647411739) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676909) (lf 1044931881579905060) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171591) (lf 878297595318222876) (lf 1171591) (lf 1171591)) (node (lf 11879702701) (lf 7379508364282998194206) (lf 11879702701) (lf 11879702701)) (node (lf 184725470322760) (lf 1108013062084804712) (lf 184725470322760) (lf 184725470322760)) (node (lf 16577650871) (lf 130853695766608) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650327047) (lf 810743593928343587) (lf 30238650327047) (lf 30238650327047)) (node (lf 100617327796375) (lf 7896017207143898185774) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 7305649320498383061004) (lf 15101272217) (lf 15101272217)) (lf 3244301)) (node (node (lf 10478164998020038606860) (lf 711652306692849688) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499765) (lf 85221278613512) (lf 499765) (lf 499765)) (node (lf 7852564549) (lf 7969822184643240591382) (lf 7852564549) (lf 7852564549)) (lf 3408193))) (node (node (node (lf 9740205152082650513412) (lf 3506557) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 7379481341585722294300) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 828753601303609382) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080995317913796782) (lf 9002893903664964468772) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9530605704) (lf 1008913529384468508) (lf 9530605704) (lf 9530605704)) (node (lf 12148170899) (lf 8855401012569777553438) (lf 12148170899) (lf 12148170899)) (node (lf 118761350267028) (lf 118756383326216) (lf 118761350267028) (lf 118761350267028)) (node (lf 16443449529) (lf 1153049060304551992) (lf 16443449529) (lf 16443449529))) (node (node (lf 118209782145171) (lf 963869282075697204) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 7084369478396991160372) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 828759097989333006) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 8191210140077751713934) (lf 6420241640352802766872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 16845537300) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 135250937036836) (lf 7047274567) (lf 7047274567)) (lf 3457353))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 417827) (lf 7895981166252251250712) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 1130511268542185492) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 130853024677926) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004103) (lf 3441023) (lf 13490004103) (lf 13490004103)) (node (lf 11068316684945203691532) (lf 7084360458003596869660) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 1130534359494672422) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722695761) (lf 1153030367264423972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 89620801191966) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1008901980485435432) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 6789140484234552836104) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153056760913527000) (lf 8560181070686570725444) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 6715326495144419672198) (lf 864791194952532022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 8855301945472603127860) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054815) (lf 90169885884436) (lf 6376054815) (lf 6376054815)) (lf 3440927))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 7084369463003828371480) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197728441) (lf 11141341222) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282160193960349040680) (lf 127556503011396) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1206988891270258698) (lf 810731499300347928) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8707655931444491223180) (lf 8855337961075482624028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 1130537659237564472) (lf 128107668906183) (lf 128107668906183)) (node (lf 1153054011597586608) (lf 1107982276497424422) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10182728842672787832836) (lf 1080953531370700830) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973625493) (lf 6641611587432091074604) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1153022668803866632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014103650366)) (node (node (lf 48932092846089) (lf 1008911876090257472) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 7896107289032050409536) (lf 516139) (lf 516139)) (node (lf 140752589668568) (lf 91269531746326) (lf 140752589668568) (lf 140752589668568)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 6346391615862070296604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 14496784472) (lf 1613893) (lf 1613893)) (node (lf 7584194667) (lf 17181818990) (lf 7584194667) (lf 7584194667))) (node (node (lf 1171471) (lf 1080947480969371672) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 8264916051025648255006) (lf 131404458762415) (lf 131404458762415)) (node (lf 1933452) (lf 138003205521488) (lf 1933452) (lf 1933452)) (node (lf 2023543) (lf 107763951337540) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 819749701120606252) (lf 12147990677) (lf 12147990677)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777879) (lf 1153052355618258952) (lf 1777879) (lf 1777879)) (lf 3416479)) (node (node (lf 7969822186296669536392) (lf 5829873772398985314328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1400987) (lf 10402988040) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 7305658333195195957270) (lf 1892515) (lf 1892515)) (lf 3178809))) (node (node (node (lf 11208302727) (lf 3277175) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 1130504672546062372) (lf 15503794375) (lf 15503794375)) (node (lf 7584210991) (lf 7231952429390097743908) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671480971) (lf 819740898585133084) (lf 10671480971) (lf 10671480971)) (node (lf 12953460909) (lf 7896026205547059920926) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 7969660047360073564168) (lf 1728659) (lf 1728659)) (node (lf 17249001705) (lf 1062977067220303976) (lf 17249001705) (lf 17249001705))) (node (node (lf 87421443301523) (lf 963865988708352046) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 7896026214343152943150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 792716007318929422) (lf 778267) (lf 778267)) (lf 3326223)) (node (node (lf 846763051944411276) (lf 7084261376612771282968) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 1130531058946473992) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 91270471270436) (lf 15638241477) (lf 15638241477)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 6715398552731947221016) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 10066550806) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 15570698344) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490135177) (lf 10939293736) (lf 13490135177) (lf 13490135177)) (node (lf 11068532865973856010252) (lf 8855247889082935050268) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 16845766736) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192107241) (lf 8781695104366632828964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 810737553727979550) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 1008905279020367912) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 6789149491433807593480) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760108089528) (lf 8560262135479863541828) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 7896026205551489900678) (lf 963870386754863158) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526455) (lf 8265105214304626065460) (lf 12953526455) (lf 12953526455)) (node (lf 15101321375) (lf 17181081620) (lf 15101321375) (lf 15101321375)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 25841275035655) (lf 8855256894083166552088) (lf 25841275035655) (lf 25841275035655)) (node (lf 9445602264933595545776) (lf 2056368) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175145191) (lf 127556637229126) (lf 16175145191) (lf 16175145191))) (node (node (lf 1155211) (lf 819738699561877528) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 783713199668396062) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 972885282054144068) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056519836713138) (lf 140748629082150) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876947) (lf 95668450738216) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759972) (lf 7895990184446622285868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 8560172030501967134728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248821441)) (node (node (lf 10330573028832560971784) (lf 1008916274136809507) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564861) (lf 8855401031261475225664) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 127553416003606) (lf 827459) (lf 827459)) (lf 3408175))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 7084261378811794538524) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 15838961772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693613) (lf 7231871364596804927524) (lf 7315693613) (lf 7315693613))) (node (node (lf 1215997189164187654) (lf 89620666974236) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7010555477762724118670) (lf 7084333437505344225310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14899789966) (lf 138005219033168) (lf 14899789966) (lf 14899789966)) (node (lf 7986798647) (lf 972886382975057990) (lf 7986798647) (lf 7986798647))) (node (node (lf 17044108140563) (lf 900827139401121836) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104703966975552176150) (lf 8855337969871575646252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441666201) (lf 6051207673089068548108) (lf 119311441666201) (lf 119311441666201)) (lf 3547567)) (node (node (lf 253979) (lf 6641530511643681980440) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 747682759421771784) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 96767090229270) (lf 1990819) (lf 1990819)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 7181033515) (lf 7379472334386467536924) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 1130534359360454692) (lf 15503909063) (lf 15503909063)) (node (lf 16175194347) (lf 8707691955289546227748) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 900805692213452828) (lf 11745222791) (lf 11745222791)) (node (lf 1080969475564880044) (lf 7896071241543333707806) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564352197) (lf 6789077433839769534472) (lf 14564352197) (lf 14564352197)) (node (lf 16577798329) (lf 1071986465498316908) (lf 16577798329) (lf 16577798329))) (node (node (lf 100615985504407) (lf 1080959579020197934) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 7896071250339426730030) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 6125057700878335901710) (lf 1826971) (lf 1826971)) (lf 3277079)) (node (node (lf 10551960982613777399830) (lf 8855148807692109463576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 140747891343368) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 108862657576996) (lf 15906676901) (lf 15906676901)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 8264925054926368129048) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 1130493676490096662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 12348686392) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 702645109250031640) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125925) (lf 8264961085922410414108) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 138005219508342) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192074417) (lf 1153055656032239652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 864777994370547742) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 963875879145439272) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 882802293115224072) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 208914994790492) (lf 140750776565830) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 31337759301653) (lf 1008906378532118582) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 8265006136212335362102) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 8560027921910960783380) (lf 1843297) (lf 1843297)) (lf 3227943))) (node (node (node (lf 78582687194285503361908741) (lf 3514795) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88859811120685952419553314) (lf 8855301930079440338968) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620096901296) (lf 13154607172) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1080992019110461640) (lf 2097232) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988677) (lf 900803493190197272) (lf 11610988677) (lf 11610988677)) (node (lf 61026049777679) (lf 963857187447570462) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 138001997496390) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1675403390463279156) (lf 101166881570872) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 86321931657349) (lf 109955995164712) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 7896017206044386557996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106505241) (lf 8560181037701221892104) (lf 48934106505241) (lf 48934106505241)) (lf 3195139)) (node (node (lf 101715094462601) (lf 1008923970718318659) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056381) (lf 8855446071655795523656) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 6789140491931134230550) (lf 1892581) (lf 1892581)) (lf 3277107))) (node (node (node (lf 1543626759) (lf 3375473) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241161) (lf 8855148809891132719132) (lf 57727112241161) (lf 57727112241161)) (node (lf 1876165) (lf 16846340214) (lf 1876165) (lf 1876165)) (node (lf 16175177957) (lf 828759099465728036) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171595) (lf 878296495806578716) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715618958) (lf 8855220868584682405918) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 1130537661385048152) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880247) (lf 118759067680848) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447000599) (lf 1008900885470511148) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 6715425586424339398702) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 6125057699778824273932) (lf 14564270233) (lf 14564270233)) (lf 3326217)) (node (node (lf 1269899) (lf 7895909108658213191704) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 882790748243132424) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 1098975076168925206) (lf 7047258181) (lf 7047258181)) (lf 3522875))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 6641611578635998052380) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 140754334023716) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 7969876235535350530084) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879440521) (lf 1008892084880695324) (lf 11879440521) (lf 11879440521)) (node (lf 7717953587) (lf 8265042151815214858270) (lf 7717953587) (lf 7717953587)) (node (lf 14564237461) (lf 91268592222216) (lf 14564237461) (lf 14564237461)) (node (lf 17248985273) (lf 140753461706862) (lf 17248985273) (lf 17248985273))) (node (node (lf 118209782161559) (lf 900818892459933748) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 8265042160611307880494) (lf 35737953558553) (lf 35737953558553)) (node (lf 794717) (lf 7305649321597894688782) (lf 794717) (lf 794717)) (lf 3375389)) (node (node (lf 999886538786652302) (lf 864774695634141208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 1044920335231418382) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455)) (lf 3260743)))) (node (node (node (node (lf 1204363) (lf 3293529) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 7379508360984463310872) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028280) (lf 1044920335768289302) (lf 175926223028280) (lf 175926223028280)) (node (lf 9076870068535266164902) (lf 17181376568) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957888523) (lf 83567380332568) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884133) (lf 8265006121918684200988) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 1130511270958104632) (lf 57730333745161) (lf 57730333745161)) (node (lf 141303419314353) (lf 972874287676063782) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15944596496389) (lf 900827138461597726) (lf 15944596496389) (lf 15944596496389)) (node (lf 93091568025198314593337380) (lf 1080973869248479272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1044931879700856840) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711431637323710524) (lf 140751984590928) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 48932092846103) (lf 963875879145439267) (lf 48932092846103) (lf 48932092846103)) (node (lf 499763) (lf 8855337975369133785142) (lf 499763) (lf 499763)) (node (lf 1585320401457315920) (lf 1044931880506163220) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408169))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 8265105198911463276568) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 16845946950) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 17181638744) (lf 16040960235) (lf 16040960235))) (node (node (lf 1417357) (lf 1008895936929988632) (lf 1417357) (lf 1417357)) (node (lf 11142328850567594852366) (lf 6715389548831227346974) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906414733) (lf 1130531063107223622) (lf 15906414733) (lf 15906414733)) (node (lf 2007269) (lf 1071957878195994680) (lf 2007269) (lf 2007269))) (node (node (lf 10268876933) (lf 131952334995496) (lf 10268876933) (lf 10268876933)) (node (lf 65424767508519) (lf 7896026213243641315372) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549287205854838808) (lf 140746615816200) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3285391)) (node (node (lf 119309428007049) (lf 1080987063388209187) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056383) (lf 138005219033115) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 8781388851895389683734) (lf 1876131) (lf 1876131)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3178869) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 900805692213231644) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736542807803314182) (lf 747687708499165220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080994218402152620) (lf 1062946280089419812) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745353871) (lf 810737553593761820) (lf 11745353871) (lf 11745353871)) (node (lf 132503030849709) (lf 7896017198347805163550) (lf 132503030849709) (lf 132503030849709)) (node (lf 184725470445649) (lf 1071986461069115419) (lf 184725470445649) (lf 184725470445649)) (node (lf 135805995245751) (lf 17181311056) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371463) (lf 810743601377476654) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968320663) (lf 8264952088618760306734) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 7969732107153134878732) (lf 14564270233) (lf 14564270233)) (lf 3326221)) (node (node (lf 85837127663780156267462668) (lf 6346391613663047041048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 137997836746760) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 140747555340310) (lf 7852564517) (lf 7852564517)) (lf 3440961))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 7895990175650529263644) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 1130504672680280102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 9076680879959936892964) (lf 1974385) (lf 1974385))) (node (node (lf 96766553849992) (lf 1080949679992365084) (lf 96766553849992) (lf 96766553849992)) (node (lf 16308936883) (lf 8855446048566051340318) (lf 16308936883) (lf 16308936883)) (node (lf 134154915823764) (lf 127552476479496) (lf 134154915823764) (lf 134154915823764)) (node (lf 17248887001) (lf 1153051259327840312) (lf 17248887001) (lf 17248887001))) (node (node (lf 100615985488007) (lf 1008905279020367907) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339638497305) (lf 8264961099116549947444) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338135) (lf 140749300678670) (lf 6510338135) (lf 6510338135)) (lf 3490077)) (node (node (lf 1335331) (lf 6641602569237720039448) (lf 1335331) (lf 1335331)) (node (lf 516151) (lf 1130493676355878932) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 17181212708) (lf 7047274535) (lf 7047274535)) (lf 3195211))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 8264916047727113371672) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 1130512368053829652) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 17181229094) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778629) (lf 3473791) (lf 10268778629) (lf 10268778629)) (node (lf 11068532865973856059428) (lf 7379508363183486566428) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166964745) (lf 1130538757541249062) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792662171752) (lf 8560262117887677497380) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 774708756708950046) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 864790088797028392) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587159) (lf 8560027915313891016712) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153056760913526968) (lf 972885277557784644) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 7895918115861830975622) (lf 864791188510081078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 7896107282434980642868) (lf 101717107974297) (lf 101717107974297)) (node (lf 778271) (lf 11812372500) (lf 778271) (lf 778271)) (lf 3473695))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 7379517368183718068248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 16845684774) (lf 141300197728433) (lf 141300197728433)) (node (lf 108807456308923179341512744) (lf 17181474884) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1206988891270258692) (lf 810737553325326360) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8707709976289488486540) (lf 8265105201110486532124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 891820488761327684) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986913395) (lf 140749300875302) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182836929063844724740) (lf 1080971123556745246) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 6715398563727063498796) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 7305793433487435923464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1720439936224313406)) (node (node (lf 10330428896601853558792) (lf 1080969474624847936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516123) (lf 8265042170506912530496) (lf 516123) (lf 516123)) (node (lf 17181712606) (lf 11812388886) (lf 17181712606) (lf 17181712606)) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 6420178592157042720796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1459221259681833026) (lf 16846094424) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315742765) (lf 17181884534) (lf 7315742765) (lf 7315742765))) (node (node (lf 25840603750411) (lf 734173611149213724) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221903) (lf 8855211861385427648542) (lf 131403519221903) (lf 131403519221903)) (node (lf 15839297676) (lf 127553751547984) (lf 15839297676) (lf 15839297676)) (node (lf 7986896983) (lf 972885283463430212) (lf 7986896983) (lf 7986896983))) (node (node (lf 12147925125) (lf 864785690750451747) (lf 12147925125) (lf 12147925125)) (node (lf 93694038668630720082395158) (lf 8855301941074556616748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384921) (lf 1153055654153191432) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 972878684850667656) (lf 702645107438092312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056363) (lf 16845438984) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 747680006884605974) (lf 1990891) (lf 1990891)) (lf 3211577))) (node (node (node (lf 13355786375) (lf 3309943) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 6641602571436743295004) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 1130512369127571492) (lf 13490512007) (lf 13490512007)) (node (lf 7449960495) (lf 7305739405685070168100) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 864776894858919964) (lf 11745222795) (lf 11745222795)) (node (lf 132504104607917) (lf 8264961087021922041886) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309215443) (lf 1153002877594271752) (lf 16309215443) (lf 16309215443)) (node (lf 17249001689) (lf 1071984266475061352) (lf 17249001689) (lf 17249001689))) (node (node (lf 100615582834835) (lf 1008901980485435427) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955020955674) (lf 90169483231246) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3178773)) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 1071941932593037320) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 11812503588) (lf 15638241445) (lf 15638241445)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 7084333434206809341976) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 10403102742) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 15839133804) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 100066497421366) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 7084369465202851627036) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 138003206242392) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363565) (lf 9076843009546522525732) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 900819985864507432) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 8560036922513145774088) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153055660596461752) (lf 1153040265016705092) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 7896026205551422750854) (lf 963877534855512118) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 8855401024664405458996) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 792723704303091732) (lf 1827031) (lf 1827031)) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 56628003282983) (lf 7379562404179991855128) (lf 56628003282983) (lf 56628003282983)) (node (lf 1153027620231151800) (lf 12349300792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404873) (lf 17181491270) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049483) (lf 864774695634100248) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 810734797835272222) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 1130522266879852612) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007157) (lf 1153040263003439142) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 98966985670696) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 8264925065921484406828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1153029265873731592) (lf 1777753) (lf 1777753)) (lf 141303352131776)) (node (node (lf 84122774184073) (lf 1008916274136809539) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 8855446067257749012544) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 17181098006) (lf 843843) (lf 843843)) (lf 3457327))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 7379409283991684235292) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459221259480481796) (lf 15973179502) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177963) (lf 7969741127546529169444) (lf 16175177963) (lf 16175177963))) (node (node (lf 1215997190170861574) (lf 107212853018652) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8781505959783715651750) (lf 7379481342685233922078) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15973531790) (lf 17181925456) (lf 15973531790) (lf 15973531790)) (node (lf 7986667575) (lf 1044943977013116998) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830433718291) (lf 963864884028997667) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407757334) (lf 8265105209906579554348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 90169349013516) (lf 14564384921) (lf 14564384921)) (lf 3178761)) (node (node (lf 1286299) (lf 6715317487938654404632) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 138000521560072) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 972874286602321942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 7895981168451274506268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430036103) (lf 1130537657895387172) (lf 14430036103) (lf 14430036103)) (node (lf 132507192090799) (lf 9076626836764408348708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745353871) (lf 900827138327379996) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 7969669054559328321544) (lf 16443400389) (lf 16443400389)) (node (lf 16577667257) (lf 1099008063262589036) (lf 16577667257) (lf 16577667257))) (node (node (lf 118208171548823) (lf 819754099167117364) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 8265006131814288850990) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 792723703900438542) (lf 2056403) (lf 2056403)) (lf 3326231)) (node (node (lf 10551960982613777399822) (lf 783709901133512728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 140754333794312) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 11006509092) (lf 16443547845) (lf 16443547845)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 8855220865286147522584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 138000521674774) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781959) (lf 118759604551736) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 878287699444989976) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 8855256896282189807644) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333810761) (lf 17181311003) (lf 57730333810761) (lf 57730333810761)) (node (lf 141303419363505) (lf 828759099599945766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 15944596496403) (lf 878307491057238046) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 1008911876090232872) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 891809492369981448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208914994790460) (lf 8560262136579375169606) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945346069) (lf 1080963977066709046) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 8855301946572114755638) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738600517712) (lf 9076536755975767752724) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260711))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 7896107267041817853976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 16845930564) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 127557845188696) (lf 1925227) (lf 1925227))) (node (node (lf 1155205) (lf 900827138058944536) (lf 1155205) (lf 1155205)) (node (lf 11142112669538808283150) (lf 1008893184392364062) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044953874296258696) (lf 972886381565771846) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007283) (lf 972878686393663544) (lf 2007283) (lf 2007283))) (node (node (lf 99516339658901) (lf 123151745089571) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 8264952087519248678956) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 1153030365385375752) (lf 53332287234073) (lf 53332287234073)) (lf 3219847)) (node (node (lf 119307280507017) (lf 1080981565829988387) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564851) (lf 8855446079352376918102) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 7231862349700968775702) (lf 1925349) (lf 1925349)) (lf 3375413))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 783712100156768284) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613957) (lf 2097307) (lf 1613957) (lf 1613957)) (node (lf 132507057823917) (lf 891809494249029668) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 783715955829489692) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 6715425577628246376478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890756680) (lf 1130538760896692312) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16577781975) (lf 127555160834128) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650327059) (lf 1008900880973979692) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 7084360467899201519662) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777817) (lf 6789140486433576091660) (lf 1777817) (lf 1777817)) (lf 3178765)) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1130511267736879112) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1107982275423682582) (lf 7047258149) (lf 7047258149)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 96768163627035) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943791) (lf 8560172045895129923620) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879424137) (lf 1008895937198424092) (lf 11879424137) (lf 11879424137)) (node (lf 92487031301390908245950482) (lf 8855337962174994251806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443285653) (lf 11812274184) (lf 16443285653) (lf 16443285653)) (node (lf 16443580633) (lf 140753998577782) (lf 16443580633) (lf 16443580633))) (node (node (lf 100615985488019) (lf 900818886352986164) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772715033) (lf 8265105211006091182126) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 7969732108252646506510) (lf 6510321693) (lf 6510321693)) (lf 3391773)) (node (node (lf 999903581552459926) (lf 900803493189976088) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532543) (lf 9932333076) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 130852890460196) (lf 7449944167) (lf 7449944167)) (lf 3293511)))) (node (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 7896017195049270280216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223011896) (lf 11006148635) (lf 175926223011896) (lf 175926223011896)) (node (lf 1908841) (lf 108864805060676) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888517) (lf 774702701744513048) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739076749) (lf 8855301932278463594524) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485861384) (lf 1130512370469748792) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1085498367919587504) (lf 1044931881714122790) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 29139004497941) (lf 963857187447791646) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 1008923970718318632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 140749300629512) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652382) (lf 140753863868496) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31337759285257) (lf 963875879145463872) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 8265105215404137693238) (lf 499755) (lf 499755)) (node (lf 1585320401323098192) (lf 7969822183543728963604) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3260771) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 8855401009271242670104) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 1269840) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 17181769832) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 1008889885857701912) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 7084324430306089467934) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1933508) (lf 1130537660177088582) (lf 1933508) (lf 1933508)) (node (lf 16443547829) (lf 1098979475960266808) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 783720904101576748) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508503) (lf 8264961094718503436332) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438467608) (lf 8560262102494514708488) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293443)) (node (node (lf 828746454143238280) (lf 1080987066810892384) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 698139315229851656) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 9076536757075279380502) (lf 1925351) (lf 1925351)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 963856087935942684) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821732469624815622) (lf 1130494776941264932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 1098975077108449316) (lf 1957999) (lf 1957999))) (node (node (lf 1302671) (lf 810733699330375708) (lf 1302671) (lf 1302671)) (node (lf 12953460911) (lf 8264952079822667284510) (lf 12953460911) (lf 12953460911)) (node (lf 1513271053890756680) (lf 5534689829625983565832) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1112522164304265398) (lf 1044953872617767000) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 8855247898978539700270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 8560027917512914272268) (lf 778333) (lf 778333)) (lf 3162383)) (node (node (lf 86321998758028) (lf 6420178589958019465240) (lf 86321998758028) (lf 86321998758028)) (node (lf 499757) (lf 972862740790706184) (lf 499757) (lf 499757)) (node (lf 6778560549) (lf 9002983967960930648086) (lf 6778560549) (lf 6778560549)) (lf 3473729))) (node (node (node (lf 9740205152083657170950) (lf 3359103) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926403964965) (lf 8264925057125391384604) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852103) (lf 137999850012710) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856946281) (lf 1153029267752779812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11812323468) (lf 1080953531236483100) (lf 11812323468) (lf 11812323468)) (node (lf 12282388627) (lf 1008900880973791272) (lf 12282388627) (lf 12282388627)) (node (lf 134154513055892) (lf 17180983304) (lf 134154513055892) (lf 134154513055892)) (node (lf 17248886969) (lf 1153052358839484472) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171532423) (lf 1008905283517022260) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953443865) (lf 7379562419573154644020) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 82473304375316) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 303139) (lf 6715389545532692463640) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 1130494775867523092) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 11812519974) (lf 7986864231) (lf 7986864231)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p28775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11727bcc2091ef14136285845e9ef30d547bc50298ba63fd2426c6192051189e3aa884d0c4d412e083819702c140de0dc9036a0931e6c2d987d71085411e22080710a4611ca41dc6390cd616cc427886f1075411600380cc9f5b15fc7d650438db62072820c6950c6940fe80f84cea07b176c35a503b83ce061a3afc86d0ebd40960dd90368f9722043e583aa88b701e43aa87d70ff210e422d453d886e068c29e5023886e14f2433c05f2046409240ec2091ef1206636d83648fd306bc047453d806214f440c881d10de20a43f48867089a16ac368502f80be40ba811d0230f3540e61f282a0903f041c0b0853d0ede1f5c40f50378072023a81ac6db0a5502063f4886f00be0202819c3b105991dae436876aa0630cec11c502fa042406c03fc20100fd40b62e185c50041406e80d87f6a057014c8104fdb894218d2434c7d710d12186437883b0b65091e104824690bb1b4442e886d10c102063f88fd680ff18147ed400180fe0004040502986ae091a7cac1b11f29409e3bb8782a04b08043038238a0471f5c3fc8fd6a04310e4301850908bd407e1618f9a8f8b1a9c368476d8f8a1db280ecf7b0fe1406e41487988e671ccc3f345c78b8e19ea296c4370bb61132295c52b0ad214b280cc5471f39405e1a2876ca02b3fd4029884b00fa1d4e4148752a02706dc808c063011d0d9e30b806708e50d961b283b706cd3ee60ff8fb88edb08043b6462b84020cf412982391fa218aa3b1c8630ec5403e008800d0309403600681868edb17f402d8238866b21443b64331866a0ebc198500b839a15fc20187231e6a07b2804c58f08c614927bcc0731ef1401e09c84fca00b162c2d34e1787aa0f7c598418d831a36240d08e16831b067c0d28d8a8313063400b8188a007400c8028df304ae3862802c25b04ba37a2801ccfd19f209646795001840e010410f4fff87ea16047d74ffd9ffa362c70b81951b553ff67fe8d89033a35fa7fec1a3032e36a27fdc10d02913fe61458ff790f21e9e42d87a69feb17ec31442278be6089a278c4f10ae53fce07280209fe3102c1af4fef821a061a7f5c5b50b6e19ea7a1cf43057921363eb884c8f4b3fac3d24fed8bd6215276dc145065d3b662c785728cff3b6476d867f1dad3fae43a88829ebb07447ae8572886b101c21a4fe991161f561d587e50fa93f9e1a58fe5910a1f0643587c083f3103c0fc41e3839e078a7f1c4070cf53f862c685a29fbf138c3564fdd841609cc0104fdb867a08e27ecc40708551fbe06d81008e671ccc3f7845c9faf181c22ec43908b90b16162867a90bf214442f4fd585f20f2a7e9c2090c2a173a122c61500ca09127e8cf47108d202e414880a994b3f1c4014c0b994a0c4c6054fcf8106040a7e6c3f3082d3f2e1e984189f930f5438b47158aea1c52225c43708953f1e43687ee9f8b379c706824f1bfd3f0e19e8b0e9f83019c2664fbf80e613327dec4370baa12342254fbb8b16168a7dcc3130bae00bc10c4fb78baa124431447c587061e463c8886d0f893d262068f489f5f3ebc2cc4fb588a213027d9c1cd07f605440f6481b87e6206a7d8c59b1f5f106c39bc833106a1f820fbc1d103ed10d613882d905a510ce21a83ad08651cd600587370e693eb62cd8fab8e4a3ea6799882a9f4f0b647b4477390d61dca7d2c5e70c69085e2eb82169f4708241224f9f84123e7a7d0c2090c3609127cfc355048d3e76270852889df13bc2b94f9b841218441224f998d821c2a7cbc2f906c1206e1ea841a8f8f1e343e3473d8e7a206c29e4f95821a062a3e4c8510f91090610482409f2710fc103804700413e46424878d90de1e3204cc1d501313e1e428881a8f033e1c3c04f8f8cbe0b4a7c6c619048d092610482489f1704340c24f8987da07827c3c88110553e160a1813100413e0e096813d00413e0640a859a83f3164c0e880ef03f13dfe104861b04913df61f384308eb7218c3ad4f73839e3dca3b4c8510ed13dee43787e89ef3186c123480f9102203a7bbc77710593dd643a87a4902b3cec4164813906a20523a3c74710251f0e40a88350f853dce1f381e29ee30f947b04f6f8fd221bc40c4f6d8c5221fe3f4886f109121de1088e5a90ab18f432e468990aa1a22439c7bb10d621da42cc271059d215e3a5887a8e8b026c3218f608d1721cc325874510ae1a2a42ac87f110221520a3c14708ae14023a4c74910b13d561ee8f549ed73ccc4384f6987ca10aa7b3c3911e593d9606081e29ec7082c10683ca9ec309c41534f5f8fb61dde43a87768f433d3c20b426f8e661e841374f5d822207da3dcc8750f713d6e22185729eb3045435784fc9eaf192c1454f558af2192c38d4f5385f209c41f483ca9ea3072c2bc81d89e9f3cec3ed4f4d845637fa7a5c5790e313d260e8816d03ed3d1e43687909e8b222c3f1c4170e9b1d343f148398e6620e42d94f438e4a221c3d7c85b0f5d1eae44087aa9e8304340104f3f83a207e279ec4e109f93cee43a88729e731f6479bc8810f013cd64448789906a1e22799c88110fd3cc604d82a69e5f0ebc1b04f2d87c610aa795c41b1e5321fc44087d88efb073c06183ed03c51d2e3a5877c83c3073c09c81e0883f073c0f0441d883e0e6c20e4f27839615dc1e981d88b3f07342c083f503d916762cf855f0b393c961ba83f108393c8e32083c50ae5) (ReplayFast.packedGroup 6 0x8c01e80370072053a4fbcb0f210e27da48cce590a1a39820a7d0751b4601547268e7315e6246c0a789190122353a739c0551be637940a681531a9e37ac10089a9012241c2726c055116a37946a78df7210a024415a8761019927de4fb8b1902a62aca6dfcdf3203a37a2587c9f7163205545874d6f881a07ea3cac7951bde3d5c6df907920e6179483d8d6e9b7f419c846902e8f2b3d5c3ca8065108236fc032808f006e40fc07f4dbf8f2a01944208f571bde40c47394dbb9b7603323cace4d0f2a379c6f7907d1b7d39363ca8f6c9b6b17f43038e828f2b3d5c1558def00ce0d9c41f906908e617d46da8055011e00f401b8e4d20da024473c82b51d1a03341a287630f293a36747848d1cf939e6746848d1cf136d68188db4a11b00f4033808ea1170f9c20f5089881207ca83fcde91bca0cec83f5087881a07ca83fcde91be6379412985fd00ae41443cc87f71fae37b26c8ce651b2239ac2268e689eaf3d5c07b8de69edb3db46f7486f90de39527abcf57098141c68388fbca03b094c6f24919819624646dd4dbf9bda11dc6f54dbb8ec61ce26dacdbb091a36da6d8c02d0bf63ef480e845e8e6700b47de85fb0e6509161618244906b36ec6da8db71b7e36c42ea805710693d5e6b38f570bca41e4267882501fd41de6a6850b1ab93d5e83b907f03723d5c155808301fe133c843886b1bc9421e6f684391fae1fc4842c057040236146a78da3020e00a40488734a0ff41dc83f806510db21b407f5083908e188a840cded1be2142c6d1507fa0ee3d5c1558de51bd241fc19d8da2a0ff41fc1298df2a0ff219c6f645eb8bd61312727ce691d0e094c72750778aae0aac033836720d213442b49077206e13f437a8dfca0f3019c41f4f578aae41e40338f571bdd41e607f9079107e41f62f2907b904a133a83ccdef1eda0aac6f7836720f206f483250798aae41de0e184f70e1541d62c981f4a0df0cec19e8dbea0c71cfc3cc42ab855641ba315c68d0c690aae031862b107e0aac01c803d20c541ce6ba84771ae541c639887e6a0df018c155801110a1418e0db901509f518ae155801100c6214403181b5036e18ac6f447958f2a08ea739d0631d061234739506d9abe12346ac506b9e6e07b2405c80b109541a63098472a0cf35e42408d74a05f35e42468d729c9b39442468e4c855740bc03182ab1bd141966f984971be1418e24084771ced40be031808f202606bc315883f099e4054305902f0c6a1a4c6fe502f8bca13ea315cdf11bde37cc31584cf1bda40bc82bc86b1bcd40be2fd849720c6379422e882784a640bc7e38dfb108e209c6fe86e11bf118ae6f984970c55411e01487348c5711cc30b88410c26359c6f98de51bf618ac6fb5029821a214280ac56909993db66f984811bd93d5e6f8847f1bd93c8e05480209d033cec7aa48818b1a3cfa43ac02d0baa3db47de484390863a042408e8690df396c1298e4890db133c435c2c310cb18547d148638e5610ca42dc769001518ae02b86830c5521460c3818b081a164c79f48458de210ca421c49708fe3a0a420c61b08e520fe3078472903f065c40f462b8bfa18aa41ec489202920d62fe905690671c4c791482987be3d5a413c4852051209630590408fcb1a5c162421783fe085a0ecc1cb03b107a60e681e883df07340f7421583fe085210cc1ff0431076e0e581da83bb072c0ee4447886e111a224c4370891113e21b844e83e307340f841ed839a07b20f5c1cd03d508ee100823a88bf10e422f4237840208da11ac2010469118621c84608f171f943c5477f8fca1dfa3e9c8350fa51f5e41a88328e831f5c3a047658fae1d923aec7d70eb91d563eb87548e7f20a439f47f790521fda3fdc85b0ff51e7e42d879e8c1321ac30447bb90d61eea3e8c8750fa11d0e43a87428ffb22043fe47bd91021ef239dc8510e75208e42888648f9f218c3e7480790c6201a3e6c86f0f991d66437875885ef21b417b473190da1cc2304c8450c1116ce42185b2904321042d94801907e16ca3ffc83d0b65159e41385668ffb20842b347d3904a159a3e8c8230acd12ee40084ba8f9f1ffc25d47cd8ffa12ea1d5c7d307551ed63e783aa8f671f441d547438f9a0eaa17bc7b305ed1cee3da82f6806b1d0c01a400b8e76002a39cc73900151cc6398800a8e7f1cfc00547418e82002a1b3c44106cd40ae243902a844f081c1134245841209127efc7111fbd3f5e02f8fd69f7309647dc4fa7880e3e9a7cfc06f1f3d044e0e981128d5b1c4435642438412090a0efc1cf03bd07960e781e4844b081c1124221840e0882111c20704451906389864088e71104239421f840e087a0fac1d103e907ee0e881fa83e707440f94f4b87c23d2a7c6c06f1f19185e30b90469eff01cc7bf506380b2017c6b65061877e0ee41b0505f82ca0082226c49108993f4603182ab836a023a11cc5fd04023f4411c42a5854a0ec4155505d8cea1a7a82dc0e101fd41662fc8fd1202d3d4e2058f52a06300f4047479b8fae1e6a43fc253206106ee0dd803920b121a601e84ab202511360188fb710fe11323b7c6d110d21dba82cc065011d415e129807f1fa33f443144f8d84120d747c6435784120d5c30c8242a0ab164c265484d84122132226c4370baa1132829cf5f0829413621c904ca0a3080411c5031840217f4818504f8bf6)) (q (ReplayFast.packedGroup 6 0x3db608f81d89eaf051420f4f4190261c9a796c7d311113a3e7f487269d1b0b7c743c40708613a0e16f8e7f880e0b4a73ec6cf0e4539ee3968e798aa2169273bc0dd110139d606e82d29ce708a41674e6f8c22090a3b8c771034d399601d808e9027204c44447718eee1dc2726c405070a3cb26fdc043043d37de20181f10e4637b60a586c506c537ae2f382209b7f088410f85b5001a3e8a6dec405071610ba6dbc1af1fdd36d62f38db18076088a6cbc4a920f11f1e6b983150f8d36560348f40846f181c11b4d938b2207da15ec5fd00a2214482882f107f20af43d787b28ff301ac3fc4d918bfa18a26bcc7d9083535de2f882209aeb17947ed4811808635d2225c5df0895189e4088512804b00942fb86830c4e01ea43ac875043135d62f38325044935ce18a8d728e3b21f438e4d738bba08626b6c60f0c69359e17c83628f8f1f1c1c1487590ea049a6b1c7311ac31d5c0514d5f80b60cec8284d55806611ec6aa82189abb0be420583629ab70fa47b04d5982d2044a6abc5e7044535563c688491fe9353e2708ed89a9b17cc1124d4b87ca10ac6a4c3b9054d1d6e7f487208e731d6c39c4b118be6088a3fac29704451cf639e87f4961f00ec10f49f78b1e134243fc58f0a4921d63b4878e889700cc22548518bfa095411b47f9859621923f9c05d20991fc6353852d0da2208c3f647c5871610aa3cac40508591d8e3d387b28e6716643e8882c8bab0be419545b78c323e8a19ac3011fbd0aae4418724836f09e42e740cf8ad21342016c56d0999001e003802d00ca415c22c84ce800f00b4032800708ea37bc6f38ded10d612a42518df71be637ac2fb86830baa188c2ea88491ef6111a040c4090861016636084f8805b379c6f280590102001c23a8fd7019e1fc47bd80f71a9e00b422440cf895a37aa040c00700b212a46f64059800e37bc1558059019e35b46bc8d771aea12ac6b9847501ee02046a440cf80b20aac0038def0f8a12c46f284751bda06dc6f9847501ee3f5c3f88f7b1bd6033c3808d62836f06dc6f98fd70ff21e6c6da8de900ae214443f8db6836f3f5c3f987630ff210e402b8201036e03dc2db833504a61ccc3ca48518baa094c31488491ef6033c07b87948f8b12ac6f840599ace37941558db500b21f1219ac06301ee357c04880cb03ce061c7f781051b2a00a43a04059800e11d419a88510a5e001c23a8ded2102368c7eb8dfd0fea208c02c48678eee3c9a02cc6e90dea37ec02c8df890a3018c07b8ded08723f5c3f887f30ec6015c1008d4f0122032c0f381871fde04148238d84906b0ec40f14335800e06d40dc80570a5e11d46f68d852102368c7eb87f5066a412c1a28dfb0dd237f23e2cdf305561f12413cf290e491f1600384751bda37a44138fd6855737941558d66889b016c43f42ab8556001c23a8def089a03dc6f980571a9e0244067802d0fce1fac3af875b100e033405184db055a09ec33e82ed085237f2377c32909f1113600384a31bd50aae6f982ab04a637a2155c0070946129c23a8def055620d407b844d1d0e39d43778d5c889b03dc2268deb1be617f47db88491ef6033c6a688511ac21ba46b1444d80ce03dc02b82011bd610dc2268d5f012200b43e287e708911f163af87310196041481d444d8bfa17547db844d0472212419b8f7b1f2a1f1241ac0070946129c0dc89f71be10aae00384a71be237bc00384750946015c2538875055620d407b8df30bfa219c42488471ef63d1c8288b0f019e353419d8d56961f36dc19d8e64906b019c15580f7205237cc2fe886710923dec6f5844d0f8b033c6a542ab855620d41b287c51cca39bc73588518baa41623e2d06f033a27ca155c06700ae080407b90290f8a0aac587889d1cee3a3c6af885100fe0244016810520c52c3e2fe80570f8a0aac44e8851020a2c3c2e8844d067a365a587c057040239f46c98d5900fe0244014906290eb001c02b84a308ea21d45878df30bfa219c4238f471bd221fc6d14b0f835e27de6f985fd1bd611346c2487580ae128c23a88751cde3a3c73e85fd0ba2113483781af1b2d21d6251847510ea20d41b283450a1a2c4243ac60500ae128c2538475035e364419e8deb0ba237ca436ce610dd2398a433c6290ba6175473d86e11cfd020604080ce8f8b39ac2fe8d908f2b356c6aa8d591fae17547e388471fe91cce02b80911fae219c3f983370ec606240f380ca8ddf17f443a45d18baa08e2155cd851bd2068c6f84007800e01947ab808f006e0aaa2dbce6b1aae1ccc73242ab908221b20a7c1330225033e0168fbc80b30d143e240079ace379c6f282ab1eae1e5400390791bda016407b86071fae1fc43f987f91ef61d8c3cd80cf029e133c83a860b104a1a542db8163066e08ec156867a82c7058c57981511731058e0aa815315c5053e51b85110a1637ec3758df0819f353404880cd056a36f441285d10bca36dc016844a800f359c1558795000e36cc7ab8fc513ed001e6f282ab1eae1e540a78b0f13ee03dc6f68e4d00aa3f5c3f987f50ec60cd46df8db10196033c00380910456058c83b85110dde35826d8c7951bde3f5c3fa88230fe236d421c8055055637cc0a881531a9e42146d88deb09ee37e46fe86e90f8a37ea726ca370a22142c83f8dfb0dde37c2587c2ab1b45053e3ca8f57055637bc0339069011e) (ReplayFast.packedGroup 6 0x12942f690b30532010c110832f0dee303c895873c981f303c5f18bcd04a62f4239ec4a5216600342b69130894b31241aa856d18ba44ac39e8bd117f212945f1473d86aa312462e912b0ada1cf42528c828e7b0d546248c5d225615b44c784a58e7a12942664c5d98ba2f245e6824b17a131261aa8c530e063122629d0b30082011c2604c498ada2fd489591310ada3efc5fa4c1d8ada44ac2684bf598a631245f14bf397ea096c5f94c13983a096c6094bc586aa2f12627c2990cb9303e6078c4e98bb318c12b825118b9318e63d824d18c5320e651825b18c5263e12e898e98a7314c641824d18d5314e12a825b18b9313e651825518f531265e6824f1791303e12e825119052fe612c825d1791263e5f1825718d51cf634c861119590d6616084d2853f17b414f822286ab30ac39e835500c6074c0e8869906b208247c68611048a44946298247195a313c61a85ff066e11d425784a9227e311461d81871b6e14240c8902317f10d5639e8355131e0d661ac8c24931f0eec1e08571041201943089125048e0d8c37186eb09f10d661aa8c2f04960d6240fc1d303aa26344c780208e7b0d546178c4904b20d66610914318550d562b6857106aa06440de81b506b2446c104884d224a14a489b881f1082329c6078c3b188a314c02e873c903f08240da81bd0372074c0ea8475011640b4010824708820cdc6078c3b17f20174622850b103d44de308838f048d446e1aa81b5037a15b42b8913b226e446c6cb435980c201940338359226f30ac89c914318410d662b6835886ab0d546154359996e134a1aad143226e074c0e88c0f00c6061c0c2835906aa30848a09138a28700ec85951418ada15c489f8d6d0e06149289fc56d0ae212a42578524a27b15642d14d6d8d3217846b65137a26e00dc01e84c0a26f052c89b8c2b01ea44f404780f7098215b42b884ad095644942518527041244e4003513d80ce44ee61580f5005944e6612824f189144de8598c2aa26b16fc32e50b3853242ca43ac5dd063221d2899c1d303aa08240398020a26321ac268512b858201ac435912aa25f01bc1aa8240a25b161c0f7512b8ada3e8426551298af20f8438d511f9e7210627d0c0731f4144663ed8414804b126c2eb825b004932de00c801b0c164462315c5e10c1618aa42dc85b024d32c631e861507760f042f0911f1fa61b541b14cad8bc218d2653cca7225211ec2488cb6994f329c6588485195944a665d847919a1449e1c78175223944960e981d5087e00f4010512381c203f2890c5e10c7a1a3432e511f8412446288ec6db06c5446e3768528a23317841e085710c7a173c37c86ed0d59445e3728beca22b0e241975113808a3fea888c63d1fa53de61aa818f1ef21492377c1d3039e15c43778148a21f17e4314510d80a6095c0d2807ca05b074c0ea902ca2171ae419751098b020e7a28dc51b06c5441e1fa8418a043054c0f5473d8a121cf48104327864e0882882c64f0caa173a881c575212144062c886db030214a287fc7130ae543f61058209059943ee04b8573076a078a87cc5771ed943de0bc817f004143d62bf81cb0aee1f42879c43f097d43c62068591030207da877c40d02da07ca0fac59102de07d2876c59102de07da317c40d02fa07ca234c62f08d212c21cfc1ef051b1e042cc4289851a0e7c14450eb9e663cdc20190bb03de197c06284d2a1d3163c26950e789c2163c23185432012149c362814b201543967848d3b08fa3c4a871c0db08de133a870c5890a92168a86fc6651dd90b5609b833085a30b541dc82d0a1bb04e40ef50b587d642d286dc0e10cea0b8c16950d9813603ea86bc13909f543564428722a1a73ca43914e7384ca39ca868c0bb03bd433e2ad9080a19b101c16750cb8f560ada864c6190485431e2748112a18b11bc26650c380d60902860c26704560ae285fc81d099d42f633290bb880642e62c38724a16f101c16f842aa16b04dc0f250b38bda088a343c5790c961a1c38d504b822a412a852c4072149171e2e085c69f1f03147c750b18f961e8c14350af872610ba856c06f048142ae7318ef110e717b411047b18f121ec23a4c87306391a1e133887110f21eac3d3874905720a1c1278686a15302ec7b950a7880e0b8421850a585be3d9a145c2670515428e2ad8fbaa143197c392509f86fe2aca7f8c23d1fe1427632b86510b9d42661fb8722a0cf1ca480247c5880a1f1280ec5511f75204e395901c8a2f204c28b4fdd87da02e40f28129026a020c0108fdd20ce03d404c40b5816a426284dc6650e4942660558020a12f035404c50958f421c62849c6c502960d92848c417211f3d3c38d47c38f860d2a846c34b210b3f9439150818e5216a283fc13f09f941f63e08784a0f7185412150799e661c9283bc4e5022541ce1268e9ea0e308f406c82cca0df0e5c21550678172079483382a6a0db418c1505067854204d4831c5ed044941661f0857920af190c38d4e8787ca0b64743504d89c2149a825c6af065d0d261158348a08f0b9c81fc72b20770e5c2195031827e0cba344c6650d1140be43d87d70b2d1c5679d8714a053196405e82a6a03b0e4c2194fdb81c210d2344c6890e493f5e3258f551fee0a1a3d9c2f104561ecc3d782b89d1f1b3c1788e8e9f7b10141c6842e9cef103c73b4fb788061c8c7cacf3503dd))) (q (q (ReplayFast.packedGroup 6 0x163c42051738d8204fc19851718cb20a928b7c20f065945b606284d0a2d7018403481c0a2d31cbc709516788c6133a8b2c81d0a55458e79a81ec9bdb2f646f681ec81df164c33a80ef09a14586106907ea2af0fdc8ab4f8fa1763e3c896515f82de2efa8aecc2d1ea5415e79d9056a2b7215c1d14f5398563d4a8acc54f06ca3e8481a421d87d2087435f832c86830d0415c515790e221f48aacbc50fc5421e3199086a0bf05ac82f51538c96099c14351518f061ddc7a8514fa2723d428a6c21d0d7e0cc27f9c16520ed03ae0758ff2a29710548a4cf3903d9451e13282a2a28b15e438d514385de1f2a89fc57907c244fc0ec40e98d7e1c2a071c0e901c537767568ddd06763be26bdc377045635ec8618e96a28308ac700513f90ae3d2a865cbd50f05050686587d8825f04bc0a08020a2773ce40f451399ebe106a89bc16d177d44ce79c841aa2631144261512b9622140276dc3eb1db544961f983f515a519ce2a58672a237026c1d1511780de3e8a88ac3bf07620f140db510d947a057c4f540e381c60082881c12b004143ee5158b9f02a62b9a876c2fd0d5942ce196832f0086088a84dc9bf1386173a843c55d0e1541fe17d8020a0970b3c81682d2836f3d8c0db83caa08b0fd41f88ae6a07b01046ab502b87e640aa816c06b048d40ae1f88b66a0530bf41e55023887e1104258502182be07a280fc21d0549406e88f8fb29fbb08ac7534fd7845633dc6ff8fbf80ca09027dbcc251dd53e061d482b89ef70c841e54f79813613127b6c14503c9329e2a98ca69ecb0fc43d04f578aaa435a73ec58503dd1fd602087f49b6f114425f4d7587d63d5a6afc15f0b0a07b26aac0c303c9336e09f850099770dfc20e4cb78b9e32b411f83609963192c7214cad8daa1b642e7466d8cda19c42e74ca788a21402339c4630a5519be33786730b9d328e1ba841499070f847eb460790d63f721b4c60706d131ee0e790fa98d70f548814c63890e44322efc5df1aa90f0624883c097d71b045f54bf98802426a41ec409107912865fc84a098bb174c88743558bba0d52629c5852041313e2c38fb6989b0f647b64c4985d240a217bc20505ed1cee102873a84df080c13747cf88761f3a3e6c43b0f9912ee21d84ba97b3161c5ec4bd187fa2f42622c58b09a11fb62ab87ec87470f841d1423780be08da612c60f1ae930760318db69827073c7b24c0f87ce07825dfc593177d2fe622091329623011c588484180e62102113c047044d2fce2018f371e662fca5fac40921d92fce2c38bd903da1b140a5852897db107c0f180971f092fae17c814522292fa643e8be78e9a206a5ecc4030e452f561f085790eee3cec0ec904b1e952f462c18e7c979b1b5436c910497930f4420a4bc58b0e3cdc79981ed17870cfc3914bbf881e03bc0fd498f8afe16622f5c5eb098121ae05c90b490b720ac2cc485181764372390c57d0aee16622b2c181210d0d0679987250e4215941a087ca909b0244014885a907f16140a981ec907b0b94218481f818a07ba40ac5931023037c79f47f18b323ea4391468987ee1a223f6c5690e9f1b0483f473d82da10341af43a38af2076a1a7c5e922210d361a783a306991bbe01385d710791746028885088973dec225452d9a9e365a250c4a100e6353c41f43c184a617421b4c7f32036357a1aac31904310c9e22884b8853f0cec11c4243986a311423c8c3a83633e0438d4187902a1c6a011c023185503b61c48395031101e6020829e8047313403c802301da314c610824d184903b62b6912b09a2184443582c3003601bc658824280470d5439e802306aa44ac0768bc300de407c2b684d081db008c308912b0ada03b440e82430586134a076c35502960eec1e0911706c5008e1aa84a50ae2061c01180ed18ba14f427d40ed97862efc5ef8197179a15b41dd83c10ae21bb4294836917d60d1428681c11451008e1aa818717862f342528bdf0d320f142b683bb078215c40d88c5d0dda14a41b48beb0c0a0d142868ba10046207c65b8be70cca2d9407682d680470d543768beb004601145ea83270fe1061e1aa8bcd0a5a061c62e81b1808642ca0c3c355094a074c0e886ed102206c45f58bc90c0a1d3c19b87ed17aa1bbc1938033001a061c28187f18df21fc45f447ed83a6073c022838902911d3e2b6857103a23e2c0c480710a4914b61aa852d0a7a317439ec6ff17d914f602390b28a5b0d545df84a517be2f54193852d0df23174859800d0dc62f445e681d307760f040e8836117d6063c19e86050a0614f2296c32706aa2efc0188437179a080434c85e117d2176c29687e70fda217c39e86ed17d61814353903d10720c6431b8c4f17911cf61aa83b30782317419782991bd50c9e1aa84a517be11d423c8d6d17b101e662680790bda0a6439e8327094a42cc023845b8086140203ccbc5094a1cf41aa8bf517f2304c4c78cd100f201cc65d850b090e31ac013819b009e116a03cc4a50e7a0d545fa8bf91826263c635802719a2066c027856d0ae2213466d852917e61d3c03c8475090e210465d4bf38a1a066c0278fc70ebe1dac8158cbb1f42207415682c1066e2fcc822816097f3074c2b6857103a201bc7c68f78931f096c610473d86aa1cf45fc898f19052fe65e88bf917c51cf61aa90b3181e00344358c1c894b0d541d983c11892) (ReplayFast.packedGroup 6 0xff42c3815123c607b2953c2111bcd49ce20292728f67099c3d952a5856a3a9a18fc3cf063d4a8e3ec91f097e7163c5f952a18182077a824c201209208d294fc3d50e354a762738572a5371b4c2738524a533220c3d687270d8a49728c4c7850f82462294bc26707ae1d0a040c3e701014626178837123114a5679d92938e2e4a467ba8743061e0a1a938c8550c7a49c2183c26707be3dd43a1830722a54a3e36d85450e11447e1b6911ea51b3ce490c528ba4821e0a944cde9247f48fc7a8528786e20d2a942c64305491ed608f83d903961ed418d523787b2047c91b8c4c8e8b1d143ed4eff85b2101c1f28efea3d3100c8f4528385e20c72907c3f7241d13ae27586aca50349dc392526987b249a4520527f86e20c6a903c583240d49f623184b6a4ef0f8493b527b8d8a1b6c391858316ed49e61bd9053189949de441888b0fc749043f15275a4821f6a939c38d085949761d482ef24b941be204906ea4e316d433d526f82aa3f9a936c2ff06c549ae2a28f9ca4d3047c7a8526790e21dd41ec8f5106223d2a927d24f0fb1499608a855703851d8e7998bf886130c4c184876305091dee1eb877a8f6b1eec3da526388020ff45b3430d861a0a12930cf511e96497e08a86af23a9496e1fd87bd1e6e0d1c0f48229018a0b32920c3e124811dee3ba877b0f961e9c92d525d86c208a415c525b87520c1c1424fe787fa1b3c7f38bd0a4b3046c0918740a4af0fd420d525585420d6e2f6924c844b0d6c1664041854601042f38224a4a70c04928c6b71fbd493e79b912ca49b00ec112524b9e6e3ccc6f683bf1f1d3bfe138874511061e0c7c742bf8cca3bfa15dc2bf074a0aea8acc6db02ea4562924cd4f1719491e340871aa48b190c261524382ea40662c79018a4831ddc79d8f51062e3d2a816c611205948fe18c8f4a8e8b0f842bc87771e761d127c7c4031f1d48f601c81489abf0fec6af474587461d1438d523b8c1a1b7a91cc77703b135360238d4ca46f1de43dd831aa46b0b84203842ca4671eec3c25231a4622df41be8a2aa4630ddc1b78a20a45f48bc5be8379172948be1b78373170548b643d874b1899471635e85ce8e3b15e41f0871d074538668e28e18a3c347843ec522b8506383a914c3d1050d010e19780430659489e2c3840303d92f162018bc4a25b100c89652258aba12e22f8c5f100760caa88ec14b2239488e1ea83f5083637b43ec52219bda1dd290fc6c1206147a620c8f39210545ee8bd8b9523d228ca90ec2531a21486e13b80b1013148661f88414a42f05540a88af8a42b197c06282d0a17f42fc16852138a861384908c45109f5483e7a28724a41b09dc04c520b841608241675209a0fa0d1a7cad0bb0806161c7ca45f1865617c411152078d9e1c9a902d0730e49480e2c18724a40337b443846778cee19e42e751ff89c2150c8fec45109f147e679991f923f7197c85d51f987f6073479b8f33225a0d0c06287cb04ca0b4a8e1c17d02ee0082814ccf500de0b321a1c3fd0b0e2f641a181ec99fb1c448144cf5a3860b4a679ccfd19ea093c67951f79d4a0d0c3e551f589d215ca8f9cd4f175547c61e8841aa3df1e143b981a8830310340c051ed839e3d6a76dc6c11db545fe8bf8340a3cb1b048f2516f8d5e45ba8f5c65f13ed37b62c384031e6e3ccc6f645f1865617c419751e986ee2c5a8f3c071031547960a291d487571e241d551e38f0a1dcc0d34ebd9d6a3af43418eb8a3c33ccc5ec434188021eac1a051df813634328eec7770fb6476e1fb841a80d301a40c251d984ce0a128ebc3f9228547562a28f3ca3a703148e651d18b2207ea8e7cf4f083547367d084cea397164c26851c98b263d22839c74b1111343e12c8e9e8e3b1dfc38e4d0d8c861312680cd0d1a0209646874e5b839206fc2a7818e9a07340c72d90731a39340e681825504b639228e3d07b1d4d47161278e00a347083c8d151c38cf2091c1664ff182e23fc28e0cd1f1d4e093473151ab87d20c848d54d039a06093c685519587d2086c8ca51bf8c2a19ea8decaab0cca29fa0d5c1ab0f0946ee1f08f50a373119426750ed89ce1b4c35c90eca36f427432085cea36b08ac70351638806161c8b190baa367381c19e8e1ca363153c29551af88f634c28c7c403231d46b617c835e83571dcc0d551ab852a0f2a8d4c1f700d23cfa6b4c8711e662f423adcdff1ad20ad4708433986721d6a8d3c4631fc946068c08d109fcb163c265434d97a23f941a651a591062f428d1c115065546862c2840317a2057c8b1519fa33e095c1288de4a33f33d41258cf28ee30f843b88f508eb70fe419e82af0eb5465e2a790c882db05b48cb873ca33b04540e2519b9d56344412b8e52a33309646f2519786c618647d1806b03e5465601b82a0a31f09c41668859018a197c8c7912ca32701942db519180ca091a79acf3517f1463e79a90baa31b347c7df8ea6a317160c5fc41818db606041b1518982a20d2a8c3c14b03ed460e83d9182a107161c7d946cd8d921b3441c9082a30b41ec7bf90c321d1030e06184c4a19343247bf824100de14aa8c1cf7f2186133a8c0cd09049e350a8b6d16d217545fe32f84d099470fc4651434d82aa1b3c1a6517d9ef20e8a8bdd17b06fe0dd4589517b94560dcc4fc410d85f60434195517987aa1c628bbc6c517b145b632f916ca2eb)) (q (ReplayFast.packedGroup 6 0x3f627b6c3eb1ed9053e272814ea46733dc70682551bfd1aee17e86ba88cb119430e5231892a3c1a904c3d303b5476e10582a2a39f0f548ed51c790461b426acc4e91ab147161e891da8bc7178c2f3832ca15715d4855508587fa42141a851bd8afe0fdc7d751518aea45161fb8e94a20715fc1fb90ab87aa3eba3f8c57f0fe142861ea9106a0ff052c1465019816e00820a7c2fb029d3f7e1ff8b029ef717b46d84d5985f6356235dc6bb1fbd386670c8de89d531ddc0ed4e519e223c6c2448d389c9700e4881808e9a4704ec02447818f0207b2146c581051a07b2191c3231ef5341e02d829e9a03341c7258d23049e096c6804e4b9a0e09741298d009a47341412a8e4a9a0f341c691824b04ae3402691cea9049a348a683ce6b1ca209446834f8f9f1e3a5c74f825d1a153e3e7c78d1d04a6344a7c7c25504a23ae2089c2fb0256044a7c0c24b1bcd3d467b1907f07953bf67a7841c818719640614e9587aa473c8bc4e878176078a6dec59b0f0207ba4dfcaad06e62b2a1cfc58107ea0e7a4c8c57d0a251ef67998f3704e20b6c2058f8e8f6b037c0fa478787fe07343de47638d6e471239cc0bd09890c1e183828a886b103440a434987fe20fa183c7630f450afe4f5807715e90aae854881105562e445868adf1516100c3da903b05560afc59b881117222c341838b7d15be100c2c392311442420c3c4888906922d7407090a108690d2684187870f5e19941158f8124110afe40882ab17222c345458adf08061ed415f903b14410afe1558a8b10222e44586830716fa2b7c20187b50b0e420c3c387890f5e222415f8b5d01c2428485f42bf8cca4302155c2ab20760d244eb8739060e2a541788a6106de0afc155926f154e15142c784e11322101c0708271059a33d440e806f0a4d26465308a95132229fa39cc349055629c49608a6086930aac81d89bf06920afc1558307102248c439c8e8713222b4c8f18a14932319948e3473984f626444ca8ae70e723bfc5b349bf855640ec1a482bf05560c1c4089231137e4b0474a8ac4937f4aa459f47b3842242aa1a4c2ab060e204481d8b13156e0f644fc811f22a2420a15fc2ab060e20445558b2315fa2e8c1b791e320762902155c811060e0b9416f834924c64ac415582bf152a29c453f91bd07ae1eca15fc811060e0b9416f9263069226fc15582bf16ce2cbc1b782111dfa2cba15fc811060e0b9416f9263069226fc15592630d0e2cfc1b782be85574ac455b8aff160a2c4c2c3866505e24a5c15549bfa4c648c44df8a53152a29c415c8a7e937f36f44df4e95a3c6281a6ded2331b7a28548f18b669b7b1a1c4a989570e7126fe55b8aff160a0ae45894349a4c64ac45558b2315fa2d4c5bc8ba30b0e0dbc17891e3252e29043c187bf1abe07b41a48bb702961b1480c430790220c1c5c88b0d15be2a2c4df92c51442100c6de83e524e536f65c88b371eaa326c64c88711e6e20fc92449bf90222b7c20187b585ca0b7c59b8b5d0d0f19941ee8686860f101440892b10f6a0dac7a88dbd08660ebc1e683e505be26fc183914514a629c453f84030b0e3a528a2d2330b0e100c1b59145165e3d544388f371e6637dc392927b018a197c8e68360a28b15e45fc88830eee3cec7a59145062e190c7bc81dc9d2b19941b5821125324af46f7868517f23a444418887252e1ebc185925d0dc63a5294cc267050e42c47ba9298860f2adc57f8b050806161c183888317f126fe1b58aab15fa4aac5a98b790806099c2bc830922b2026c4df92c9962221cc26149bf937e270e00380fa937f270c4df80db01aa03d495fc5571f0607227a8c7b506d6101496392bf085a0f947a8837d2582281a95fc2e505be3d441be92bf13ad3d467a88a60a58f2c8c1be8a40a58b0e2c21952c184224b023dac7b525870e3421952c19cc64af65888873256f40042614f5187b22bfc4fc811f256e3d4295dc23f0cf20b423dac7b5071638723dac2e50f6a4af453092bb14e14af63da82df05ca4af44fc92bf940e488450a52bd90220b9416f87b52466161c1ec811f1ea21dd43bf8f3310fa2fe47aa8b2ea4672adc5628ad324430844641c26719051ed616f82e510222aac57e92ab14822de45a9840304ce1ed41778405071a48828f1c2f1023e48cc904824d23c53bf61cb8efca4670bc41ec811f210648cc18d42bf872e0afa904c40302a2482295dc211071a3bf239cc66507b242ec44188890eee1e241d18f51225a0244091811b0146032439c4efd8c963bf295cc36b08654a161f087771e760e8c8a2809b250920462c984091021482690490828f7b3cdc3de87cb03d20abc1a342b98cca161c0e682f107fa4a5c13388830f061eb439381ed068a0ae295bc8571ea949a67b5871aa45b15e49168f54a4432aac57e8b91244249a295ac2f1252d48c69188b0d13f20dc458950fba21a43ea8c4c3fb231109260378248a42f0cec6d7510da42e4432917d22f16262c341b68b16a567084458b52b18396073452951c79dea08ac8e352a1826a4a828c3cf4517a141ee2c99186857f08ac15f907b1d5535a66b48f54a55f057c7f3477b82e601840e341f1a0fa07c2184c1cb0ef60c240ee4d5587da355292dc15124b54ab612a8ea6a40f0ff4903524b8816492a955cb2304222d4a954c21125513bf677e88731ce14aa632590aaa3c7) (ReplayFast.packedGroup 6 0x1104717915b08f230fc71e4e239f62110421f8c371c4e387c61a847f1f5a388a719c47b1c65466e2208e291c6a3ec423c86fd1c6138b624584771c553896220843f1c5a387c2408e249c5b11dc2468e2ca2b7110421f8e2708ee38ba77ccef9088210fc8ad4495892a46ba8add15b1a4e11fc694515b891611e46984ef989263be242bc8572375356e10182050e850b7616e8d5a97df0f8c5f74c3f987e31047d68e34a2570b7c7265023822a46ea7d8c43f1c413eb62d08f5a9e4311042c980df09993c7e1f184309e3b0fdc20c485790ae44a278cc43f21e613043218f1581363c3e8ad91289e1710fc22189ab0a6613e425f84fb116e130435786430272026c38e88ee9df3110421f8499090e3c02770cee10a22373a03dc63d0c7e0b4a026c04d093601ea027c04f004e066412b807c9d5b0f7c32585750e3538de7568e371c6212047154eaf8aae1402756cead1c6612147144ead892e11fc7164e0d9c1a09647044e859dae096475a4825895a179441247a187c21e848944de387123e6269ec5a30e5d14f669e853d18590b0616092d09bbb18cc8114da18ade13e26a3cc2704a630c26a2c053209d350638982c3237d34f62608079097d32f661e8489178d134e2b584d2996732f46598477199134de65c8cd3090233123cdc0f7098914f629e931f098908ee10086a7068a16cc3cd823a8a37207428d88409a5f1c4c38884412595344628f87110c320d7436f4bdd97ba125c5f04cf18e021a92655ccab195e12346624cab8922125c6554ce7988e125c6204cd98dae1492667cc3d090a311a639cc73090212346544c73996a11ec6554bef8e560e4c91a446187ce079202ec05d0a2211824f9c60b0d2618d23c3ccf304b609546f2441587ea0f3c17884150f0e1f62112c3bf04491fa64c7873724311f1e1f282e7086118363328fac8a5b0fd42c08fb089430f7c32581b088b34c24306863486d305447d9837123dd07161258368808f018c01c87e8808b11d437586e5094231cc01e804526162fba022c6e50dd64c742508c73008a00f437186ed008e0034306852d0f8e0cc423a8bef08b2185c23981c50db627c44f98ef9262212646a383151a112fbe5f78ccf1d0a3c62667c48709323c525f7cd411a7a11fc69b47c78f8e35040d18ce68f8f06940cf8da08a5b466c128824b1a11128637286eb0a5a12843e38d2f1a82122c69e47c78f8e12642498f0a8f8f3c3c2478f1c89431b94375860d0dc64c2498e852d225611d431a8bef1a823c8466c8f190942185c7578de304a2066419d8ccf098a3b8c98f8e8b004e1f1a667c6991dc52fbe23a86e50dd64c74296912b17de12640d28ccf0dca3b72667d3090c1a18d498e86ed0dc61b9434c8f15199e3c7c262861709424c7c6ee8ead25e637bc12887c697df4c243068635263a1b8c3728d4717de34dc25086171a2233c40ce805b06764c3c6b68695098a351498f86011a120c5412583830f224142987c6e51a3d44ae895847f090e34f2895cd411d0b120c78e4c9b8176130a296c52d18e71bac3728e3d1c4e122c71a452da612183423a86350dca4c3c63984c50d3214b2639c0bd08ea4c3c639931d0dda1b9407b80ad086638bc21f86e30dd6019c6cb808f0db647547c1912b193324c4499836d125d14b67698c99193614b2639d309087e183431a931d0dca03dc05e93211b6a31cc1258ea698e731d4639852d1d094c3e372930f08fe38d2990c20900ca46442db86d5179a19bc350531f852e2c4298ec6e50dda387298dcde91c02093467c531991063cec894514f87aa453a98bd1391e4d4c563ed91cea1a70fdc2c190d3239d4c4e3bb91baa6233c6430b881d1bc60cec757530f8dca1bac71e4f459e8a4262955d2ab17213ea62c0859b1f522f62963d2c717213be66f78f1f062a3be2986c0651f454c2e8218840a61317842f284bea60f10141c6842aa60b05441fd828c8117150479e400f801e003404592bea48b0e8c894809b24894c0e8dd9027a04e07b2980cc4d204e20fa937c2f124dd4bfe927841ca5fb0be41c39030a5f70f54325908f23e14be60e88d4e9fd3099c7f48bf8a5ef0f640ec406b80d63e6a960d2c1099d4bd620087f0a1f3087c110800d0b6a091a377c25b0ddd318e0138c62a0430fec8104ff3825a3fca5f5c3eb17d50d560178354907b0f9441e44eb87b243e2073c0e724190c0e18184eaa5e7009c6f742bd84aa0af26fbc5871bed43ae2c390ea9d1f0ff474741b18aea06c2829c3d320a53aa61ee8ea90f054bc64e3853314bd4bbe05e810296070fdc2008b029f5715fc7d58598a59b147496652ed9a56123469f52eb865a13dc19552e987be1c62973c3dd03b544ae09f86c1225645ca972d0731e4d481690281daa5c70f547ff52e18cb21ce296fc3b51a9d4b765f4871a931726ac4c591a112394b6e2ae854f08e545ce1ca9172a0a7414c0ed4d598256356296cc5750b314b5e1fa883ea5ab01bc7f74f3197aa0e8c1df8f309f970fd47e54b6196c246845b652d39082133a968c56b09a14b3e2c78526a59b01c423947818f02166a965c61b0b9d4b1659d91a116854b064fb84729f1b3e3429251b78b9e09d48db52a98afe3ec294cc633064d49ee1db83ad0659498e09b81c8904f15fc41351db840e476a915d22b1bcd49762ae84b6a49315ac2654fd987c6)))) (q (q (q (ReplayFast.packedGroup 6 0x324429e8c610bae31e41278bb9179e009c2e8804d042e086413382bd87be0af2710c56b08521a5c7104cc58a7a175c2e98c6e97bb2f7424d849d1989350662c8e75185a1a5c6a04e759cea30b2659c701191d31ce6398cb29ceb0b049244e3780ca16d47d142c185823e82710c7011a7935f62bc905298ff31fc24b8c809a1f14f41e383b5054212f46ee4c538a7a308a609c6ff18b126ee18a8b08934321246c8410f877a0f0c36283611f85039600a858b01ca043c1de83b503ee304c6ca841e821f00540e7858b0ae6268406080eb021e3d741d6841e9343073c26084f103bd266e89c81da931f0dec4d5498b89e213024b1c46d21d125361df83b106550a261088288923b00540569018922f00540598f22909f36a467c81931b1117b600a85ed222118ee008900c84870e1c6ae401b8c7619ac3e6884e802b090c00a801a91f709c4220460385f237b2121ce370486180a465c57522051cde2bb898f0e6e20f2433c867105922de13882db05a522ce1e7837b083111ee1c48dec8883103c73a40818b220b1a00dc081003611ec37e8e208103258c12188b713363c841218917080622cc0408441234e133c4d08575018a14cc88448b79e42232c48e8081088223ec26580c50b1e22dc2ba839e919715d471b84410102133c07080c50afe3c1c4a6839f11963d5a23dd15b08f520f61e98f1c8eb703143ad4243848620f43be8f5704861df42208081099e038406284cb0af620444a6cf071e223cd489648d5880a23524a4c3851f2d249e2bf8bf88c1b100430649039afa4a9477a4859880e0b6442c48fb8102110426747c788121f1a477c0b9054120f612183e50e560b9c9398081088220f42dd88ef0996163c8ad898a91df090c39582e71db923561c28d66912f100c41f486fa302093412d8eb085ab0b546fe478190de25241258d0e8a431cac319870c888710047f4443f81c20b42121c441087e110c121808d0aba12ca121c24321523c6446a4243887e130429082430885061e0c3898e8b7718cc35142438882020426780c5234e415421f809b048623ec85480f1096a16ec31989bb124e240c62985771d5116ee78c88968a4319f42dd44438b7643cc71b8643048623ec2ba852110f61f5c22182eb1856006c2978fb11eb615ec2cc45218e3644a41ef88d48887090c47d8fb1087e25342bf857507be3c6447784bf23da190c38d887b0fae15d422084430b3214bc78587810a424b3a803c72b0d413ec60408441249137761e38fb09a4f120424d8d26810302044b1c24311f5252674b824f1d71236e07a800687170e2c7d3479587c61e52040c43f010212fa163c0dd058d232e2978ddc8103020478c90070cb2190c32f8e3711aa232c2ba83df0d1f49a485d4081a00e190c32c8f1911b61a3c348808112c615d44a4871a92c7401c32186591e32236c3478691010221c479990070cbe15fc39283f7080219d44b1494987aa0f7c4a448dba00e197c46a857f0aea0f7c33a871b11b621c42009078a12b1ddc9734f3987ea47c22e4c3f3083516ee2e485bb087e3ce2803c5c90b7610fc26084bf017a19727d8c53d05453eb62018faa9ee302340804e8d87ce42dc37f8e8c9e73197425f4e3387ce10aa714c19f1b0538961b683cf251a357a4d5d2d71e72441a45bc9ab116d38867128441087e38847198e289ebf15d498249ab8a6626aa296c57707a614b223dc43f08f6389a7abcf1912053c4678c88da9e0f3c644654489891234a2781c3751b513be639b84189dc30ddc10882f1246d336e360855719b506b603b81ac9d9b0bac40940158aae005247dcf1911f638de21f80bb098138b68948f6b21751e561c2879493630f8c4d84e2b87aa4252711c08d039134ae7af81d893630be41c2832e92f3102485748e185d610c223dc4411c5e466c23d8e3e919f10047d542d599fe09347034223a33e4c6a00ac015003610fc221822312f23c647ab88e0844734ac4d883d51e32088c16a88ce9a57006c21f84431e32435c47749b1887e110c7ab42d586f23c72111cfbb003610fc221822305aa3d5c4d842d584461f6c79d84430aea45e4357900684471f6c79d8f191f7610fc22188fb0aea45e435784f8802b3c647dd843f002a23ec2ba91cf0fb63cec8bc86af19b500561ca8d2b22a21abc00a82d50b7621ac1114d2b9f76006c69589b09c3f1d348e74d2b811a498a61fc57f213123a616c8f7090a71df432e47919dc23b32301cf1911d1170e175903e8037006c301847f1c5a466c2e1476590a61d940664603887e38b42208e1e8b87110421f85c31e0a125c78045c3890a11fc784438180fe0cf43c8838088fb1cbc71e401b888238ac21f8603003611d423e85c30b7610fc31a8c3f01ea1a549604c3f9daa11dc76346038c063c1c23d8f1a8c07120423b8f0c80bb180c02e447d9df211f243fd27b1f2d1e06220844310fd11f6220843f08fa34ac69984771a7111f6220843f08fa120c2478f0288fb110421f8f0708fa3c422b6c58107f61e02163c40f1e7d090e78c82430ada419c1634c3b8ab23eea163c5c90b861104221858b0ae64924266867b058e30b22d0c58b0ae515b60e788ef0ada44f2121c441087e388c71b85a1048630ec23b8c3e9c6f110461e847b08ee466c62545a19f5a388c2218e2d0b4215ca716c4411c5a466c71b4fad9c46) (ReplayFast.packedGroup 6 0x1fc214ac295053a0f2a31ec33f06763a92314cdd7067a370214dc29b0cb9189680a90088c371b6c0ba91b089af120426b8ca5209d025e04b803f0029078e79f83ad03c516fe2df838905f217042da82c08c2f0cc458884c68c0f18f4309807e8bfb0fdc2c18f410a3117ee26182271bdd17de1ea92568bdf46ec42683a28bcb161c2e745598eea21c42ef40c188a6030426040e59fc2073c2c585590a92156c01380e50ae622042669075022210348f345df874617468ef91288b9f100c79b8f33225a1c94062865f188916de0b381711239005600a8d94801f0054007456f802a46da28dc01522c113de00a92be89a700547a8444d802a392a097c015025d112e00a8762878300548e14383802a417a1c0c0150ced0d6600a866c81d7005407540e3802a038a0dbc015036d0d5600a9114869f00545f6434b802a2f32189c015069d0b0e00a909c8583005465b426d802a19ba12dc0151959086600a90f6842f00547c14201802a44120e2c0151f0902d600a80b483770054303410f802a3f4a03fc0150b9d008600a8020809b019c2518d4f08e500ae1c48f96804f096c0878027185a310424d80f5178d009e013825b0376013462c86f30dce351c29e802b0826309c6118c3117e2315410c8057070100ae3798cc50a7a0f0c1da832d077a1b9c1b08d47184e308c6188bf118aa314410085fd0432015c19e86a700fe2dec4b887931e8e473c3c68861108e1f6c6b9821504d618947ba802b1051043e013825b0376351c0268c59184e30c408786e718a9061e2ba8186837730b4013804d038a06ec12280f509a506ee01381bb0582316412d804d038a1bcc29e82170c3e0b0c688900304d90b0e29e83c3076a0cac0df8c11143a2f1c0c98bfa84db14f41618c9f18ce32fc6608c0704da3172161ccc50a7a3fd442488470f1a3f1c6a28bcb17a63ee45e041bb809a06ec62c802704b6013427a86f3038a187c29e9003187a308c61b82190bbd0b06160802704b601340e2861f197a0ef41e1806518e621a402742c1804e01340e2856b185a0b0c1ac41c587860ef430d92cd0a35013602681c504b6187c01382c10e164c2c2b592490ff21332160c01504121c4c388856b0bde34bc7e984ca809f16dc1b18240809b0b040e2825b004e14f41898c69194232bc1a583550ea221241c186171836013c02643838a7a31a465082590bae443c66b43558a7a112c634434b8a7a31a465082590bae0d2c65c43138582096c013831318a6175c1aa8c9d195209642fd8ff51092211c425878d1f8e1d4c7dc87f318c6301460c804717ad0d566188c3d04b2175c1a5cff508962122189c015038a210430d820904b6187c0138713103a1b6c3b1870a809b01345f042c184b60714160831317ba01360268c8e8627187c69b42c1890a125c65a849717ba0134646426d9f223ee20e2c25b038a2f7413642bd9ed62f62136c25b004e14f40e28d4718b230c415e8be118d23204136810f05810af629e8d47178e309c61181a50dde043c2eb8c3d18aa185c1a541c598b230b45dc81c4853f0db490c41c5804e31640e283b50ad60ef42158d3c838b096c0138c59038a314c2eb82bd053e011c3708313190e31f45ff85f91f721e344248c7f0c510c4e618829f008e314c62382bd17f6175c7dc81a306261e3c3c687c910920e0c6c8833d092e1b8466642c18dc2335a14fcc47184e314c15e8c311822175c19d805b089a0f0414f8793092e1e347dc8c3709ee30220e2c25b004e14f466281c518ca31a462f82530582085c0238c1500b60a7c24b8dee858314f46328c5f04a631a41608c15033a0cec3b641c5838a0b062b7804709f90716013825b038a30c416082bd198a0d2e6138d0718210b063898cab0582184c33d82db1fda1e6a160c61f0e160d9c07a89f6838b009c0e2825a857b09641278c7c838b333c61e8c31188e309c0e28c1084330864618425b989630b412d8c5884db14f41e183b5065a328466a82571375096e34e825b0bca30944f9924884b71bc437e8da084730dd48f44219862a314210bc53d042e3194637831717f9085e60583150632300a03ec6112321013612282c0804f31645f280270dea3312013cc0118b235045e78be504b608e4613805106d614f40268d911092211c425878d1e8e1d4c2e883f90dd231c45de80270432085c03e82f1252e1efc1a5819b0e02335a026cbe51a822f3c600825b184e268415e826d17ca350461385fd04021e340268860857b35045e78be51802096c49a426d9a822f94600825b0d9208e2026cc591a82304c1aa8bcf17ca300412d8c270bfa14f4314884710963d1c3a985d10cce09b46658c6d1776009c10c8217009a0af212dc53d04aa096c62f423998022f945e78c59182635041aa853d0bee31b464285d700a208e22fbcc0117ca2f3c62c853d18c201442fb8c170dd231c2630cd41184d17de2fb853d00a241447a3884718ba305c37a8c6e982f175c11c4c01978e31646098d4106aa15ac26880f518592f966098c4a979f31646098c0119221c042148cc90ad6334c24c8be50b462f3a600cc590e02339a5e7c72f17731a6c3cd43559c4232446468355092e32ca1aace21191a324429e8c610bae31e412785fd0cbe1bd437486291926325442488470f1a3d1c1aa90171802305c023884b0ea6211c7a388490f1a)) (q (ReplayFast.packedGroup 6 0x824103895511ae08ac4ac82e911a6084462d929692b31ce4176495585b60b8c6084945919a250e1048207177a3f1449fc6ff1c2524961ea8f650e3124868d98e468e7b08241c78be511e2083439e88c70b0a0f54103917311ba24840a583f517fe452a490c20906ca1b1486949079bb20d1477b48c3978e354245ec5811f65229e2ba9178911f44b490a90ba81170454045484597fa1f6a3a4c2090416103c60b471d8afe1c92370c2670cca0d0231ecd831bbe0c646dc44438c8631aa210c5751d290f361e68409080a10841d6820d040e0e4c196832b0c7a110c10486290dc210ca31ec1150d5e0e4c00c801f030a1c7409b903b0de244fc5ee46298e9218f43148dc88c7b0d1431e8e968e933b0431e8dd68e3b006400f81af0309110e1e68421080a24c41d68209041a081c1c9832d108a1e02210c3cd080e229c221893f084224a2221c3df114e407444783cd080e110c4ae892d12d20bc4108836f0e922282221c8a708861086115888f079a082475384210e3a3a8a221c8a7079a10244828443125d1c76453888f079a101c20483ef0b96171410482070e561bc433d87810e3a2412453c88f079a10141048207128a25bc49882111cc6397c21086f10f011c762e585bd0cba40740e68587114e2484178871c914f2ee44ac86651dea1bc4779471d87b6172c2e285bd0b9a099c94b87d5110621f44508bf92135110e44781cd07b60f341f782f104ce1f5443e88a10b0e110c80e872b0e3922862ba92e8911f241c46183cd111e40ec202840712be102400c801f030a228c0a88dae911f22f44838581118615d41e6840508120fbc0fe8019003e228439190bb17f21a9c2ff865f0cce229c359903b030a2494455888f100224d48e3492584123a9c1a28dd8914f241c46188bd0aea0f34202896f130640ec2dd88a712ea243629b93049143241c46188bd079a10144448789114225bc81d9083114d22864418777079a1014450903b115642a427588e2914322243c48883039a0f341f782f1252e40ec84188a0920f230c45e8575079a101c202840907de241c486891112160f7c2bf82f104ce24944a188710e36190c28087251106325c94b4943992e1f2a492c90b120e172c2e285bd0cba19ec49284430cca192c66e48c3879a101c20485cb0b8a16f43958fe30cba230c4838925180a242a461c3cd08421cac45e8575080e0fbc10385811186250c49f895907b62fe44418f3b0e3642a460c8c029187172c2de872b0cba17141e68fe3117a101c461895d12432f3486f898291871abc2e585bd0e5619742e283cd1fc6101c20288c3132e308c86f895e918716040e683cd08421cac20383ef0b8a16f4221896d1d5a21c4799872317a21b144b2854509c2402431a870a88870bc41ef83ef077a0eec94b844311062f446a789b8917b40741e68407080a10241f785cb0b8a16f42e689551242264c4b4897f039a161c17883db0e3a1cac221909a8e3b099c17883db039a1f2c3ba92970f7e1c7447b8c0f117a05441b88347045624e238ec579189a40ec45e45018cbe1a821e6cc2d079910961c9842a879b08241038c1b079a230c1f183e7084a140437c8fc5182914061048207182a3f1400c8013011e1c7438184ad0a01304660188fe884b0f3446184252075230e105820d18211c76009801f037205221e6c71d08560f341f183e71186250c5dc8863086625644698209041a081c39686e512aa0d844a283fd183315fc2bc8c07110620b4609c7250d02166a5dcc209040e2ee2461cc1b08560f9c1f1871d183210cc395820704121e042e285bd0026007c31a808d0292230c3258983182623fa60cc71d183210ca611c64b132d306e60d8e12982b007c0098149119a30544974c1b8e3a082c1068c11084a0824103822312523066325872b12791c76615871d1ec5305e06e82cc8e3b1c7410382091f8a172c2de80130032305c7078dff177a197412683970c66023c67b4c17840e379a38ec3e707c624a449788cd0026007c38e8149182b226c609c11f1b0d1c762e585bd040e0e5c81f865d1c3637d491583150e39304661583ca98171cb48024c098412081c3c3c78719e6380c1268df2980f1ddc79d924125113016332864b1dd9300e32588d298030e5c4994bff86f223325fec7771e76177a5fdc57908064c02337c58502a619ba5f8c37d23c52fb61b7837913092f960ba881897c30f6493c45258a4a149c362814b21192f7610482071a0223325ebc87d0e9a22ca5e9c5791c552f3e360832c979b192c4c14bcb8fb2157c8354bbd977a3822461c64b11852f1e1418de6978303148964bbd8412081c7c08dfe97770bc494340af881609c416981cf07da0f2c17f83010bda02bc05f802097731e04494431385f23d4c388853d1bba0c4c19649bb8b1e118c26645a78b1a169a4d0d01d174615d48548b9701760fdc4b8cd0d0ff124d60a985330519220606f907490d3197c26748618a66054c201828c909b14cc2cc484b8b26212679f91a9069d211e29987208ff30f54847841a8fe7118c96745ed84e217b23e4c271116e0b6c2f6c2cd1ec217b41504765872a070a335c7650cd51e3e1e98d2b10791db63bb8f3b24c11d8e08a93128ea713f488984f88ea33cdc2cf46ef87ee19de1e7857924f119be1fa91ef03d919b63bb8f3b23763d6438c429d87ee) (ReplayFast.packedGroup 6 0xbac4c98932932f0824103869b0d3221be43791811ca60954748499381ea263e104820705aa1a743c3498d9e66249a4c2cf2502a244ea22dcf331e6e161c22d81ec92f30bc43a149758aea1fe22a0c7d90a4f3cdc799922708b7424c5ec43c789c2150429443c589c215147ce90430a4d06de17181b685a718cc01342259622116a0dbc6751306163c4bc80e109c2151416881b7103a25d482641b785a2151436d840b1f3a0b4c7cf822507620f141e381b6930713842a2858f08da336249fc93f246506de13c9251036e112c318870a92ff0f5411c49798cea482c1dd83bd1a9d25d640e8f8c92e7041c02a873092df01540488dba91a70bfc86345e78f2e36d42f382071b2e183c254863521da15ba3e4c55d03911c9e27185728c1713b42b943138c16179c820423d87be3bf438d410f87ea47c45e592fa815f102c16d90fd04e20b3411e810f015e22dc18987c90cbe30ac1e583e50e4e39dc2b290ef12de234c4fa89f112d227e24b7ca5b14c20fdc2ba92f11f55234e2bc88d3160e2c3458583f70a663eaa469c5790dde313458b88d3162925b646984ea92d30fdc2bf92808e4f102c16d90fd04e20b3411e87c9021e30ac1e583e5015e22dc189865f12d22ac45838a5b22c625b44fa84030b0e052c1b186c50e4e220c3bb9265237525b620185870af2047c9809303223a2c524b4c96908160b6c87e8271059a08f43e4922292d3102c16d90fd04e20b3411e810f015e22dc1898a4305b609c4557840b21fa0b3411e87c9116e197c1fb86ef24ee276c39291270b062ad24afcd4d098525267428dee821f0b6c3c98713081622dc13882cd0e22196c087494587822efa3e4c40b075e0bfc18080b50f910c4e1f4831292430f4c7d749118db6490a47fc3d5226523de1e987d90fb63cdc3bb859f032e0762477cd9f03263482343c4010d0d0a5629e8294892b0f3c4c7444f87c625e2018c031089d12362468494844b0edc11248ab928a3262451c37124dd014617480508fef10144a441eb8b0e07aa1aac3b906a91e664d08a968f2f179c9264793876a37723c6c53d18e91d3e1eb929086130f7418446ad87c2498219cc2b506710b0620582c08b9b0f6491f45ab8b063a3a2b7c3590add169e29e91aa8a470f7c8a9451f8aae1d3a191c53d064514461ca921e86ab0f1c1aa445f9a9e00b40ea81d308de2474010833b88ae1302162c3010d590a9627085430fe50a6e92587d8849b1f644594237804e353a11ad1731622336a10acef90b31063e1fa8fde80a302f48b84045817a0a92012c3ed11dd007e1048e07040e37f415a8e131ad60ba407a80f319fe354c71a824d00a200944948e3f05061a64721401988260ab433e8c5718b2172c2e2820b041a00641e5801f0cf6391200fc5cb0b7a19f47098e350d020a6c7214019858a19941048e07008a391c00c8345046e102c2d38960803336bc10a8e1d003208d40c7401986a6081c6fe82091c0e0b1400c801f11ee103c0c28c01036a093467f42358676169a10ac0451c8e0b141048e070c02081c6fe83ef06d6092c19e82350f261e5c3c68823046e1034205890b12c2489c0c78f370a062f943ec86d1114647c445985ab042908de0228e4712be2614288818e808b0b141048e070c02081c6fe85c50b9a22ac22f83370dbe08dc022921688bf0b1422f88ff11ed117e0c7833b0db6257a19dc3d5058a08247038601040e37f41f782ad081e102c2888e47115601146d78237067624447958bd8846f0b1498e8e3f0d0638d2022c5030a3e148c71e8e2f00be08dc3cc87f708be01142428e3e9157093c125931d1c7d1446205840f07aa081c6fe82091c0e0fbc00c801f0d8a1444490833d068a10646d787d9030a3cdc0da8cff049a489c48245118816103c1ea83ef1222144489992268a23163c362814b24d5063e1048e070b8a006400f85cd0b4e103c205818f0dbe36bc7238345131a24440a9850d0a2222ac71e92db1c5d169e49682071bfa082470382c507de092c71a8e130d020bb43d0877d0b4d0b161628e45058a23ac2118e10858b25a447582c492d3172c2e28fe2858b384c2e585c505891f962e585c50412381c3f28e0492cb0bc4957495d87ea447c6af431f86da0bc418f495987a64c5a4aac3f7255125165f6897306e625ba312c4630c4923fe205898491ef269c332896091e30e3c8ac418b8cca458a009d0750b8a006400f80fb099e004c0c5808d08e5004e009801902de118c04748eba03a1cba471c209040e1e1c37f82228ee3047c1be87708b671acc35885b291a71ddc4168846918f14345ec48938a621c82045c6af01151fa677e8f548e7b15e41e9841b0e7a3a523b1c3f525f51bee19986fb06551cf635787db0ec60cc213ec1cb0fb21f6c3e5877704fa4b9a2d3c73d1126234c47f85a711ee1fa447188cb0a5e14dc29988eb11e2138436d90088fd315fc2ba83d506ea3c943f487d90a5e14dc2998f3311d623c484c84e10d8a40222d3c7290b4e231c2e7c3f507aa161c2e78d7891bb16342a885a291a7407447b85750e7a224c46988dd06f610743ed8f3b253e190c39c8c0291a723dc2ba873d0416081c469841d0fb63cec94f8643180602f41f482a891a7224c1bf88cc8e7b1cf44718413040e45cc80e88f707aa0fc446e836d082e25142ba87db1e764a7c466864305e2))) (q (q (ReplayFast.packedGroup 6 0x18ba009c89d10b6232400985132392239242dc89d1152407447c857d039a24bc42d48a9913a40742ba88f88a27160c21e84390a2505c60b381710799227642880128c5f073421d843d0aea1cca303d2a10272078486e83af01623fcc161801f075a155c28ad16b03e5004e80e8515117e22542ba901d117e181c36788ad203a22fc2be8beb1152004c458893d06f222722e5c0d7081a07cc0bb83cd0b961f0a06bc0d70c5d1e6e21e843b0e8f07343994013a03a22fc5f588a907b615f421e843b07ce10140098899039a100c3e9892f111221ec4158fbd0e4a1c6c2cb872b0d022312009c3e70025181e2be843d087226443038747074e435228ac51502a61e6c464815511ca103483d493d8aea203e1ea880e8f371e6c2be851502a60554854893d086e10f421d857507aa1ccc4078c331886065427a8bf6927b052c48a8933130d20be1e7837b101f10f421d8215074e1cca28ac79b087210f42be85150e8e20bc96c479ba03a1e6c47c47c38376077a3cdc583203a203c3cd89228a33160c1fe86cf02aa14641b882f10f85203e80e8d75130224e44d288a3132a10341bd83f70efa255c2c1843d08722f243ec880f20f6145249cc3e70812004a225c3e70812112a499c59301be35ba227c72b089d24c61758f7c8a270ff436785130e8e4352497c43d0876160c3fe4607887a10e4303479b88061e6c41f45a58e5a1692496c8e710222322494c0d103764342045cf3b0eee46ec0458f4a878f16241e3446f9a9e13840ea81d3123a05cc237904c923b080400f845709f5245e22b801e91c723cc36788e28ab317942ac490b918e1e2a482c6db0d2923ae1e983f3108a106a313c0270ae5181e303862691c710d447248d78b0e1ff2466c43d0876160c7968bd091870be40c048ab9b6e190c78a8fb49137226c38d4519887a10e436785188f17073421e843b0ace1e2c0f6479b8f0a1d1c3cd48a180ce007a44dc6431b6d223628690d29097023407d48498f0644b241ac46311e5208621e843b0fcb387c2b347e18bca1f623cdc43d0872054c28a47498b224132191c3e31fa90a4e14983228e7f3bec6a182511d611aae0e78463046d1a560e7854509c2402411b4607887610f43e841b187c206c22ebd27b2359172e1e6883501310e961d282811335172632c88e88b8b0f444aa45bf9a3e094475345bd81ee48322dbc7e10fae1f6479983f70afe15d460989748027004c425456f8026251222fc01308bd025e009809689ef004c2db44d38026181a226c0130b7d112e009884881cb004c07243cd8026245a1e0c013123900560098014801f004c0074383802615ba1c0c01309ed0d66009844c825f004c097434f8026112a1a5c01307810b0e00983828583004c1c042a380260d62075c01301d5038e00980e284fb004c1a7426d80260d2a12dc0130585086600982c0842f004c136420b8026096a104c013043108060098216838b004c10041bb8026071205ac013016901fe00981ba8043004c03f401f8042004e0098943003d081e2008f42831f02ec081402f89aa128200fc18f1266007c009820b040e1d24017892d07e6082446680251252099c8f88c290fb63cec74380bb07d6230c949892e8413063c499801f00261d2449683f3031e24cc00982070af240741048939125247c46f389750fb60a0c84a402f8026082c10383d107a624a401288cc803f2414009820b040e407449c8575005e007c499402f8026081c1fa8209125200bc46687f90176230a017c3f5041224a41ea83f50b02004c1038de71d2a106c7d7931704fa23dc017810910e908261ea8013040e1fe420d86430fb6476c94283ed1199063e009820b040e007e1e6801f07ca1df4151809b119a190c787401f8026082c10390390799006620884d2802708240c7801f0026006449942138176164c0f1c0df03c5006649e85cb0b7a006449682db12521974658420d8af21fe2104c18f002623aa0fec0bb0989063e00f80130b9616f416f82e5215224f4494892d0cba233432583df04ce1314894809b1ff1013679990bc803f004c2e585bd009a03dc00f82e50cba131200fc01311d6007a026c8e3003f0824103801f0412081c16a80130b8a16f4026810b8c6a12b4260404d8412081c6fe8e3f049e381a00fc0f705a9004e00981cf0216063c2e280bb098a1304348899725a20134267401380260bac17181fd003e258446b8579041a25c20fec10b01ee263a00fc1fd021608241038e071bfa007c1278e450d2a38fa0fec69b0f3607f2106c3f307ea242a0fec69d1812042a009c435102a042c0c78207131e03dc009865f0d2e1a543f28dfd049e38fa085c2eb05d20b8c1068207125a24a449983f307a2042c0fe87d910e2105c1b58815086a0eb449888ab065a0dd4357889b1142433c49c41fd8216164c171892d05d224a413382eb12660f440c781fd22fe24c20fec435021707f408587d883fb0bac49982e912520f4417185c91259042e4c9869d120a0734171892d05d224a413382eb12660f441f98f371e661f2c2c383f30e4a199c5ec86ab0bfe223410481fd040e269c913834301920ad4063810b1bca380c2eb882110021cfc109873a93272414175893305c624b41f982e91252007c8f887d91e6642e20c7c9a101be031417582e905c6264c4948905031e269e92791f09343) (ReplayFast.packedGroup 6 0x1400989a507a60fdc3b28418816300142bc80b1203a161c2c189230f6a26d2058c005203a004c4d283d307ee072c21e843b0ffa35e2009c0050af240740fd88bf063a2fd44918587000a072c21e843b00261f4c4388889072e170c4e08bf91eaa02c21a7c1751032186c8ba83c4863b40740fd88bf000a072c21e843b136a160c18e80130fa621c444485c313822fe47aa88cd12d6255c1c58994863b15e400241fba03a001440889230b0e100c0fd89b502a615e43c541fb800a15e4002901d1022248c201858700261e2c3ba814b02a231344ca898103c31b6c46a40e3871a218a009d01d0026204449140c18a8e11ba058c9571f4e25aa009c1cd087a10ec46b4005a03a001447c80e303f6248c009852f018222fc0f083af075a43747f992a101620f3416185148183001480e81fb1246038c47c80130a5e0c744da8535135e484422884e5098203041e680eb08ce405218ed01d000a23e407181cf23aa260c1a787131a9d07ee0718005203a23e418e83f50736001480e80e311f207ec7b681e513020ed4126901d000a23e40e78f3725ae353c4da439b800a407445f901d000a23e460789a501c6073c009852f1aea078486e8981076a353c4da8e25132a0e3c18fc17103850c7684589a481c7038c0fdd01d000a02ec47c40e3a03a001447c80e31ee62692071c3f7203a001447c8145130204540e780130a5e0c7449180e312d607ec4da84e10b2244044ca881b0fb61ee418f86af23fe189a0fdd01d000a23e409c88bf002614d47da89ae81c7001480e88f9027222fc0a1813101c6103c90d81fb136a05144c08519132a0d2c0f941fb8b2208240fd431d800a407447c8145130204e445f80130a5e22cc24a87d9136a09fe2708bf2847b2f5c94f40058aea001413f8901087a10e411e88f3063a232449681f911c623644408665029617f218ec005002608f4479857f063908f62bf800504fe240411e843d08761ed446481cd08061f44441872517f21d1c46c427f800a004c21b827f11da009c29881d511e509fe21b83a704fe0e6c2518c3284ff0e9c1cd84370946389c002872b04fe239a1d3c0130c6614bc22884b0874313844dd9211012e3ed21cdc0130a5e4a6211ec005112a15fc009853311e6138429b88ed0a5e08f44648591220223941fe883520124134362814b0e4622143e08bbb11be1b048fe423d800a004c29988f30a6e439c47641e38c9608f2002c01303c600142988533073615d42bf8005063a14c42998437123622646078451122a30cc13f431d887a10ec0e68f2d06390e6e05d86071f6a22d2002c57f0aea10ec21e8005123e07343fe88710efa25441ef83698e36002632181fc800b001449c899e800b0fdc13f8369117210dc6198009000a35d47c4813912f625441138bf7183e1084108887486d310dc619853708a226a218ec403121509fe2bf85751041078e0f181cf25be07820f1c0130a5e078c29b857f0aea10f421d827f039a100c3e88883063909fe2bf8575087a10ec13f839b074e0ff43fe88710e321abc1b491ff12350da68788369131109fe13f889d1aea13842bf890f1236163c23186950db6244c1b882f10a4909fe2bf827f0fb23ccc18ec31d0e4509fe6ba827f06d225dc459899886d3164427081cf06d2475420f84fb076a13ba1b4c59109c204c40a1836918f6082400f846b0e910da62c884e1039e3cfc1de857284ff243c459891483c73a1c85483ad1162078c44c8591235224a479f41e38afe15d421e843b039a1f920d4c65f06d1004e009862f035215d413f81e30742112c42d889888970e842ba859121e222b423e844b116111f61fe857f087a10e421d87330fe2203c6218c39067e147460643a18afe15d421e843b0e66153c62141e3a15215d442d827f074224542c880bb03c50e862ba843d087615fc39983a10b3220b479d8719106e1d341d387f10b6216bc2d6882f1e4a217435a427f8afe15d413f88b921523a1c4cf83eb105e25ea13fc5130c0e247a0d4c62f002640744da827f035222fc80e8c0f0a8e11f20d4d01d035247944c08371120a26523b2c37f127509fe80e89b5035209fc60788bf0eca2654202872b12611d9680e837123ca260213fd01d136a06a44d2827f12461644461898121e226541ba8765117d230e80e837b06da22fc7a4899484ff0f541fb827f018a44cc896427fa03a26d413f87d9238a030c4ab427f8b0e0fdc79991eb0e4906a680e81a91246161c13f89a521420f54454c7d9241e3cdc355c65f225a0da606289f6863b1b1434a427fa03a09fc60788be84ff422c80e81150352248c2c3814513020da44ca81cf0a8a0e346508d4e835340742c8831d07ee09fc08a8591203a0f5420c87dd0ee604e445f81a902961514355904c84ff164480e827f063b112c4d2427f89c240741fb91d50a8a4794357910113020f544ca8419124a0bc43ed85630e861ee479d8d55063a1c5c13f89568ecb05bc2a781370ec922762c8844a90b710f421d81cd0b021cca317d01d11f215d431741d59a9e117c0ea81d3186a036c48b479b81c2117a3a3c65f01c227da317d01d11f215fc21e843b0c5e1e6c3a388c88f37079c496462fa03a23e42bf879b1192004c479843d08760a74399880f06d618bc44a882f06ea237c46188e48c5f16440b78f49181a0cfc47245138b02)) (q (ReplayFast.packedGroup 6 0x18e441147c388024bd43ea86c70d9620022e5c277003d0d2e1f18fbc84fb0bc444c41bb85d61e52068c0d70b96034413e87c303760ebc05983cd069641da4d7c7891112481a426c57d109922661fc8898929b0a3c4a649a98a6608524cdc40f1335200639d880087530f3c108922907520c6a225c389089522661bb88988a2f1b3c28b49a787ce4c1a4d2c06f1f3526861c68fa6933f2d947d98ad0925f0f9c497499b81ba40a45df4999902229424cbc0dd132a2efc85383b12051265617580e293270edc5ea44a38946133a386c70d06c60d84316911693230e24498498f87fe24d21c2c38508c10e961fb92a307aa455c1a183a52251167626a859c8c370fd430d46d793121f6a11dc3d30aee16041fa823b0b32085436b828c93133cec756498787a2186a447c2110c96397221dc72b05c2101c86d843b02851d467998f37244e223c0a59164828719d417180e1217d04c60a1813107db034c06c801e852b102c0e783ed04e202e416d8295116d1406321850084770f4c4c3823b220e1dd40ce8750930f3c9c1e9823b0346441a4c2cf3914cd26061e88a4492f7038433a90be92ef197c21f497382a20fec4a2497187f24302290c54b0a4125be08f896b82964c0a290c6db0a4125861f2892f85ca4c1a290c38d0a4124064ef8537159d23de1f0890091e7195c80f48e787c20f6c52448678b1e43aa393c40113bd1b5e0ca88668a871a4c479424991ce0922238c6d708e10e862a183a080831cac020434f871e0d3a11dc57711ed016e02d823a8b8f171c4974323880a0c8a2edc7110e4d1136205844c8063176c018495787c2301a3b6c3e10ed910561b6841492ab0fd48a5423b8c0a08ea4a8c67108da3f92491c57512451aae44187830d5642ea4a2c11f2605250e1bf8aac927b0dfc52b493b854627da3b4c769001524c61f48460922b0f447e64625922a1b5c312492f9fd6134a496c3db1c2d24a637487010a55248e1ea821488c33cec230491f807600e44a691948183163c01380c08b7f16fc761491b91e2465a230d05908c1245e33288ce917f135445f491588c600b4231858f22ce405430e491388aa13ea487ccff1c3a094470347f382d21fca485c2452399234e2c780c08dbb2f644ef42c589ce0b120bdc17b11a50b1636e82c4920b3adc76f82531d391cfe70c873f04a6466239fcdf30496380a12ac6531b6d04d639f81351a4a0954755490187b62a3216cc2d904e20f9483688e8831b06346708cf9034633ea47cc983209523ce7f589f28c3b43fc33d447188e2018c032852b0dfa18720f0c14b03c123b68d3802691cf3e8437e8611222e40d2124cf7f0dfa1b9430882490a551fce2a687f291cb00e47fd48e3893a124469448df8a8a09fa02cc4e10a8a016212dc6a30d4218b412d46c3854611b426542438d86090a462cc59118913c62a286c109c247fc27e84f109f123665f3883691af490441648cd8e121abc8bc485d905a20dc3a6885c919345b489648c598ae353a461c1d323e922fe2c08dbc8307060c0bd801e91730fdc4159155106d22d638490870e5d194e32d8653004122c6831895e915b0fdc4594135826a1cfa44ec6f30e020cba244d0e5091a1224780452989ce14a214fcd4f1f6a009a121c45509f105d60ba824282e70f3c14f416982e605a244cc22b068d2256270851e82d305a400f487585ce204a126cf3704990c367ba83cf07e6099c186929690bf0e246ae485d87aa4904883485b87b2076a22cc70908b21c3a41dc66504ce0d04438483990722942414cff7105120e64558af288c31ddc798413584ba487205fc135017e118241ac3f51309208e2ec86b58d6a217c40046d18da2208c400426d84da1c323f0c7e11e7100160028972905f00144b745b3800a16ca2f7c0050bdd08ee002823a90430014824480f800a4962366c0050d99002e002800a8e8300143a04731800a1cc23ffc0050ffd200600288008fef001441c4735800a1cd22e4c3f507e62b42058c3e5016101065f782e107ca196413885c900821a9235cc6b90d7e0a8a3f2c71105811d3e2bc8c4c8ac73cec94f8fc90ac61d3a3e8c37f06f62c2a278c02709e11e2e1a2825e8ecb226c5504749915628da317c4012569189e4558b488c370dd480d45fd91562e92225c2f917a90c061c2844a852b3d8415085ed06020a522dbd0c3048201bc84445b191aa4b543fb45af9e6645da2d6cf551e9e2f222b3d1891f6514961ca914c8a3b0fdc7958bf88a3300a4051451597fa4c52289c5b7103513be1f0895489630154063846f8eee11ba23ed267252d11be00283e10af246ec0ed81070052358a1a1c403039a3cdc79983430f95112e1f182f917aa0e9a112c21f1aee0892210c0050b0e100c1e7841b0fb23ccc39287230bfe10844ba85b70d621acc41d443d800a0f6420d87db0eee15e474a87f9074646ec31c809124b216ca21dc3b124e510e62db91ce886f0b641e2c3931fb10ef61d68dec874f1e0c4418bd9244e1b140a588d481630b9c009c72b24e50016009857f000a15dc21e843b03961f4c43d80b10efe0e9c1cdc1db01360e6a1d3c3e100090e6e686871a87171b048ff431d8d8226c2058c005002615dc0e5843d087615fc2b34013a03a004c4d280050af20f4c0e580b10fb21f6c497876d136907ee2c980df09a102c680e80b1117e) (ReplayFast.packedGroup 6 0x3c743ed80530efa3cec05e83cf03c6097c79d814117fd001600283f7079e043a002c05305da1cbc00281cf0176016c55b8c010f1a21447da8d4f057e236c9648d0880b7014c17680050176016c20580e103fa13042f58fed0cba1344267827905ae3ed48ba405b80a60bb400280bb07ee0f3c20d87db1e761f647998f37055a1cbc07081fd098217ac3218fed0cba1c5c26786370d6620749138bd900b6381a002c3f7079e106c3ec8f331e6e1f6c9588d5b000a2bf455592ff244e2f6485d80550bfe10f2002c3f7000a2b142d68a52800b0f3c20d87db1e761ddc2ef83cf08361f64799824d000a29c2136c3cf06f21df426b41e39556049682c8738821f05dc1bc866e800b0f3c20d87db039a356c3dc8f750fb23cdc0f187e9021e192c2af8a610ac60ea414481ef04d200a400281070ece049212fca53028334348944053828210d40298b0d17060ba470b825f0c86008c34d869902820fdc130836b02ee28842ab826c84c342442bc8a8b0176214414f8c031441097e0fe8a8b23ba45f20a0c2e900a62cdc1718b5d04ce385c5c1922f16fa050478e8751018a1f645c691eb0681014e02981d101be164c2ed84d10d220a8c050c455097d014e17182e901422d144d18b6f162e08442008267073a07f454e857900a63de4184405381422bbc58b82e9168a08444d182e316de0e7460681fd080209846f7867d082a014c323864d04be2e52130ca9d0af22bbc51993011842314c8f9425f839a0844115862f11061e745ec826104be126c366441595de0734133840107ae42c4178841517290e7613383d70cfa190c348869b10e60a1c74987a70cce19a443c839c882b099c1eb8e6d050e0e3c3d48a330e9607f43a78a9c81430b8c17483d507ee028457f8ab7039a10540bb866f93f2214426bca6124ea106a20acb0504ce3c743ec87db0f963dd479d8563050a190c18781fd1e962982050c37905c60ba41ea8f1d0fb63cec3bb87d91e6619f40508953165e2b145ec90bb0d8a199c2ff84150c861a6434d839d0e2e44a4357831914e21c1442886950a5e281c3378b4e882b07f4262911b14e10e7632188730e2e37bc35886b3073902861bc83f707aa3c743ed8f750422028413391d923be158a1cec4dd100e1ffa029c2e305d223c41c788db00a502861ce837907ee0b8c17483d51e3a1f6c3ec8f3312ce2b4c5ec90bb0bfe02843218c0d0422237c1bc82e305d2236c5bb8495142a0e3c029ce710d3a014a050cf3b0f723dd41bc856307520a2c38b912904d609a401485b30eba02821cec37905c60ba41ea8f1d0fb23ccc26b8ac5167e10541ce90bb140e2d3c32f88ed11a5135e1bc83f705c60f5478e87db1eea084426b891504223de48ec49159e3a1f6c3dc8ad316ce0bc41ce92830636497c5bb44d785c60ba41ea8f1d0fb63cec321869b10e6158c8948e7104ce29fc42883988283099c5c183f3161a48bc5be891504560502029c2e31a023e8433e8e6b1a0a37bc733805309ad0d7e471835e85170a2c1448b5c91c7308c47189c09847122c24b84991a59307e6c58d7f03363382242cd3b1ca21214698435fa5da34e20bbc35f02ee2c5a600cc011589306e5628c0115bd02260448085003d300e1ea8c029087210c6f7435f86fa0dfc5c1404f809e0d7a0a4c00d029130662a580df0c49305e03781c6982b02340814c1385ca1f12075c1f51ab203aa608c0051ac117c62f881be887f0b8c33a843e981b089c95b42ff85fe04b483b48db961e236a604c54704fd230e8f0883c83e7230c1e0417786f62c3206bc40d01ae07cc0bb80fe980f400458780f889cf03842c784e6938718bc441430784ce081c06290d9060d262e96489c28ae70bb407f417782ee0f022b7ceb91bd6395220fc98b083d139e4fb857309ce0b020bec0df0b2605f22b2c0df0b2613140bec4d10b8e1332073c0dd0aca164c5df84d102fa05dc26683c120d2039c26084530add301620680df0b2607cc268817d02ee13341e085c7098930061088ab6849b09342c38c0098072b7c4d58b8c850b48a48ef828498031d1c39244d3a1da134a5ffc5870a3a29fa4c5c58f0176073c4c54be786ea1d42126c3f5151609345534415965e2cfc0a88414849b093441f45af97ce021c2d7429b853610625fbc21116250c361e981cb0eee0c340ee4bf387aa0db42b1911893370b6c138899a97db036c00f439da55e0e743a84be7902a22041dc816502d60b0c05a90968ea30fdc8c345af9102037c0b2816b016a03e218fc5af0ea1005600a81c68273155c86e8139063d266e89b899a97cb020c00f47c9811a1f225eec12b0276007a5ebc14b233909ce1399096840b080c10287ca8e4f100c3934bcd87c21a3a5e5c3e107be27225e4c3db07c227325dec65f0d1d2eee332868e8f8f1cac3e34bb9941a1b3c5094b0b8b1a39ea583c9c706f227323a2c7452141195e31886570d4919b61f0866c84b70a8c12d4ab58a92420254bc43513fd296e7d08869818a21a24d7cd5f0cca26ba4f9c435139d27c61b689ce93b7037c07f49c19e123c6c2498d3a8c1f12e430784b29373035400f497987b625e24dac36b0e1126c608385ee91330dac85043c782960f1a2b0c575253d145e299857f07fa1b3c28b85610fe1208e2bf87750eee1dfc799882d10fa42ec923859a8a2f2f440aa85168fab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d42c08599260a20ac3018f37112e2d92329c6dd0b0206a4395839323ca194c29b8827080638740d1819d2605194e2ba84158b02166446f882a835310542ba8a1713be1c9c85489cb07c2208c8dd81a90ca61a6e08a843c835315d42c0859903521fc43018bb8882b1b74854869b0a66105430ec65314f9105629b839321520f8c30e82e5104e11843c183a7117a105230ec53707260f8c40f841505f20e9c79d8bd50c3a2a0240fc537117a1e0c360876d23fe29ea34dc3930aea16042cc869b0c0720ac1c986028d3716042ba8599105a4c141f1869b14ee0b942304603880a180a36ec57f0aea0f8c8548a470dba21342cc8ad1054a240236ec57f105620b479b844b0eda267c28b8aca8d3715d42c093050b321a6c5938b691d0220b22c8c2bb0b22283c46d881f13be0fd497089fb25463cdc799859f225a1b7485d80c50a1a197c4fb8a1291b7164450b8439141d207e1ea85751ffe277a2c8c2bb1aea236c40f823b07ea15d449a8a7d0b2214dc41345918b02164240fc58114f215d44308b6d103e1db433448db959a0fdc46d853312020e2c56848db8afe2b344a18922909710e45404827871629ea40fcb6d07162daa34ec44b10591a6e5238f5f14ed06a67d681a92211159626a8ace89e315d497142bb8c8e13c415d840d0aca20445ab4565902235d40e88b7114f21a6c59480bd0ac91a6e1f0864b030e1a6432942bb90221a74278840d170a249c4418f3b080215fc2ba8ead16621df434d8a84846708cc15d48078f022c3c7c7469d8c8e1a722b7c3e90add165e29885968adf16542b7469d89e21a7440888071aea2742403c5751aea15fc2068a9f124e220c4448f3b0fae3ab453580bd100e2a6c299859709aa203e7da8a98900f35d42bf88070b2e14dc406c38b1531201e54f84d518322a623e1c7071aae49ea3d9c8ab0eda2e923d4c76d17591e3679d877707c20e8c8dd871b0c2f026c08a86430c2d1b365e88a248d3b1034200857f0aee1a6e0fd85650cbe026c1f092048d33353c1d0c027054b0e8415246918802099c1ee857703961c847d592f5030e20ac41688370cce1b3c32687cb0eee356c3e1810903b117ee6a780a111d913c632385fb09e21a441098a748d230f4c2fd84f114160fdc30f86718cbe07ea337c37f160119a641685db8a6e1662278c6471aea17ec2ed84f1139518767568a6489e335d42788a7d0a6615f42c8c3f7127a248a278c59103a213c22edc237081a1b042bb841303a2165406f859302fa13342ed8565180a134425f86130dbe026c1fb861d0e5e414c27689b48ca7194c50988ab0a622842329c5330a6e22ac5b94133829e04cc08884fc881b074406f85932396028633885db05460714050423783a2037c4dd823682db103417c838702d907061ca832a82df15d4298889b13a503ae2a780eb027603ac0b780870381191e06f85930f6a22040b2816b099a0f04268884b20d117ee1ea859301be0fcc268865f0bf518de013845e8c3f15dc2bf8fab241e1c740d192e48bf7209c20d45df905a224a2d6c3730ea115be39784d68ac70fa42308883105a2f444498b628abf1b5492944d7872a155c360851125fa1c3c38482fd247510f636091d4885315dc490441587162d8a1f8c57d07e20f542ba8375135100fe05e865912be014201ccffb007e00e407c439d94561b3c51e438184f61eca1a0d1431bd90a2e204872b132d081e27b82ff078105062b78e550c3e2c3c6df8f8e80b73bac9568d1e800b001417290a905be0bac02d8b91166e2a2c5ae86871619016e0028811000a0bac16f90a905ca016c155842902822cbc5628a710af20f6c33290bd0d1e220c3218c0d12ad050602d800505be42a40a08f5510e23ccc1039221217a2ada103c05b000a42a416f81411eaa21e43d388711e6e15e432583d705ca2c1456982110516161c201868f0136197c40f89f71315050632592b114fe294c2008267009b161c332804d0e49016e00290a905d60b7c17289bd16a64aac5bc8aab15fa10042bc82ab0852016c07a80f301b603540a08381258d050659192ab1f6a0e049648bb5148201dc682405b8b0e016c06480c7040e050415f89f6840f0f5c04d900123b237bc3d484dd0e96203440781dc80b7099c103865f13ee050404d9001061235c2029cdef10e617ea002c00500b602f416d80530ac901361a08882800b016c0bb800500b61df454e82db16de2bbc0298baf2252013443842d78e72176c329405b80b603840028053175e2e0c5a28b17073a192c04d80bb05ae0a221cec00517062d1458b821100a61cbc07d8b0f1bf90d061ed929485af2a743d388791ea90afe2628fed09810a7e0b3926c8283236c07d4005800a050416d8b5d0efa2a2c136c57907e6097e3fc81778c861ce20a0c14103f2014c0028b370282084c5ae83f31722078c5454141800a25f456f814104be09ec16d8b5d245e05dc51088f1171a1614130877d151509861fa881b0fb21f6c79b81ef096207b212fc141000a2b7c0298b91166e0934545817710a22882126c3f503c715e497d4141800a2b7c0298b9107ea0f5420b87d91e66050459b82db217a2d720a0c00515be0fd41ea80531722192c2d68a8b039e0982087d09717da03ea002c053000a043c05e82db0ac9043e00281f900b7014c176400587ee001413683cf05b6) (ReplayFast.packedGroup 6 0xf843bb8f3b0ff6076c38d809b0c86131c558844508a22bac26a80770c42127a230c06d0afa005415d8d7508c220a41f983d508361f643ed8f370eee3cec33781cd1cfa07b40648159106623042f789d890670fcc1ea841b0fb61ddc2ba92fb1ab611a44e4466f8cde27b2414c57d13a228d45008627805e17464558a2e88c315d44c784608a3f15d44c74461909a20b441b8f3b0e9a206c5788ead157d0a1e4ec89af139d01b60368ecd002a0aec03685f507c6147c1728287070b3d9c1db8510850f0a1c2308a3f215202f455483850a6e3ed45d943858aea0b942c083e30b324c1441683851741118617283e3215202f42ba846113aa245c29b88288a3f08d415d801500da17d4143851f0ba22d444a78a05035214dc31345d187c617441c98833147e212e29b88ab176520ce2bb83dd04ce0ffc0e68f5510e221e443d87cb0f4e1d2c1778523234607622e8c5770b02166441687771e761744973451f8b0242a45548a6f0a3e00bc04d88299f6a2a82143cafb21520a1c56183e315f629441728461872611844418926850f0f8c8548a5107c2072c1338f550c9621c443c887b0f4e1d2c14391bb041e04541c985d50656475c57243cd9e761aaa059c10101fe020c1e040a99ab204dc85a80a901660f340b48083037d209e15185fc8fdb208c0ec468b8d163ab23c3c2e5017a040c1398603810e2f922a6c4d51c61025e2a68603011a30540808097038d1ad635a8a548bfb1a8435185718c5a0712292c6c12165147e13388291d5902861f0858122120a342cc8f7708d101b629280150f0e17d42fe86c11aea13c429781470266209c3f6851f0ae2028426584d100da26e2413c8eb07aa15d44ea8be90ecb14dc3b245fd8aea16046ba8a9b17fa220c3c1882d0b3217f43f688c8903f163c87684e10a8a260c12181c500420a8c41947b18f6225c22fdc58f0bf60f244694787802a0aec2fa8aed0aea0fcc40d87f90fb6190c3bb81fd14a23de4904433f8a9a0cfa20fc41f03fa1c44476865505451b767d784291301149600a82bb0bea14945d68afb07e635d4554823b147e0e5436e8b510e7b05dc4ba46dd87aa0fcc133881b0e7a1f6c1078f75050914962fa801505761b7421c85248e174bec537452587fe26746ba8a9b035214bc2fe83950a4a2d0c05e827322e6336c36081330e723e4c14c8fce8a4b16040178ead174a023429245fd946214dc2fe46dd88722bb2364c00912e91af634c872f18ad1ad67568a448cdf27147aa89dc8c9f178c38545f58d820e2c270854509f2009c0eac44503a9107e1f5841e8a4b21c443d8f370e9607b45eb91ba88a7192c1ef8bba835315dc1ff8581051a44242cc8055018e20b479d81a8867f118c04689bb0966036c06a845283533d54237415b8b1e431200ac2bb002a2b240d4852502b62d5c1f2833f182646845aa433f835200540ad8b57072e14941f282bb15922d6c2e18c1305ca2d7c5aa8575067e13545ac856d817a30520adc01502b629d41e9857705762b241fa858112b606a40c888ff0b3e07bc2b687db0eee11a22b6c015057617dc564452585760054564858103522c942928b57072e170c5af802f1d5a2d6443d90a90f921d2c8118a748a4b005459282bb159216044ad81a903220fd41e8857502b629d49518f370b3e07bc2928b5b08d222ac3bb85df16b1149615d801515922c941fa92a3181206a20adc8510351055e3c386ff05a904fe13f8774802b06a415d813f046a411c11a83e3072a15d42bf815b080621ac4b082e5002a11843c1882d244e44b42cc814b018a14bc0e181c701fe055c04180ab06b10056540864f14ee29f419f84d5002a29ea19fc57f0b363ea42b6882b067e0d144338f7f1c01135e22583a682b715fc2ba823507c60e5456a886b05ca291c230882d0b3602f426a8c15159d055e711808d022a25ac0e3413f835219bc1f4813f10d6055c0ad82e9112a149426b45638a1a167a26bc3e9072a165453b8b6508c2155c3608563110645dc45a415b87d21654397889509ad055e15d81a90cde1af41fb813f10d60e5419b815705d2056c327889514f9056e2c083e908c2220c3c187db0b3e2f0c8504157857606a433786bd027e21ac42584f10a5e165439783d5072a06448ab88a70d5e1c2438786c5263a402c6278373178a055c0ad892b0eea17ba292c2f90a2104fe15d81a90cde1af41fb83d507d215d4484857f027e1b04288852525fa0efc17e8acb137e31ac4928f1d241e190c31c85d90fb2197c3208f33004230fc2fa86c90d691af61f48acd0d824bf444a8b608cdf08d40d4417182e217c2329c5810aea061c2cc882b105a0d0c3bb82810745114e229801e8c9f468453b461d8aea3ab41c8c4d5205d005604683910c0626ec2a6813b01aa0052301c54d1c4516462ba8ffe88d301544d881d8835306a450582bb159215d4234886116b511a60d48469141615d415d8ac90b0242a453a88ab0eda19a45ac4469857606a45648b5707ea282c11d8a750b2215d449a8b5b0176180c297853716b211448ff91310d7a11a435b864f0041180e0d48a0b05762b241fa85810cde248a2c8c1a916be10e45ab41a98b220aec30181a913be1cac1f1861d142646847de8a0c8c3b1cac1c983e321520bac4e58f1f076e2f5435546038576164436e86532152180c299861c8c07)) (q (ReplayFast.packedGroup 6 0x489c362814b10be09dc1ea8561114e22e42ec8a2903c307342cc882b1e6e20b42018fab0fe244b49138d5b0c7217fc363850f0ffe1ccc04a87ce829b232c4f2413f979646f44f241339aea04fc0a685370a6614bc02c83050086078411d86c10266207c14e8aa083c3051429985370aea14bc18280430d8204cc0f08af3053b0264171808883c310f41c58115149e427c3c7413f9aea04fc0a685330a6e01640a281e10a5e0c14021829d0d820b0420582f9071211346f6877510e213e42288a990d5a2e92160ca8f11562e4a14ec13f029a14cc29b814503c222f43c187b3101a2a6a0f0caeb07162bb20a6c1e1039a16040a683f50aea0f5496c9305126a20b479d8d5b0ac2229c2ec829d1f5617fc35386390da105360f085810aea1664416882b1e6e4c140e6813f060a010c2018fab0fe2489c0a5814d1aea1b14182885f1e761ddc59d8a8f01a60e8c140912883c335d409f85750afe166441681451196111209fc059060a2fbc02140d38bfe3cec7a586a71e760f848948f4b1ab61f2c2ec8639100101666ba8145060a010c02c813f01a615d44f68a0913b228d41fa92a3074a078451640d3827e016406982c10aea0c745548a9f07ea24d218ec57504762eb43608533108e4c1441683a7172d0b060a2805901a604fc2ba8a5515e22bec1f8884715d2116c41640d3827e016418280430582160418e8a73153e0f7c06986db10be052c531837f12a90c762ba85810a0608ec3d486c123fe20b42ed8ba88583051418e413f80b2051409f857508da2f2c16083050afe11ec500889f07ea23fc2cf81ef104611a223dc24d0c4d0b064e88763139104fe02c813f0afe0b042ba840310c211ec3858a9a88f715d4430823b0bc62d0c08a86c1005e329c5d242c1828a016409f857f0aea0b045618abf148a211c1f8882d157a116e36083a787121e320f0c40b05f211ea09fc0590b2a1af202cc14500b207844f68a0913b20f7c1808a2d2342194c51f852f087a045409f91ba83c301640a283e303c20e9c2ba886115520c045d0884b26090e9e52a8afb108e1a7422d41e1828a016418e84030aea0e9c0f0853707162a920f0d305051a07843cc43a78aea051418e858106021b048ff876d0f0620b445e85990a6e2e7218ec57514aa15fc36091ff0eda19a457b4059828a016418e846d07c62f2c1d38a051392468426b89fe874f0c1402184071d5a192c4388f3b030e3cdc79983a7244e2f6428682df23f228a2236c57f138a277401784f0863b0c14021814500b20c7423689c90d36178a236c305008605141e6831d93ba15fc01785cb13cd016602c846d093e1b042ba886114de178c08a831d194e2cf44868b48893f11b402c849f080616041828043080e15d4756802f07be24d443882df23f22a4c4558b9888db0164292839307c617b417c846c8bdb1b048ff843d022a15d42f18a69121a29b22f1c57507c21fb2292c3cd00b1127e4c483a6879b0f34756405987c605142ba8059093e14945618a450d3a2132292c57f0aea0b0224fc05905f20e4c1f1846d8a4a1b6c17c839307c6178c2a28f9880b305142ba80590afe0b04561851715790b06756802f10f61f5c426883883ab13542cd405983aa115402c41d585821c4c0ea8058858343b40108305008611b42c782c1099509de24f8a3081b346845d640d38b0208ec1fa8799130e29ca04cc27701a602b404c40898112040408180d90781174630c852a8b9703844dd45b99d66345c12e8ece8aa7154c8fe44f989f2138c25f45b187ee187a271c4e30389147e91c882c898f120c78b442f8bc642ca216c5cb19e90a1e1ee857703b106a606e840f03a20b6c13883e911f602f467e85ec828b0c140fc8042825f04bc0f24043835201b40a2872b07260f8c28184331f7a10bc17383b70d82010c85987c304ab16e42da86de828b0aec00a806d035205141c983e30a060a1c20282f9215215d418e851f0b621b6436a84c7085a15f42cc853105f20f8c1c986c1065a083c1d38f750896148c4e98255139110b626b89d8850f35d42ba851f085a0a1c29888ab2342289a28fc57513da271430684d509e322ac4f344c79bda20aa216c3ff0afa1664146882b02be3ccc8c58a2c8677036c06a83c10676007a17ece2919dd051603680150a3e06a415d801500da05142998503063a16c42ba86c525e905160d482bb002a01b42998503098e21d40a2851714961a4455e41458d821cac1c983e31eda051476d8331076e0bf421687f5207a16d436f8706898f116c2998575122d116e28b8ae8835306a4036801508b613c42be846187e6206c446914888b706a4230806d0576232c29889e71aea22ac4e241a9802a118415d89e507fe22bc0d4806d0afa15d422d852f0a6228bc31991a1144a378c5f586c513a21c8c8058c4f07c241cc234445b87fe15d42be8599051a4424415815f018a28941c488cf08b6197c8e6449fa3422892230c06d002a0aec2ba884d106e1d3440d851f0aea21344168d75088b2ff452641a980da005415d8461088a06a46ba849f039a0fcc2be84f10aea0f5440d88ff0fb639f40f687771e76356c234816e893f0fcc2be89c50aea0f4c40d90ab0fb614c479d889b13cd06a64f28a35115e35d44e881a90a621742222c4450aea236442644458a661df42ba898f109a2934578882d1062) (ReplayFast.packedGroup 6 0x2f640f6850d0b31098e2fd857717fa07fc44187830f3a20b45b68b81217644b42cd8599056a125c24c8b150422098a1cdc647018202b417ac2850afe0b045428a6b07ae17ec54d81330aea07fc54c4285949a081e0998aeb0bf62ff42ef8aec83ff14c40f040ad818203340ff80ad026623ac1fb80150bf60f4c2c0867d0322081c5968bfd25461e0c2cf82f303dd081e00a820716560bd493b92a3187e3cdc2b14207802a217444940ad8182081c04684510aaa3ed46db84b9096602b434680cf09ad081e06080cd03fe17ec2c083f7058224b410382850aea11847ff4285839a0b042ba8a6f15122fa4133881b0e321f643ed87cb1eea0c3c142427f8a621642103c58114ca29ec53e85310aea07820ffc647019a03040ea83f7040e17ec2bf857703fe09fc29888eb15a109fe4758ace840f023422885550c1e256408a8db709c648420ffc6470db9075632382c11492291452383cf04ce206c3ed8f75050a084452140cd81820b8c08080ff0106081c4bd40c183aa03341cd852f03fe2a7c2338bad08b603020ffc39b019a09fc0ff8a6a84ff0e6c0ea827f019a10f42bb852f0b02116c017846b88a62daa21ec1d5019a29e4493844d11050a362c085770b3220b43bb82c1128e2cc4594885b25ee0ffc0149109051a031c608439f8b0215dc2cc891708790756066839f07360754297809908ce2eb4235863688cf14c44558ba883ab0e6c1cf80cd03aa07fe2ca872f118a22ac5a18531168107561cd839f04fe033429782ad0582165439788c503aa1284233808d08a207fa233c3dd0aee009c23385e31d5a208c1d183a78052046c1d3887083ab22ac0ea44a19156127a0eac5770b022e9421e81d4893f14c48d08b9288cf2dfc298845f170110f64158f37244e20b43bb857707ba0a1c973809f08790e6e13f839f0aee16042cc882d1e761ddc160892d073510f608383a79e6e07340a6c403040a05321cfc27f019a0b045428a6b07ae2a7c2c083a70aea192c01783cd0d1e21c454c8a9b0cbe3ccc7da843d073e133a13fc0cd0c8e2934093cabf15e215fc25084d511562baa066c0cd024e09fc1e9857723ba482404d857288b702342288fb51b6e12cc05685c7019e127a13fc2c1150229cc546826710361f6c7ba83d1050a084453142719e6e167c799852f04fe30fc2868aa8824f0334138812708b613bc1e985810a5e119c27886250a3a2cb2278c3d30b0213c426a852c88cf0f4c2c0852f0a6213c4046845109663ed423380ad0782139424f44f18a3a2caa277c271019a093422dc5810582116c5338a65088b0f3c28e420387a6080a066c445019a09c409388ab004e13c404c84ef055a1e6c4db842089e30264277853111560ab44d9842089df14bc16084f109de2e3a278c53111562e2a222c0cd04e20b042228a8c89df11ac060444591fa0ab4210420392aa143446140cd855a09c409381910b2a13c42bb80cd0e5e231410188ab09de13545a44203832203341608531040622ac4a58420840722ac59941ff888a3ed2066c3d30aee0fd42c080cd1e7225643ec87db0246046c79b87771eea167c0f79209105e080c0ff828489e30ab413882c108b6299c468842088d702342289213096611ac1004271824e191c21c8a551156009c57b853111a62bea093c2710aea049a26bc555093f48442338200888b12cc1cfc467040d049e2c08599106e1d34416877707ea0a341cf81911e72111402a82c1130a250479392090052041c09380910ed109c62ba827088f72a644dd8a9a88db3cdc7998469918e489a17ac3f50b0210a2179cf3300aa073439287230bfe11a43e582f306860bd43b7446984d209ac33542f3839a0d0c3e582f302c1116e36b8f3888ab133c4208633011a489434f84bd01f9113679d83a6888b0f3c7ff42718c8e09c2163d0bd02990b0e178836d1fcd03be07782ba8367490478e416b8aee13ba09ec13d08ae3aba0b2c3f3085104ce2ab808d253101265df813301320b1c0b58165058606cc1e0845725920122163c2c7177e02642b4816b02ca247221ecbd1151d10b65e88f2902e50ade1a282b687e318bc8d243bd8a6e14c45184089813202221d3cead153d07860c3864d03c10e2e1de844a86ab21c443d8f370e9607b479b81cd03de081423442c1846a016214ec1c9037e14bc83f40cd8aee0fd42c091f112b21f643ed8f370eee167c0f792e700aa041c04f809d024e03343af876684ef192c0c342718afe0fdc36e42438c660234231925c84331f6c8f84145829605120bac6db02e90536913882f2259051640e85d1048d04ce5df816b02ca44dc06e840f010e0b0c2de842c80b301641f48305008609c46248132827f06246d74133860a010c02c82db0b2a10dc8b4405980b204cc09f86c1028a0c140218bef1aea0a742ba852f05820c740a682f9089a13e422a82190daa49420a6c277029a14c4121431d93d214c44f342c18d82114445584f913aa271422691a1139d0a7640f80588433085c17c8389089a08640e283550c81090e4ea8a05074a28a20a6ca03144e0e944e9413f860a010c0a2805917de053402c8133028a0c140218bef1aea15d436090ed09c215141218c431c76085c71c8bcb027e16042cc84030fe2061c4168d5b0bfe1a9c3ea414d8afe04cc2ba814d0b3220b479d882b1e6e0c1402184030fe2))) (q (q (ReplayFast.packedGroup 6 0x2bac970864315da0ea4578871b0a620e42138c07f00e202f461585af0aee3ed439c869925c2190c138857d0b921fe2138c577253e21ec43e87d70e9a166c40d856515a907961f4851083b7220c3c1882d08d21c82094c3d9105a1f8c41b40bf85ca15b205cc011074101fe03892e100fd014632c8051061602f416e407f80e209c417283e500fe01c4138827701721e641f282e5072e42dc8378a5508560edc2888a8d05e22a04531836f04564abc554891b1c0102e6138807107ca0b940ed807f80fe02e40f280bf01f204a41c2c0a717d9076e038827103b60c141cb83e505ca41bc1c283a70aea0f6c332868f0c8602f46a543a785ca15d447380bd124e352c82b8882870b01c413882e507ca0e5c21583bb03b60e9c13b8a770aea0f6c05e8d4b0c861c6c4388f330d322f4453e41db80e209c413b83e505ca0e5c21583b703b6144454141db84e20e9c0ed807104e20b941f2839708560ee41db80a7017a1e1c15382a1020603fc00b864306b603145ee806d20420cbc3c186af0e29076e03881db07ca0b941c28a48874f01c413883e508990e8627487f284e301c43be82710c8e293454f80710b2a15d439780bd074e29e449389170c1a22241d084d50f122f0423d43a780e20b6c07080fd011a2a6426a8edc874314c4407427188720e9c52a83a10aea0f3c1e68a811ffe09c43ec881a879b0e7c03843a788720e8421a87b50f3210b455443a188722a342fa856f00e10e7e05e82e185b6416a145c2e105150d3e29788e2861700fc95e42f387ce42da163c0db02b505b689b816c84ef0f946094273802a2d72007c27b001d02ae0c8805880870c14021406d860a01b2053c0ab04e5029605380030149076e4cd82ba815b0e844694071861602b4179800f0582170c2ab839700e2009c46981db16722d345a882770bbd076e2c085770582076c26a834f0b36385446b8b3483b70f842bb82c11666252c41185e304ee076c014811b11061e0c163434f8a621532185c647001e0b0455d80ad05e60e5c4558027158209dc416889311a62b0a13bc7771e7609dc4ab42f38aae02b4607800f0b8629cc038802714da234c26a8a6f0a6238c2038c39700e10a1e756846b073d003e0568397001e01c62aa808d0f92071c09684511f6a12cc03883c084ef089c922426387ba1ddc79d92e7178e1c6a007c0ad0b86003a111cd97099d07663108876801f009c00782c1044615dc1ee81d904c62c241d38b1c84c70f742bb8581094207fc4698b2083b30b040c8800f044607641318211015a0e5c2ab82251be237a41b78277173a255c48888830f0611a45d9427784220e5c6f4836f0aae4a9c16f8403050e03d4003834f19062d8a131c3dd0aee16045c58ead08060d520ecc223004e003c1ee8577015a16040e6819105820e5c2ab822504c608446f48df11bfa14c413b8403050e0f343788df9062e0c2c6c281d9035e1dd46d18f370f9644b413382f2879b41946f74277842213546f7426387ba15dc2c084a103fe234c5c74223815a003c60782c104c60f5c13b822314c611842ba84530a62192c52b8a5f0d1e101c16f844d069e197c1d888f884ef2a947568277079a21c42368aa084470b0411182271bf635dc7574223858202b460782630422003c0e683970446100c1f684270a622aa41a7879906de37a2213c557072e08441eb8e8b1cd21bc41b78e890f320c2c26b84271cb1135e60781d5089a2a042a1826721620cec32184cf184a12fa1f6c0ad181e0b04131855704460e5c108802711a62aa442185311082393a131ca8d14b22a1c111c4d504c5003e27180ad181e191c0078a551156003c3238af705822b840568ab904222ae457083970aae135c14e85311bd22bec1b7891115d1003e0568c0f0c8e0b041cb8557053a13ec046800f0f92071c09683ed0a3e0f5c2bf84f104462694801451f915629221f6c2df07da040227dc4fb0a3e4a9c16f857f005e293c3438ace8a3f15fc0178ab289f72b6c2bf802e89f30cec05944f1955a192c18344ef90e244a2271c5c30159116e22d90b689af0a746f844618afe118214ecdfb161e0722143c5770b020a740e381150296409c14343a78c963ab42f18453074e3c3a250c581005d116e1d8845a88d711b443844678b02147c2cc446194c6187452e445b81c239fa226c397216d0c1e3328306875315f42c08aec8737100c884850d189d03661eb821101b10bfe9258870826715fc09942f586f20ea2142c3d110363ffc10ac46d0fb104e61c78138840f18cc82e413387ee085206cc36f250502b642880d90c8e02b40998285040e0314146cbfd1091049e5fe878281b304cc0568647024e2bc4146833b004e075446980d9172d049e09380ad02660a142bb80c501c20a3419d802703aa234c9628403117e11aa093c6470266049c142428d81aa036c19d820108a2155427284fa850b0a14323813305e90a163238133149a160453580ad018a038453c83ff03de11343c142638c421a2a099c0ad01aa036c0998577067608042ab84e509fa1abc8a241d582ce0bfa099c1330b0202b406283f503de3cdc3ec82c1130a0f3c20d4133815a03840ea40cd91061e0c41684690b3103062bb85c4815b0e6c32380c1015a0334142857f058204cc49685fb087a098c1468531168510f62018577174a2ff44418783105a) (ReplayFast.packedGroup 6 0x111450f40cd81763ed2063c581019902961ff8581039a1664467910910560acc1a0403587b615d410a40018aea21841ed83ff0b0207345fc866508a6183448b8883110a222479991630d1e1354286850b0a0e3cec6ad815d02b20e6c32486450d0a1f4c38c80c709761f3c358846f0eaa1d743a087eb0ffe02942238609055e08bc3a1800106220c3c01a42638b02000c1f988a5144615d497d897504c2190c0fe89cc80e301c44ee41319aaa04c414a421f95364be4526421791562e1a0ffc74913a907863bb885a83bf40046fd81de83b710246c941a9856a0d420b7c22b1c9103be33a843f01c24b4a06bc2e3087e038433a84548083030415d83cf06f615f402040c1800602fc15d80c101ae204450d40d7800602fc15d80c10026034e21c8a22818306a416040bf8426074400980031022037c2c981fb099a184c05f89d1146a0b5c50082bf0c963c5205fc1fb0cbe000c05f8969177e052c40880e7074102fe1ed80130afa000c4b4807f93b214744e54013802601fc05f80ab0a6615f42ba859910563cdc06990a90182225c56c40c18a6615f42ba859910563cdc05583d525ae030409940d3802601fc05f80d3002601fc05f85330afa15d42cc882d1e761ddc055851710c22b645248ad705d61cac1d191290162190c55d84bf0506089c73140d38a6615f42ba859910563cdc05592d714921cdc060c37f155d02fe077807f87b6004c2ba85330afa16644168f3b0e36190c0fe83db0aea004c299857d0b3220b479d87190d5e1c6c321896d081a01b4175872b0d4a1a84318865f0a6615f42cc882b1e66145c430871f119e292c3628a47066a085a036c5330afa166441b874d12da21844568a4c808319c49074013800601fc8548575017e01644e68bc90afa004c020828b13fa27840ff88ab1439004e001807f2152016405f8bc90aea0bac2be806d2342286420280b1071a004c4fe83af03fe37b406940bf80fe10ec05f800300b201fc854872b007e0f6c17580d702de11b43ba8871018217341858e6281af01fc854800313922ff40ed40bf8006016403f90a90e5600fc05f82eb0afa140c4e289df13ba1c9c06b87250cbe2ff42dd882d063a1c8206bc1cb11063ccc23e40bf902201fe001805900fe286c09480be81a7078450e40bf8006016403f8a1b07ee27342bb83d3017e0b8c06989e12342286402882a1254627f2069c00300fe016450d83f7139a02fc17183d3039615f402889fd25463ccc84c872517a2197c22082650f96473c4ac810901a61f6a05fc00300b201fc4e68577143601b401f827080ff01fc001857d017e27942ba83db01ae030c50081ff02de28bc23681e190e2226a06bc003017e27441ed857500fe27942be850301ae28040ff88ab087902fe09480be82df15d42be81e082530fdc36440bf80fe02fc2be83f702de087c094927725b211a49458202843f0ab40018891084105be2be85030006271409492d902cb22ac18e40bf80fe035c2ba821f07ee0f3c05f8165050a05ba10fc003138a23ac4ef416f800604a444988ab140505961f985750afa206c3ed8faf1e76030205fc003139602fc44988ab1421035e0018059007d0306001816e80ff084c00180590a06030417180dd177e040407f80d7029600dc05e807f0742087c2bb826311061f6c8e786cc8183030417483a7000601641858165061a27d41088dfd0d2e07ea186c40107ae15f420d87d91e6606ce338872482cb15f40018a0f139627bc1fb842912b208441bc8531022a37f46f48a110dea329a060c35b074e000c06089d1141e072c21a839e81830d6c1d3867d0afa000c1fb842d13e615dc06081b3103605943ec87db0a623ccc18684db187e1c9404e88050a0a199c3e690f48367140c001843503650e9e0018a01085a2a5a1d0c9d10586273a1cfca2513861b321adc0bd13b50b7615990ba854311b4925836b026509c602c8015050a27f2100c6310d4906ce5098a0f085a283205fc8370e9a20b41ed8a0f0366272a03fca0514020b0c4ff406d80860aec4f0400380e201fc00182e507ca0e5c21583b707720fbc05e82a1054e01b42c080bf06b603fc06290cb03dd02fe038800305ca4bba036c07100060b941f2839708560ee405e82a70c8602fc2e1844d20de01fc0368af7159e15fc98c8bf880db01c400182e507ca0e5c21583b9017a0a9c32182a10b861134837827700fe44a44388f33040213540818ae9010e2f440369062840301fc038800305ca0f941cb842b077202f41538643089a44a443d87d7054215dc3c3801120c601b42be859683870b941f2839708560edc0f283b9017a0a843c38011116101560e181c701060802001c071017a000c03f82711f6a009c46992e10e72190c2ab85810aee0b7402a859b0b32127c5d284d517590b762c082dd09dd0cfe79b8f330a4e44b452d90ba85bb0e3c0074055880620ac4168f371e6607bc85d80c50cbe033c336400f88063cdc799852703de42ec4208868800709c41fa807f07a616042bb81cb001e23fc2cf81ef00aa256420d81070fb21f6c102877704c211bc9048003105d02e605c833e842b3ffc10a91ce84e3191c16e857f00e209c41748af105b62b345fc88831e7601fc2bb83e1072305dc38d42dd80e20fdc39e427180e20e7c03f80710b5e09c41f080bd185615dc7da87390d32)) (q (ReplayFast.packedGroup 6 0x3c00a85330a6e22ac11784eb07b215dc5d986ef10462e944088af2802b010c00788ab045e000c000857f002a14c451f84d5005e06c40b58a050c8602941de40158006000451d8a37002a0c7401a8287145e3bfc5014043801e010c29b8533001201fc1178aa080ff0f6c2ba889b10f21e9c117800914be36dc7da8643013602f41448a6e8087003c00480030086274c298828480870f6c2ba80030012226c4e388790f4e36dc7da8643013602f414489c8802b14cc060400f8afe02842bf80ab002a0024000800f05be01fc02183fd0a2e02fc040857507b6061c2cc8fab0c8620b432f80a51e76401c35a40bf80122662021c0091022292a007c5750006005405580bf0afe0ff40218371018e00042078517018603748e8800907b616644168f3b09c215140078718818f00244918a4c818700244918a9a8087002402189d0817f15fc0048a8f07ee010e0218922815700542ba80ab017e00249828861082a2a4a05fc0ab0806160400180090002273c2ba85991f5644241ed882b1172197c062834313a2099474140ab8b02073400082ad0aee0f6423385990246046c415882d00da078200ac57f002a02862bb83d90b3220b43bb885b01360282036cf370299005600a806d10220e342bf8009000215d41ed81870b32190c4168f3b0e321abc05286b500261cac9478a50814b02f4474407f8006002400089c5017e02044ea406d8002005416f857f071a492c41592d8802b08bc0368003001215d400a8a9a80db01fc00080e7001215d4036407f800600242ba801513a1010e1bd89f0802b0f3c004813306f62c1a004c0010176010c00a80ab0012029429b807f0aea0fdc3be80c325f603345c540c3819a2cca03fd0a900120054055807f014b42a40048015015602ec3be8e17014334340c3407f8a6e03345bf40718cf2258a021c1b71f6a03ba004c009002a0fdc0504009a15200540e780090a6614dc05d8fb50d322e92004c3db0012061a020c05901a500560008003002a010405d81cf03f203842f589e913ee1f942734041808200540018059000215d421c80bb03fa03842608643008606dc171867501de128c07e4043944628fc1e78bbd13ed010600a90a9000608bc51840158006016485480010182004c00a89e113ca27b421683f70aea278c97d813100e100560098003017600541ea8fb504fe00d621c8a3a802b000c02c90a9143615d41ed8271018d003e3578752800300044088015006a010c00082bb03a21a640208b6d14fa0fdc0074041857625b40208a788087010c20680008087000440880350802000415d81d1008615dc4b684eb17c21dd479989270d322eb2021c0150002164c01a84010576079c06f81fb02fa133432f86130e3a19ec444888b0e261f5c3a688ad153e087c6db85330b3a2a6201ac0351022000201ac0150afe000415d81d100060f6c05f81fb0cbe00d44b4840d00fd00d634c8a30802b084c000400f8aee2f82000c0030002003c00a89df0afe00d4523857709d61ddc41685991156240201ac001001e15fc00189df002a42a456683f706f603344808922801f00040018043001e15d401a80c3002614cc48b8ae0806b00040018043014a239c2ba800f0afe08bc094801314a21d3c5fe877f105a21f42cc889b006904a62ba81290e9e25b43ba898d15f504a652a8a510a66245a052c0010006010c85480a515b2144c5708013018708bc56e40a5801e1004050c3db03fa05643218533030d00d629b8af2801f0004001800f138a08bc2ba800313d2004c4f68165122d003e0018001080242a436489e48003000405085750806005401a822f001d028600180a5139615d411780a11426285c14380c713f63cec09240a5800642a45078439142e02860018013045e284a01ac22f0806005449a8a7d215202ec5b68fb5079e0dec5b98537026500060018043018600042ba886107fe1604117800f17fa20b42cc8537042d003e2ba886104760f842c084eb023e1dd43bf930308ce21f40a8853711362e640078ba480030f842ba8003008608bc000801317fa220c3c187db217644b446491cf0cbe031451884cf05d61cac11e9175120500061f0857507fe07340018035018e000479d8d5b0142226c2988a1c806b075c2ba8003147e183426a81fe80030f842ba8003000246840638035145a3cec51a8405071a226c05285311475030e0018043025208542ba8861018608bc54483db0aea21841ff826315362fa43b28ffe84c715d443082eb0e5608f455085371f5614040c3423d8e560bac6db85bb0c862ef2061c57510c20ffc0e790a903fa056406186990c86385c96e8b80842b04a400180430aea21842c0823d042a2a34544860d054a13545434215839e42a405d81fd0d323ed43218215170108f62ba886107fe0f6c0ac822f15521994229868f02ee29ba0acc3db0aea073c85480bb03fa1a647da8643030e08f429b8ba48253000c0218159002604a41ed8263050b08bc4ea41298006010c4e690a90252286a131c575000642a40fe86430e363cec5f486ab146105662ba85810006098c142815913b2275430682a509aa274a0acc003039e42a434c815914610a161ed85750006000406389d904e33cec1b442638006273413190a91435003e1c6800e845f1a640e983c90676117a10acb8f170e13543444159947e) (ReplayFast.packedGroup 6 0x21e08e8bcd054100b605380bd003203fc06d80870a36079200cc0bd014e001400c813b0256180c1c280fa803300141ca8005019e191c0e083e905ca0b6c05e80a7129a043407d802d099a020c043856b00310436002864703820fa406d80f5037e1ce414c810d1cb507061f480bd05f20e1c19582990989033e06782990e71033e1e7800507d202f405380cf01f60f7406d8d2317ba146c0e040cf811a020c04380f50c060d6428d80cf02263f4419543dd85d2309413d864710a20b6c1728fa10e5e21bc073812d0266061c0ac858704c10f3e00280bd014e132407d808d0106180c6ac9068879b020c7d143c98792024c7a980dd06e602fa1e4c37901b908ee42081b71f41024e11d855101250f1e11d855b01250e761dc925500a50006000839c877f00048924005800200121dec001258d0eee000910c8757000487d43a9800248ba1d3c00125610e86000917a873f0004822439b800240aa1b4c001173d0d7e00089ea86b700044a943558002281a1a8c001165d0d3e0008ad28683000450a433f8002136219dc0010a750cd6000853e863b000426f4311800214e2187c00116cd0c360008a94861300045be42d780022e6a161c00117290b060008b4e857700045d842b380022be2157c001154d0aae0008baa854b00045db42a180022bd214dc00114a50a560008ae68517000456f428980022bba143c00115f90a160008a3284ff00045d3427980022eba138c001166d09be0008a2084c700045c6423d80022e0a11dc001172108ce00088ba843f000451e4217800228aa10ac0011481080e00089d683ff000451c41e180022cfa0e8c001158906c60008b44835300045a94187800224da0b5c00113f105960008b1e82bb0004586415980022c120a6c00115fd04ce0008ab682630004589412d80022c5a094c00114e1048e0008a9c823b0004551411b800223d2082c0011515039e0008a6081bb000459140d780022c6a069c00109b903360008a7e819300045bb40c780022de2061c00116dd03060008aaa817f00045d140af80022ed2055c0011359028e0008b88814300045ba409580022d2a045c4030b0e022c441878317b207b436283c6812700047dd8b9081030fdc6be407f8e221c4c0104059a63a2332029c3ad1a91003e000801300b22bbc5b78a9d0af22e0c1ec800f0cca114c34781771689003e0008013175e4b84000801300b22bbc5b783ff17062a741ec81cb17562d141338053172a0bc40af86cf0c5e003c2d587bf0351014e000801317560164577838f00022dbc5a2826707fe2a742bc80051706268c58b802f02820c2404d809f013a03fc08180db01aa021c5878053003e13740828167100a1cd40ae8db280b300040098bab03f200040028b6f0b5e000421a8b9517062a740e583f1168901462bc83d51f96414c5e987a10fb21f6c35886b30c8a1eac10287772376046c09183110f96024c05187570e6209bc3fb80c90cc608ca009c00100a2428c1ea864700b22a2c5c68adf0b060934009851d166e09cc3de87d90bed016600090a300a2191c1fb83d5000a020402c857924ee4bec03f80e1012a161c85d87230cbe028445b83ad245e1d12050c001167e1b3c5a7409580022be42168ae680ff00041fb807f0b0e14743918b770d9e2d9a040c00107ee0f5433e872f071e02045538a530b06147453f80e10536492c1bc87d9015e47c45384081871e0fdc1ea857924ee4bec04080e108160254000829b06f202bc57f409580022be456285830e4a197c45b408187ee01fc2c385790e461b142ab87090d5e3a5203fc00115f2462c569405980022a9c5298e251529014600085572146191c0288afd15562edc5c8872f1646161c71e83790405014600080d70aae001402884f90616007400b81d509ca04b412084fd12261adc15185fd0dea1bc402a878102962c7c1618b1280a3000400284f903aa004a021c33f0fb1004e0008b8d00262b7a00dc58307ee072c2bc92a31e6e3ccc913912d17b242ec365850f0ffa025400d40418b0a098201ac35f069e00d44e0848f1e1900d624d9230805f00045a292b3170500560008c1a802746845be400f839a0f6c17883ab204100260008bf7167d000e15580018002000c02c4001802a002421d8000801300040178081001215fc01a83e1002a0004017805100260b8c0078b81166a0fdc2d892a30cbe3ccc2209099077e09e43629251008218b434f87d1088501060e280210c621a7a01ac001005e00540098003001e00d2017c001002a003c0018009002606dc56e8a1f04762e0200ac02f102200241f08015005e003c00081fb0cbe16c411780e71702145c5bd40358102287a017c009001e0004017857f006a2b8402081b109aa22ac56d40418c86192c0528aba806b00d401780090aee003c00088611dfe01041178b8e808300242bf83e10aee072c0078001055a178c411811d022e0e8c036809b105621c42cc8ead0a6e3ed459940358afe00bc00485770006003c0008a2313c2100c1f08eff06aa3ab44fe402f801e00540178ae108722b6200ac00f00060052017c0090aee003c11d8861045e2e02004c00f001200040178009001e2a3421c8a85006a204452440358012003c2ba8003139a21841178a88805f004c0db8a88802b010450d400f8086003c00081b7115603bc000400f8086)))) (q (q (q (ReplayFast.packedGroup 6 0x4340f180f501da08ea086c0ed01ea10d411783d5021a0abc186875106ea08d4101410d9aea03d207dc0f503f203ec6ba80cc81f707e4076835101ef0fdc0f140f5800a20440fc80ed0cfa1cbc323821302fa3bc4325832b025103b6408867d0e5e00f470940df84de0de40b540db807a3da2065c665217a458c7ca84b1110502d605784811a7d02be0348091092e11fc69a4091893612642634069890a394424e84871e25019e12780ae80af404c1b24041879e12242468d26807b00f417282e900d200141c4804100ce015c397890e80cf00140338d750249015e00283e900d2015c14b812a80af0b94174806905b60104002838901f601ac3978e1d19fe097471f4041800a01a4033805705d20b6c17280f500821df4092890b07121cbc70e8e0706fe094c1258279018638fc6fe8665095e0c4c72240698efa019c0348125007b0f7405e80570b1613042628291007a30ec2608457004e13042c5810f03a6182a01ec0f5095600f47e0808e80d30b6c8c180bd00ae01a416d9183017a019c02b83dd000a0fa439c8299094a130427a84f309da1bec19883c30e061c0476c810d1bf901a680284c50e020a6437e873e80cf015c03380690a92015a034c81507720eb416d8881014e0ba4002806902fe05e410480b5043605f4154406980ae019e06f8593017a133426880fb00ce129c83440579f7601a407a80f700ea0f7417482db05ca09ec02080db03ce10d444083a11f7e1cbc0a580ed1aa6381c6b5841d00ae02443ee80cb0ee61d840d387590a3103b67df80c3025a46d416140db85ca1df416d812501b6030c07680cc824b0b9416d812d01ce03b61df857904bd036e172806901b60a24172877d024615e41f08041045e0aac1a487831e760e4206dc3dd00d203dc07a80050efa010416d837f077e32ec3ec8f3301b603b4033812508c627dc047803d0986196c2694125855e05dc3d040ed899a133c2c7865f21760aca06dc77d19761f643ed8f371e760d24092829a808300141f480f507ba0ba416d82e504f608cc142834102d61df410180ed048a036c4dd821f025e01041af412f87aa10d42d6821681b7080c0b58215000a03d407b81ff0c42036c14283f307aa106c70187db0456112c10b40ed846607ec268835f0af6098206dc0db13ee088a06dc8250c56130a034c3dd05b60b940348fbb0efa080c142826d068101a67dd80ed00d2045409780db05d20b6c172813b06d60c94194872f02ae056c43783570e09056e09680e70af21e3a0abc72f071239bc16a413b8e5e1b0422c40ed9aea04ba034c193031a04bc1f482db05ca01a429e8297051e086c19080fb01be0e140e983cb06a61042034c3dd05b601a42d4838923060fb2034c3e907ba0e2437a8333076e0bec40a806901da056c0c240db81b604be7dd800481b73eec1f480a707ba0ba416d82e5017a036a095c2f907122f3a06dc0fb01be0f9c06d812f02560e243978cff1c7a381c70e81a504a205aa095c12b022a0f9c06283a1073e3e2c09d83250342055c0968131106a04ca0d0c203229e0a1209dcda9075649f498e867282570f9c0d0818d06be0a141a0816b027604ac1f541a187ce0e2439783ec8327307c1f88193034236aa1f8ccfb032e33a21f6cd8d19fe38f470381a1068205ac1f5c22b042d0b5608a832505aa04b40738b03229d0f9e7d0806b096d0f7600c8fbb0ab600621e7c489079e123c23b8d34879f34b42418f04873f0e7c06183ff051101662bc83f7107a2f4c3ed86af1e760164387438b87ee3d121acc72d14690cae13881b10dde0d5217ec3e308490b86378927a849f237412781f90141093e21a82d707f2093c08e893904fe0b8404a82670c962fcc6ba80a285c3093c3be811c849f20442bc843505ae0fe413f824f25f60252127c43505ae09fc1f0867d0e5e00640ff83750ea2231415d423b8a2a35d409441e5883606b61c482f90fb20e2c3ed408b8252047c0f281ad20ce2b1c201858701162d440a99302835b079409481a903a206b408f91bb0eea3cdc44b86ef21060b040d8852103c106b604a811f23761de43b9823b029a0df40d6423b823e46ec3ba8f37012a14bc29a82c10dde489c84181b10296078481a838d047620620f2c2e10b1a04a40f2824f1cf107962c681e50a5e16920f2c1e50aa20b8640881b10dde04a20f2c12903ca163473c8b0b049f1ca43778b4683cb04a40d48e3d0e561bbc0d84129825215447dd81288357161c20181ab03d904d68c88c17048d008e16f802281e70e4c0014023804620441a740238386033417580c705ca0d447aa88711e6647ec17580c703860334172835101e63d544388f331e6e108c0f2864b02b2008c0028135061e2f4434c80c8826b161c20187230d8a0be46fb91d3005503ce0f281c3019a15e417580c705ca0d4432583df000a0d2c187868f1eaa197c4388f3317a203248c2858f02b2469c4fb80f501e6132c09a8c251ada130a0f2c3930009070e6ba8004838316d489a419f909e33a40cf8d7e837f06fc17e81a50346337a0dfcced1bb606846c0417185e2047c93f413785f242d409b886b07d605c209dc2851c020e84095c541239d04360c483ab1b5a093c6d240cf872a003a02ac0c304560b0a016c54700a900660168019017a21442608d0f11a60b840e1800e805b006405e802d0205) (ReplayFast.packedGroup 6 0x2d246ba81150c962e1c17a8b18818f031c5c98c0b05ad031e16b91cf0fb21f6c2f28bfd15c6039454840bf8402209a05ac57908a6032a057c12305360dfc1ea89ab055e30bc34c409387aa0f7c0d8400980120c22048c40911c1022e0e88939025101260458270805b024c05a81a9012202fc0168215015e0a1c1fd81cd05e2012494b87832105012604980b503520f5c04880bf005a0854057828702a20fec0e6804906e20bc40638023080e458c913865f0f061e143e083471ce61d0a060c3fb039a1f2c132925a816b00b404880bf042a02bc143815107f60734024809306e20bc48b192270cbe1e0c3c287c107b60d1c3a182290562216406340af805a08540498091017e228c11b82a48127024c024802d042a024405f80af06ee0372057c0af07260f8c6d490b7018e024405f80dd215a4502057c02d042a024405f814b02a2055414381db0549012613c83d5012202fc016821500920a9411c8237050d012613c83d5012202fc016821517ce09e2016c091017e00b41ca809305e202bc016836b012202fc02482a5016a3f9a057c0af005a024405f80c7018200141cb872f1fba0372060c395005902d604880bf0296057c5df8286815f02d41528091017e02bc13c83d50b5a037205ac049123502be1cb802c809300b41cb854f04f20f548af8287012202fc1fe802d06d610643ec8395000a0c7a016c0af005a0a9404880bf07fa2f4444187771e7602d406390a505e63e9c04988f7018206a417881cb0af244a47a5874300920a0414381dd062e259205ac0e3012202fc01682a517a2220c79d80af07fa099c1ef90a90182072c7a587430c5e1abc177809307c640c2057c0af018e00640d482670c8e02d2057c02d054a160c04880bf0d9e09e484c888310a2030400980af007a24c2057c02d054a09e442880c1055a06a400d81f9050d00b604880bf015e031c01682790e5e03440548093000a0db476140d184f20f548af8287012202fc060857922ae0e94894854f00b206a4321803d0f260f22016c0af018e457c1438587012202fc1fe8023080e0bcc85b83b10a9e00b44388f371e661c9432f8e7f059e03143bd814503d500b60608f4b0d5e026409e8169005902be05780c503ea0a1c8f580190352024405f90bb110e1ebc4b880dc815f02bc0688bf51f2a0a1a071c0190351034611b80190352099c05ac27907aa0a1c04880bf07fa0d0c95140af846e0a1c0e6865f012202fc1fe854f003206a413380af012618bc44187830f5a2f6415b81ea815f356416389f701aa2f7409d409181a2024c0488005016a02bc10a40b5816a04e406040b5886a0a1c048827907ea034404981d70cee038c48882148123034404980050122085413b85570352089495380dc812310d41438587000e031c1ff8091080a03440028e330182024c4b780b481c709e41fa82a501260304009857926020852068c09101a2030409b821502f210d414340d181a209e417c809102fa0a1c1fa812f01c6489c5ec814b0d8a359c1d68bd5262905f6068827907ee034413c82f90122038c17c809103020a942c181b281c7220c79980e282f3034413c83d505f202441fa8beb018204bc39792271c3a06548ee91ba825f1e0c79b80e397aa4a8c1f481a881a30344408828681a30c0485480c0816b0244049800507b624cc14381cd016a101471980890182031c3a783ff0eea04bc79b8f330b0e1b6c0f7836305de0b743e540b581260014057c27906f602443978ec281230e3c10a8091071a09e41c480930dde0344060409181220e3413c836b050e0f542c3838b0d8a26ac152838901261bbc34a80c081230e3c10a406980d202bc04880b51a65022616f80070e5a4b0a003c2df01c60b7c4d389a1000e1b1404480e7029a03741f085791022192c38d82bd026504be060828701262fec1524089871a0224003912b05be4c74403835d177e0b7c8958089071a001c98e8ec30dce05f43628179025d05f614e8e0d1bd105e616f912b000e02241c6931d100e0d742198e0d0dce37a46fd8ffc825f0d7c0bf8214807300e41384089825e44dc16f840706d610cc7d38e33000e1b14895903f0dca1b9c14e8179011204cc95381d081132f6444192410252030407381d503b2022408e4179878e0414145817d04e104be1b582df08663e9c2038e33000e1b14895872b077a04ac408817902fe0df40828271007204ba0bfc20306aa05f615e8f5482f30a2c099837d06bd05de77286811dcd016e02d8deb2381001e1c6800682b718ec047400785be001c22d413b8c060722097c2ff2251001e16f8007086504468b181d081f309bc1aa888f042900e63258092800f0b7c097813b081638cc89590b7075e0ecc1da83e506c20d8c1658c070132044407c803902b6001c01b817704e2024c3258e0f1bce4484706417786fa37a46c48211023e04a201bc26f254e0d52003cc070d26040407f803703063834003415b8e5604aa07cc4f7053e180c07c411181fe0f0408885a082af3aec72e82591dc904ee2059070825f0b24830412b829a05ac073815d245a0372092c3f70802030a086c09507fa0432087c6550d860712086c7cb07ca0b9c8a340fb8c9620ec38d40f58cae096a076c81101f603d40768d75024503b607d881101da06c41ef81f901863d5443884350dc20b0a07dc0fb07e6)) (q (ReplayFast.packedGroup 6 0x1401e82eb05c604e40e184350249049e1ea841b0fb61ddc36083890af21fe48dd861707450496092813b05560a240918235050a049c41f413b846a0f541c4812508362114057c203015e039a09cc0051aea00f4002823502720bac1d0803d01260b8c09d839b082e1f6c3a88bfd055d04ee01e82eb01260b8c1cd83a1082e1f6c5fe830c82730b8c1758005007a04b416182ab00aa08d41d0834d0509041e0b289ab0265030e76b81691d9d01461c7839700320e54587800500a200bc6f34051872a030c09d81b50372041c028830904e2434409c810480a306e40da813b01860e5408381cd07ee0014587836b254e050c016805121a204a2083c005161e07e403a8295002a0a2c6d9836b02e6398c3ef86e90f3e1e2c73040c3811a04ec0da81bd037206441ca8fbf00ea2c3c00280c302de00241878e591b1e36cc7248107045a067428181610ed6066a0cece5906d2142c48c83671cad05be1ea816f04e20d441158d991c920c6475186f51d4d05be1fb836b02de0844139822b04ce370463b8417231a1f6437491f682df36cc724834510d9030e16180c3005e05ba0cdc817067504ee1cb812d072a06f41b5819b01ce004c27087b502663f2c09d87da833706e4868419988ea188a0cbc475067d065623a8334832711d418e418d88ea11220c2c4750621060e23a845c800f124c00341818c42001a0bec491000d05e6247800682ef126400341758a6a001a0b8c483000d05b6240800682d311fc003416388f2001a0adc49d000d055624d80068293125c003409185f202420a2c3590059043e2c7810e8027104c0094045807a0112012c03d004904f61828380827715e433641398af20e9200bc01702910046008923c826f122c003411f85160d7c33b829a823b1afc327410d807a0bb207bc6d30a5103a63c8850b0a12375a06fcdcb0f22143476840d78cfe05dc33f86830d0a3bb2068c06302b502ae06880ab033d00460088017011d03460df88ef032e066c6714035806a12e400340c789ca228480a40ab832a06740cc8ce48153020c3f740a383120eac6e840a18cbe480a03fc655038a01fc94e409596224baa048c38925d501de03b8006810f04bc06f828480d309540744041896e0102033d20f024501060348006803712d40208007803602a4003872d200a001e0338007010e07fc0508783012a0f8c0dd8091018e420c150409580ce025406380052585025600380a3010e07fc068811d0e9e1dd408f88570c861de43dd80950af23b8406b409581a204741ec808703fe072c04a80b1018e0bc40b8820f0219028604381ff01a204743bb80a10e9e028a050c067000e034408e83e305d60e4c4c98f1e80cf1cac003c0670542001c063808703fe034408e908323421e0c3b682ba800f034408e8067054200b40558007016a0282043c087200a03dc150813d010e034408e85792076170c0118453005903de2e18066810f1cac04340eb9ab202ca043c0870e5a034408e8bf501d6031c016813d1ad20aea043c72d005a034408e813d1eaa21c432582a10af203ac0638087072e19945e280231c1103ae488872d00320254068811d05761cac0168f5510e23ccc8c580070141034685480d081c7054c8b140d1803602a680e827e8037038c06880a9049e006c560803d017a2ff43ed881b20b62b3a00dc01b0ab20342071c0a901ee034600d90a301c60344054824f00361f844f340e380360474068877d14063eec2ad801a81a303440c8801b0152093c7dd85490e02038c0c880c70312058c78140a9803602a439480d1a00a006a054c0a92146006a054ca3b01522bdc07580d1163903ae870801a8153237400dc01b00ce0a841fa802d0272006404a81e310a2047200dc13902760e5407580a9018e04dc08e81450576006c09ec0190129006e150813d0cfa006a0a2c13902760e5405480c7026e047407582a102ea028409ec1ad103502a607582a1027204ec1ca813d057602a408e8579074a025401e893101ae1f6c1b98fca81d704ec09c816d018e03ac15d813d87aa16b406b413b827204ec20987b50c0e004a09dc005014604e415080d706f204ec063838f1c1104ee1ea813b12ba0aea09dc37902720fd41ea84190fb61ddc79d88510d5a047209cc13b046e04ec1ea82bb0b0604e41c586cf086a031a09dc1ff054204ec06880d682770a842c383f707aa04e44548418827307fc1bf80d681bb241c75340d186fe161c1ea90a10c3626ac06382bb01a2047437781ad170d03460eb84030efa04e418281df092a22cc06e82111bfa1ca40688bb2827304ec1bf813882770f544d58d75170d04e66ba8b08825f04bc1bf837d047904be096837b02b904760978a99023a04e45858a4e827304e4550813b2342031a09dc12f15320474396838d0276274c0978a9906963874543837d14b904ee08e855b1f76047209cd0e1023904be09c811d025e2a94833811c825f031c127812e8273047409c8aa507aa04ec4e98ca30fb23ccc5e88ab5154104ee09c8aa5219e047209cc3d5023a093c52791a104722a844e985890ab6168a097d0a301c7173c4f380e30fb632ec55940e381c6293c07b8ac1007a1ddc3a7899115b5038e3be8ac10c9647143ed8f750f7243446ba811515b60bd455940dd95421df45a440d18fb21f6c79b8f750f724b5c550877d21a2) (ReplayFast.packedGroup 6 0x4c48d08164805f050c013801910a208d40074027800a02e401389f701aa00bc02886031ab20ea4704402f8a9e2544121858f005e0b4c469402f800a013c03f809c804f02e40db8019058e214400982430b1e001405f84c9005e03f401381f2805f13242a7800500a203ac58783a91bce03c4017854300b103ae00280ea81e33ad475b81491d7102fe2a7858f000a133494d80bf021e1a4c02080f1098902e62a7872f000a3b8c76e80b9020a05a476940b99376035405c4105800a3b8c76e81491f6e041206fc0c101bd046e0028e12809301241aa41199f4201ac2674115a57a379a089c0c507b2072c1788fe70d9e2f44842888304520ce479d82cd1eaa0d42084c16f0305041676e81371d95013e0278105198e056c5ed410582ee05245f1404f809e2f7a076c58712e5022e33e808b03a2075c227804881d304cc14a8fd7069d039e0a59029068e03140f840df8806049206cc3ab027d0336066813702fa3b5a066cec502923b22060c40d01da00b2059c16b04de08441aa40af9a16379c681824b1a261c0c0c28d1a815b03a406f40a9a07a040a050c0051c1d027634f80d7005901a67658ed302c63b8a033c0e1032d001680e8004809f330c0aa8cd0809b2c3c6da80691b61012e6e88dcd0292373a003c0071d8e3b540bc8d1a80631b6c0154029802600f421a867d000a0fdc18283d3066e00a40f281d08053004c1e981cb254615e420d8e950ff21f6c3bb91bb07460a043e581090d520bdc40180d31c15002e1e9800503c64a8c0168219039608142bc83370eee3cec8dd83a31e961c6c08a8029013a0a0c14086af02f6379c3e582c502121aa417b873b0fce200c005803101a6012c7628f930be6035449d403d886a00f40268005017a03fc062828d002501361fb8019023d00f601e83e900260064099835f1976112c3ed403d8026001405e80ff018a001409c912c803b1d3c1314013807a048c1ea801302520064101801d061a0dd4026401d802604a400c803d086a0a6c101812307aa0014073837f0b0e42844d580670fb20abc32f8f370f7a219c89680cd1f421d6a009c0a1000a00740708f71015a0c3495d8013020a0e1c17c8ff101fe040404c860309ee35640898473202900760098105015a0c34050800504f602a4027801d01aa02ca027cbdd009e059c27b86030205013e1c382f90be20eb402740a1807a048c1fb80af03f2033440d87d91e6608dc0fd80a1055d02be01e8013020a02b41868389015d004e060802d081a001414d819b0025030601e867d000a192c397813d01cd004e182803d02460abc0098495040502b601e8123015a0dcc07340ad807a048c1e8804d8ea20512011c2ad00460f1201ec19d019a07e414d804d061a00f408290a5040605448d091630e8e0aba01ec19d019a07e414d804d061a161c8d0803d055e02b4101403d809a0c34178819d019a07e414d83fb074e101c0b0803d0252001408d837102a2159c7d980c10f061e143db87430f8209ac13483470c0a039c1b882f104220364118831b0b66048408c8740833b0014709819d020a0584094804d061a1cac01680ed05720a6a0cec00507c60e4c21583b70726067414d83e302c204a4133803d000a013418691a106860abc0d090ed005a1cac05fc10f017d06761568005009a0c3407385b71e99058600c8203009a069c14d8161033a21d421b802d031603320cec04d0032080c0d38105033a03340cf80e6834f03b43e3802c833f0c3414d8161210641f413e419d809a0c340fc829b07f600641018161080e04141b882f1000a420c3c287c1068e08a48c7404d809a0224066404d800a06740d28129033e265402641a587ca0014983404d84ce00b4325829b07fe01320d0c64b0f4621c4291916f0e2d01361d3804c833f03b44ca802c833b3934082419b98561a620a0c211028105fe0768191045e0eaa0b0c30d02a20a6a0a2c22f055d0396841828a8003302c10f8145042e00048d0835e8003000420485930f8e03940fb414592c20006605835502c242a4408820306be15e40008089071a0d04229886300590006605881106be42a40b083ab031200040bf802d0e563762072c0e5181603b40b090a9028a0624726820306aa02241378341244205aa0a2c3e501da0584983818881cb00b40a28a3501ca173c4f640e5828a28d401680e50a2a27620a2c19b082605120cdd0050059065e1d69032831b10cc1708f66800f001c0bb81371a29001e68c80071d89061637f8d1f02ee3b720b9c1851ede06320b7cca5032d05866058004829f1bdc2174147845601dc675413b9b82374c15a8d6482731e0c79b89310fb22262093cfbf048201bc2ab81c68087010c40d412587ee0a22086c14d025a04cc12680e6807b0f841ef8128800b08bc09c8005007a024c11a8139024e049401680ed07420eac0c481070742043401680050d82053c6d48daf01321c0437f81471b5a007c0c08085064d041e096810702d504e60118005024e049401680ed007a35d411a83ab031604cc0e886870535049e092802d01da001401e8127004635d41f182f907121b04196820f027204a414d85230f4a42f209ccc8306b6032c0e84127800a0be41c48125005a03b401e810d0386102c09381b10512048c9008f54824f0e240168235015e049c1fa813303a20d7c1bf87e8824b))) (q (q (ReplayFast.packedGroup 6 0x146f3836b0052001c015801b04963a9c3788ea3062a00e41f1927b085500ae0058db5000a379c0128013000e00b40608ef11d421bc4372824b1dde39040a681330bba1a9c302833d07c215e434784530cc22082014c00700b5009600581fd0176001c2f081c102150086003802d01820a2c0c58272802b001c01680c10266061c05a81588017005400580070dfe03ca005c00b000e00b40608021021a00140c74021800a4bba00fc00512ed005600a8005003e01e4081401f802a17840058007005a0304002801f0042063c0864021818204cc09683f50c86008410680128043001c42982750049007e00580050866007c1f2801901b62584854816b076e1bc4009832d00fd007e00a86430016053406081330b0e001c016800507be0c1c0ac8067216d005600580150142006e003802d0c9601140a64015800a4bbc00280a88017001449f8dff1c12094467b4007800a001c00592ee801f0014080400b800e00fc02a8027000e00141c4891f0016003c0468085002a001c1c482f9043a029c00f801b05461ae436a8302803718cc003838905f208741f480c1000a0274328820b06ca11947f7910b00410056007808500aa016400383e901824c3443291b9018a1df4009803d08962124144400f8016001c0028389123e0be410e8019000e0304068808f00ca0d9436c86d50705002e876800707120be410e89510705001e02a8059000a002c0138389006a003c8768015000e3e8400d894900524c3430a810f013900a62dc80410a9605b40b88d1c80370014316806b261a0402003c38905f220643c080310c660eb42ea814f012a011c00340158db623c41c482f9002a206400d80311f1e0eb46d8803b2022152c08e400f806a002c02a8059004e0e24002800f1622005400d8f8f1ef600ec04e86a50cbe00ac04680510092326c014402b9f1e033448286e700ad006e588838905f218cc6da8007029e1bac1d6802a802b2c447d080150036355c0068f9a802b38dc6d8400f806a002c02a8059004e0e2433e80c1000a379c007825904ae00dc7d080151a3a2524767930d2326185477486a301a6200c4048fc71f0e01746e88c1d066236743798edf0346030c2848194802b016401b8005002a01ac080403780aa00146f3800f006a092c12b800b004e0e243c080151a1500d6005805500b2009c1c480c1025a04cc0218158802b015402c800b004e0e2417c80c10c6618b46cb930d002a00d437b86e30e1a00dc1d68090806f00140344035866230742eb401587121b94378887e801f002c02a802707120014704400b80aa0164013800f00aa024c03b80c1000a021c01a800b0616379c00a80b31356020201ac07700aa016400281b1047a4a9c0a0822710e62c3c6f58cf10069002e02a8077000a002c95e803680ef01540968093013605ac00580768137016402a8027001f23c4428800e80ef01540608087020d01560028813007e0152030c94501150156395800500aa1a8c31882210b861a84030809b016216ec03b80a300b2030408c90e3015e023c4ca900f1b4d02c600286590ae243b405981148147052c00280610e560154351862d0d4215142c780f70389026e76689950b8605ac03f808ba152004a030c09b00c2265409840618136015403085c300021cac00286a30c62022c0a9872b000a015435186310b86000404d80a301171cac0608005052a02c40dd822101164a9c14540a38e56001402a85bb0b86000403b806102ea06ac39580052571026e395800500aa16ec2e1800100c205d435180c1066e0eec0c486cf08661bb43818de080c3170c000872b000a1a8c31885bb00b203040b280c901360eac0c48e6f06d2051c09d822b06ee365c0308dc71b86371481b8e6510261be438181690c7a098a04dc1650e56001405881bb0442020616092a704c5015632f8995000a204c85485c3000a0c2c01f8055006e05aa02ac01300b201fc02a808b03c22fc41384055810209cc18487b100a9020600292a680b306dc02c407f818204cc09880ed02b9016602c8005040e03ba02cc143087e08fc2af81c480ab0304072830880530fdc3958027018200a408f404987ee19f485d8f3303fa00a401e92a3009101460608289050a038c155404b83aa13e2017c00520b5002e33e83f7004e00bc009803d0dde002c024402f839e07f4028810e804f037c0608005004e0e8402c802f0126016c0a191830096004c7048dff00aa020420b809b127e1f6407f80751e6e031489680e88097009c02d807f074219f411780c1000a0eac0c48dc91b9a1bfc38086f50dd2028c0258dd51bae174c2fc819310160662028c5c100a101fe02d8027074200140278ec3083e0e62017c059005e016e397811a80b3009c02c816a805f009c1d080051c120304013814323061044002839900b601fc37686ff0d7600ba03fcfc518560a4a02dc3990286460c0028c2b01fe040c479805b0dfe1bd43748fc50076169c1c2869f06060a8a02dc0c1073200bc87680d880b30304099813112fe04b2028c58f00fd013e06080d8805f001407a402780320014017872f004e014476182350751009e017872f005a009c00c8005009e207468f8edd1da6460c02c81712246192c2ae84b3097a3bc202cc0c103a207848d082c0809f00bc397802700320014027805b072a16fa027c0c10266) (ReplayFast.packedGroup 5 0x241cb854f0032003400a90c9002e1e047c7808d1ef606047724017800e00b40a6815902620f842bc80fa802b004c0068007004e00642a7839700060014852829d002a201c0ab81c102690056156801b026a0384038400d800e009c1cb80050032025c2a78003005a030432581d103c2100c2c3800d080e429485b803907620bc40a6829d06de1e042a78229103a04d430c80e72361003600c81e10a9e0d4486480190006001c0168005029a08ac0c08e9e8013009c06083a7002600141af821707c215e4201800d06aa0f9405e8009002a1a3c85d864311060a9c029826512f20bf41374015800e00b432f866510b20d02006c57907c203041af8007005a192c07d868f0e8e0d02004c57907c203041af8007004e00b400486430d1e197c3328fdb0681002605e802707ca001405280531efe10c406d912f1251000e00a80090c22001c0028029001a1014044838d1f46445c7198031002e000c3089117261a0924019800080631e5437288d4801b00a400480051cde40b420380311d1a00d417e800c806b001c00285e100f61972006c0090c22091c00680311aae01bc03e8015000e00b40028017025603e4019817f1b5d00ce37e86ff015500c60048611048e00347378029086e02f416c402b800a45740134015802a038400a806b001100560048611000a00541e68100802b0054012c089005100560048611004e00541cb86fd0269005601380052075002e06081d103c2057c1604009801600943cb80290726001417e83b700120fa421986f1065e1b9437e8e4d0032179c060802b010a3e2c2958014805700a4002800b004a1e5c1c984330dca1bf400382fd080e393400480190bce00ec0478fa52022150c2388014804b00a401281a5001100960038027004a00ac37f800280570094004802707ca002c00280db017a0e72012c027000a0bf41c982e10865007e002808102c900560028629015a0da2004c00b1b6a00140148025002a4c746f3801f0dfe1bf43788ec11d7e00ac0c6803100121b3c31481af1b360c6479e82628063101479787c4805700146458c89001636d46f3801300ea001c015808920c20d94191814b025602cc3b880208057002c003802d000a00ac6e4862902fe085a015c0c100c606247c58f3c803f002c6da80051bce005498e802500523b0c81d86f90e060e341c9804f00123cf447280dc803703040998159003e38b200ac0250052002c6da8007000a379c00d85e10382448432e86350c7e12a486680151d4e3bd476e8ed30c02017c0844015801612bc25684a900260014372802b04960052015ce9b1d323a747528509006605ca00dc00b1b6a)) (q (ReplayFast.packedGroup 4 0x190c06b865f0012009400080c102fe192c088400b8012038400081910006001c002800b001a02ec012802707264af485f812b0cf204048c88fc4801b00bc004400b8012038400280ff000a002400580251fb2009a005c00701420704002800901c20004001802d00160b4475e84cf00e604bc04482468017001c05d80b7014212f4004809901c200040c88855001617a40638553002213fa005c0e1001d002601480090182002c1a7808b07be001c016864b039a00047aa8f0f10ae21c404f811700d9002e003802d0012001432586651c1e49c47084009801206c48548351018207441ad8007005a032c0094009882600a2000c003000e00b4002800900021cbc77a8eeb0d063b72000c0010efa000405d8007057d0026854800180020024002804a801300040098007005a03041af857900521014044838d0682114c06d8354800300240058001004d002e009800d002a009c00c8407214a42dc1d880170016000c002813103c20c2440390f9254d002e003802d018200145e885831106222479d87891eaa074400582710226408200bc003000a007c0b290f9100d00561cb8026801b00341cb80ce801b0064013800d0006001481d8127100e1e047c783e31ece0234041804d076e409444e400d802e004a004c0130006001c0168005004e) (q (ReplayFast.packedGroup 3 0x1c01680890806000c3ba8f371e6620fc85e80c88007000c005892f002602240048005000200340a9801c801b0014000874f0041002e0048587000600040c88007005a030401383ab080607b43c48889001642f48b191a10cbe3f6c064400b8012100c060800103220eac0138587000a01841844009800a000c00080c105660a2c451829500122584144400981820014001800103220fdc3be811e800b001c02d83932152004c00180bd00120004003802d0182001406d80ff1c9a0edc1f780c502fe00340058132801b000c1f490cb03d1002e00080c1000a0d3c6bd82948013008c01580038006001c01680050016) (ReplayFast.packedGroup 0 0x185510001000e7dd8001845e00a400580090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28775 : (runProg 6 (evenMask 217) (s28775,get4 s28775 0) p28775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h62 h63 h64 h72 h80 h84 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u72 Z2060 72) 102) 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s28775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4955,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6188 u24 24),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3881,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1105,Z5111,Z1105,Z1105⟩,⟨Z1824,Z6424,Z1824,Z1824⟩,⟨Z2843,Z7532,Z2843,Z2843⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z4175,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u93 Z1293 93),(R Z5327 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6793,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u124 Z3097 124),(R Z7733 u104 104),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z557,Z4451,Z557,Z557⟩,⟨(R Z1435 u60 60),Z5602,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2386 45),Z7177,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z931 u84 84),Z4986,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1639,(R (R Z6294 u16 16) u80 80),Z1639,Z1639⟩,⟨Z2647,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4062,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1142,Z5151,Z1142,Z1142⟩,⟨Z1847,Z6508,Z1847,Z1847⟩,⟨(R Z2890 u104 104),(R Z7573 u24 24),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z473,Z4234,Z473,Z473⟩,⟨Z1335,(R Z5404 u84 84),Z1335,Z1335⟩,⟨Z2234,Z6832,Z2234,Z2234⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7831 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z580,Z4532,Z580,Z580⟩,⟨(R u29 Z1471 29),Z5694,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2467,(R Z7277 u64 64),Z2467,Z2467⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u84 84),Z5047,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2731 u101 101),(R (R Z7481 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u102 Z291 102),Z4105,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1180,Z5212,Z1180,Z1180⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z6596,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z7641 u24 24),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z502,Z4317,Z502,Z502⟩,⟨Z1375,Z5454,Z1375,Z1375⟩,⟨(R u106 Z2269 106),(R Z6868 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3327⟩,⟨⟨(R Z613 u80 80),Z4695,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1494 93),Z5964,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R Z7320 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3850,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1011 u24 24),(R Z5083 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1791 u39 39),(R Z6356 u24 24),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u63 Z2789 63),(R Z7510 u24 24),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4140,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1236,Z5243,Z1236,Z1236⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u124 Z3079 124),(R Z7671 u24 24),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z536,Z4378,Z536,Z536⟩,⟨Z1408,Z5521,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6957,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3384⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4924,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6004,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2549 113),Z7381,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4962,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z6204 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2600,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u72 Z180 72),Z3885,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1118 u24 24),Z5121,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,(R Z6450 u24 24),Z1828,Z1828⟩,⟨(R (R Z2864 u24 24) u64 64),Z7549,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4197,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1310,(R Z5342 u84 84),Z1310,Z1310⟩,⟨Z2197,(R Z6805 u64 64),Z2197,Z2197⟩,⟨(R u124 Z3101 124),(R Z7742 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z561,Z4475,Z561,Z561⟩,⟨(R u124 Z1443 124),Z5612,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2409 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4996,Z936,Z936⟩,⟨Z1650,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1650,Z1650⟩,⟨(R Z2652 u60 60),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z275 72),Z4071,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1146,Z5179,Z1146,Z1146⟩,⟨Z1854,Z6536,Z1854,Z1854⟩,⟨(R u49 Z2902 49),Z7582,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z486,(R Z4254 u84 84),Z486,Z486⟩,⟨Z1349,Z5420,Z1349,Z1349⟩,⟨Z2238,(R Z6840 u104 104),Z2238,Z2238⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z588 u16 16),Z4567,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z5713,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R Z7296 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,Z3533⟩⟩,⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨Z988,Z5060,Z988,Z988⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6326 u16 16) u80 80),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u62 Z2745 62),(R Z7489 u24 24),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z317,Z4123,Z317,Z317⟩,⟨Z1187,Z5222,Z1187,Z1187⟩,⟨(R u103 Z2022 103),(R Z6608 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 Z3012 63),(R Z7646 u24 24),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z506,Z4328,Z506,Z506⟩,⟨Z1382,Z5467,Z1382,Z1382⟩,⟨(R u124 Z2274 124),Z6887,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3335⟩,⟨⟨(R Z617 u80 80),Z4906,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1498 93),Z5974,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),(R Z7332 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),Z5090,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1799,Z6376,Z1799,Z1799⟩,⟨(R u63 Z2805 63),Z7515,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z343,Z4148,Z343,Z343⟩,⟨(R u72 Z1243 72),Z5254,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2122 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3085 124),(R Z7676 u24 24),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z542,Z4402,Z542,Z542⟩,⟨Z1412,Z5528,Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3417⟩,⟨⟨(R Z745 u16 16),Z4931,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),Z6018,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4969,Z894,Z894⟩,⟨(R Z1604 u127 127),(R (R Z6236 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2605 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4049,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,Z5128,Z1125,Z1125⟩,⟨Z1832,(R Z6472 u24 24),Z1832,Z1832⟩,⟨Z2870,(R Z7556 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,(R Z5357 u84 84),Z1317,Z1317⟩,⟨Z2209,(R Z6817 u64 64),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7769 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z565,Z4493,Z565,Z565⟩,⟨Z1451,Z5643,Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z7204,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z944,Z5006,Z944,Z944⟩,⟨(R Z1656 u80 80),(R (R Z6308 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u124 Z2665 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u102 Z282 102),Z4079,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1161,(R Z5197 u84 84),Z1161,Z1161⟩,⟨(R Z1865 u104 104),Z6546,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2953 62),(R Z7622 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4266 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1357,Z5432,Z1357,Z1357⟩,⟨Z2247,(R Z6848 u104 104),Z2247,Z2247⟩,Z3317⟩,⟨⟨Z594,Z4572,Z594,Z594⟩,⟨(R u93 Z1486 93),Z5774,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2502 49),Z7307,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,Z5067,Z997,Z997⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z6340 u16 16) u80 80),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2764,Z7495,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z328 72),Z4129,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1197,Z5229,Z1197,Z1197⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6630,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R Z3023 u60 60),(R Z7658 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z518,Z4347,Z518,Z518⟩,⟨Z1386,Z5495,Z1386,Z1386⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4910,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5986,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R Z7337 u24 24),Z2522,Z2522⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z5097,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,Z6396,Z1811,Z1811⟩,⟨(R u103 Z2819 103),(R Z7521 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z380 72),Z4166,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1255 29),Z5264,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2171 106),(R Z6778 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3089 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z546,Z4423,Z546,Z546⟩,⟨Z1416,Z5538,Z1416,Z1416⟩,⟨(R u109 Z2324 109),Z7084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩,⟨⟨Z750,(R Z4939 u84 84),Z750,Z750⟩,⟨(R u29 Z1554 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4979,Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),Z6256,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4055,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1134,Z5138,Z1134,Z1134⟩,⟨Z1836,(R (R Z6490 u24 24) u64 64),Z1836,Z1836⟩,⟨Z2879,(R Z7568 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z462,Z4213,Z462,Z462⟩,⟨Z1327,(R Z5376 u84 84),Z1327,Z1327⟩,⟨Z2215,(R (R Z6821 u24 24) u104 104),Z2215,Z2215⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7781 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,Z4515,Z573,Z573⟩,⟨(R Z1460 u84 84),Z5666,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7215 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,Z5016,Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6313 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4099,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1170 u24 24),(R Z5204 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1870 u104 104),Z6576,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u124 Z2976 124),(R Z7637 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4294 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1362,Z5439,Z1362,Z1362⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6856 u104 104),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,Z3321⟩,⟨⟨Z605,Z4678,Z605,Z605⟩,⟨(R u93 Z1490 93),(R Z5906 u24 24),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z7313,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1004,(R Z5075 u84 84),Z1004,Z1004⟩,⟨Z1765,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1765,Z1765⟩,⟨(R u102 Z2776 102),(R Z7505 u24 24),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u72 Z332 72),Z4135,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1229,Z5236,Z1229,Z1229⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),(R Z6652 u64 64),(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,⟨(R u124 Z3034 124),(R (R Z7662 u24 24) u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z525,Z4354,Z525,Z525⟩,⟨Z1396,Z5511,Z1396,Z1396⟩,⟨(R u124 Z2285 124),Z6949,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3373⟩,⟨⟨(R Z694 u16 16),Z4917,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),Z5994,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),(R (R Z7342 u24 24) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3877,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1083 93),Z5104,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R Z6404 u24 24),Z1820,Z1820⟩,⟨(R u103 Z2832 103),Z7527,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4171,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u93 Z1281 93),Z5298,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6782 u16 16) u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u124 Z3093 124),(R (R Z7711 u64 64) u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z551,Z4432,Z551,Z551⟩,⟨Z1424,Z5577,Z1424,Z1424⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7089,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3454⟩,⟨⟨(R Z774 u80 80),(R Z4947 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4956,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6192,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2589 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3882,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1114,Z5115,Z1114,Z1114⟩,⟨Z1825,Z6426,Z1825,Z1825⟩,⟨Z2846,Z7533,Z2846,Z2846⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z4176,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u93 Z1299 93),(R Z5329 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,(R Z6794 u24 24),Z2189,Z2189⟩,⟨(R u124 Z3098 124),Z7734,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z558,Z4454,Z558,Z558⟩,⟨(R Z1437 u60 60),Z5603,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7181,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3462⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z932 u84 84),Z4987,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1641,(R (R Z6296 u16 16) u80 80),Z1641,Z1641⟩,⟨(R Z2649 u60 60),(R (R Z7446 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4066,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1143,Z5152,Z1143,Z1143⟩,⟨Z1848,Z6510,Z1848,Z1848⟩,⟨(R Z2891 u104 104),(R Z7575 u24 24),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z476,Z4235,Z476,Z476⟩,⟨Z1344,(R Z5408 u84 84),Z1344,Z1344⟩,⟨Z2235,Z6833,Z2235,Z2235⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z581,Z4533,Z581,Z581⟩,⟨(R u29 Z1473 29),Z5698,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z7293 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z984 u84 84),(R Z5057 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6321 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z293 102),Z4106,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1181,Z5216,Z1181,Z1181⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z6602 u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u106 Z2992 106),(R (R Z7642 u24 24) u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u106 Z503 106),Z4318,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨(R u106 Z2270 106),(R Z6873 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3329⟩,⟨⟨(R Z614 u80 80),Z4696,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1495 93),Z5966,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z7321,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1012 u24 24),(R Z5084 u84 84),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u103 Z1796 103),Z6358,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2794,(R (R Z7511 u24 24) u64 64),Z2794,Z2794⟩⟩,⟨⟨Z340,Z4142,Z340,Z340⟩,⟨(R u72 Z1237 72),Z5248,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6753,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u124 Z3080 124),(R (R Z7672 u24 24) u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z538,Z4380,Z538,Z538⟩,⟨Z1409,Z5522,Z1409,Z1409⟩,⟨(R u45 Z2301 45),(R Z6958 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3385⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4925,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1527 93),Z6006,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),(R Z7382 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4966,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z6224,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨(R Z1119 u24 24),Z5122,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1829,(R Z6452 u24 24),Z1829,Z1829⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7551 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4198,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1311,(R Z5346 u84 84),Z1311,Z1311⟩,⟨Z2198,(R Z6806 u24 24),Z2198,Z2198⟩,⟨(R u124 Z3102 124),(R (R Z7747 u64 64) u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z562,Z4476,Z562,Z562⟩,⟨Z1445,Z5613,Z1445,Z1445⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7195 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,Z4997,Z941,Z941⟩,⟨(R Z1653 u80 80),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2653 u60 60),(R (R Z7454 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u72 Z276 72),Z4074,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1147,Z5183,Z1147,Z1147⟩,⟨Z1859,(R Z6540 u104 104),Z1859,Z1859⟩,⟨(R u49 Z2908 49),(R Z7587 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z488,(R Z4257 u84 84),Z488,Z488⟩,⟨Z1354,Z5421,Z1354,Z1354⟩,⟨Z2239,Z6841,Z2239,Z2239⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z590 u16 16),Z4568,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5738,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2492 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z991,Z5061,Z991,Z991⟩,⟨(R Z1735 u38 38),(R (R Z6328 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 Z2749 62),Z7490,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4124,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1193,Z5223,Z1193,Z1193⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z6616 u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u63 Z3016 63),(R (R Z7651 u24 24) u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z512,Z4329,Z512,Z512⟩,⟨Z1383,Z5468,Z1383,Z1383⟩,⟨(R u124 Z2276 124),Z6903,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4907,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),Z5976,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),(R Z7334 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1051 29),Z5091,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1800,Z6378,Z1800,Z1800⟩,⟨(R Z2810 u39 39),Z7516,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),Z4150,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u72 Z1247 72),Z5258,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2128 109),Z6766,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3086 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z543,Z4403,Z543,Z543⟩,⟨Z1413,Z5532,Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3422⟩,⟨⟨(R Z746 u16 16),Z4932,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),Z6022,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z4973,Z900,Z900⟩,⟨Z1606,Z6238,Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4050,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,Z5132,Z1127,Z1127⟩,⟨Z1833,(R Z6484 u24 24),Z1833,Z1833⟩,⟨Z2871,(R Z7563 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z455,Z4207,Z455,Z455⟩,⟨Z1321,(R Z5358 u84 84),Z1321,Z1321⟩,⟨Z2210,(R Z6818 u24 24),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7770 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z567,Z4494,Z567,Z567⟩,⟨(R u124 Z1452 124),Z5653,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7205,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z955,Z5007,Z955,Z955⟩,⟨(R Z1657 u80 80),(R (R Z6309 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u124 Z2671 124),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u72 Z284 72),Z4080,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1164,(R Z5198 u84 84),Z1164,Z1164⟩,⟨(R Z1866 u104 104),Z6548,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2964 62),(R Z7634 u24 24),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4270 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨Z2249,Z6849,Z2249,Z2249⟩,Z3318⟩,⟨⟨Z595,Z4573,Z595,Z595⟩,⟨(R u93 Z1487 93),Z5775,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R Z7308 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,Z5068,Z998,Z998⟩,⟨(R u102 Z1751 102),(R (R Z6342 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2770 102),(R Z7500 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u72 Z329 72),Z4130,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1198,Z5230,Z1198,Z1198⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6632,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u124 Z3028 124),(R (R Z7659 u24 24) u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z519,Z4349,Z519,Z519⟩,⟨Z1392,Z5499,Z1392,Z1392⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4911,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5988,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),(R Z7339 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z5098,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R Z6398 u64 64),Z1815,Z1815⟩,⟨Z2820,Z7522,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z382 72),Z4167,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1260 29),Z5271,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2176 106),(R (R Z6779 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u124 Z3090 124),(R Z7682 u24 24),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z547,Z4426,Z547,Z547⟩,⟨Z1418,Z5545,Z1418,Z1418⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z7085,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,Z3434⟩,⟨⟨(R Z771 u80 80),(R Z4940 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),Z6114,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4980,Z926,Z926⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6268,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R Z4058 u84 84),Z247,Z247⟩,⟨Z1136,Z5142,Z1136,Z1136⟩,⟨Z1837,(R (R Z6492 u24 24) u64 64),Z1837,Z1837⟩,⟨Z2881,(R Z7569 u24 24),Z2881,Z2881⟩⟩,⟨⟨Z465,Z4215,Z465,Z465⟩,⟨Z1328,(R Z5377 u84 84),Z1328,Z1328⟩,⟨Z2223,(R Z6822 u24 24),Z2223,Z2223⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7797 u104 104),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z574,Z4516,Z574,Z574⟩,⟨(R u29 Z1468 29),Z5667,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7227 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z962,Z5017,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2693 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4101,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1171 u24 24),Z5209,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6578,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u106 Z2982 106),(R Z7638 u24 24),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z499,(R Z4295 u84 84),Z499,Z499⟩,⟨Z1368,Z5443,Z1368,Z1368⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z6857 u104 104),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,Z3323⟩,⟨⟨Z606,Z4680,Z606,Z606⟩,⟨(R u93 Z1491 93),Z5938,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z7314,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1005,(R Z5077 u84 84),Z1005,Z1005⟩,⟨(R Z1787 u39 39),Z6349,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u102 Z2779 102),(R Z7506 u24 24),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4136,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u72 Z1230 72),Z5237,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z6666,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R u124 Z3035 124),(R (R Z7663 u24 24) u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z529,Z4369,Z529,Z529⟩,⟨Z1400,Z5515,Z1400,Z1400⟩,⟨(R u124 Z2287 124),Z6950,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3375⟩,⟨⟨(R Z695 u16 16),(R Z4921 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5998 u104 104),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2530 49),Z7346,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3878,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨Z1821,Z6406,Z1821,Z1821⟩,⟨(R Z2835 u127 127),Z7528,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4172,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u93 Z1286 93),Z5299,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6786 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u124 Z3094 124),(R Z7722 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z554,Z4447,Z554,Z554⟩,⟨Z1425,Z5587,Z1425,Z1425⟩,⟨Z2382,(R Z7107 u24 24),Z2382,Z2382⟩,Z3455⟩,⟨⟨Z776,Z4952,Z776,Z776⟩,⟨(R u29 Z1565 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4960,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z6196,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3883,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1116 u24 24),Z5116,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1826,Z6436,Z1826,Z1826⟩,⟨Z2852,(R Z7538 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z406,(R Z4190 u84 84),Z406,Z406⟩,⟨Z1307,(R Z5335 u84 84),Z1307,Z1307⟩,⟨Z2192,Z6795,Z2192,Z2192⟩,⟨(R u124 Z3099 124),Z7735,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z559,Z4470,Z559,Z559⟩,⟨Z1440,Z5604,Z1440,Z1440⟩,⟨(R u45 Z2395 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u84 84),Z4991,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1645,(R (R Z6298 u16 16) u80 80),Z1645,Z1645⟩,⟨(R Z2650 u60 60),(R (R Z7447 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4069,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1144,Z5153,Z1144,Z1144⟩,⟨Z1852,Z6524,Z1852,Z1852⟩,⟨(R Z2892 u104 104),(R Z7576 u24 24),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z481 u42 42),Z4238,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1347,Z5418,Z1347,Z1347⟩,⟨Z2236,(R Z6838 u64 64),Z2236,Z2236⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z585,Z4535,Z585,Z585⟩,⟨(R u29 Z1474 29),Z5711,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7294 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z985 u84 84),Z5058,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,(R (R Z6322 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u62 Z2736 62),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z300,Z4107,Z300,Z300⟩,⟨Z1183,Z5217,Z1183,Z1183⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R Z6604 u104 104),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨Z2999,(R (R Z7644 u24 24) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z504 106),Z4322,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6880 u64 64),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3331⟩,⟨⟨Z615,Z4904,Z615,Z615⟩,⟨(R u93 Z1496 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z7323,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3855,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z5088,Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z6360,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u63 Z2796 63),Z7512,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4143,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u72 Z1241 72),Z5252,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6757,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u124 Z3083 124),(R Z7673 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z539,Z4398,Z539,Z539⟩,⟨Z1410,Z5526,Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R Z7056 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3390⟩,⟨⟨(R Z722 u110 110),Z4926,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1528 93),Z6008,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4967,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z6233 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z185 72),(R Z3911 u84 84),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1121 u24 24),Z5123,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,(R (R Z6464 u24 24) u104 104),Z1830,Z1830⟩,⟨Z2867,Z7553,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R Z5347 u84 84),Z1315,Z1315⟩,⟨Z2199,Z6807,Z2199,Z2199⟩,⟨(R u124 Z3103 124),Z7748,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z563,Z4490,Z563,Z563⟩,⟨(R u124 Z1446 124),Z5638,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2412 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,Z4998,Z942,Z942⟩,⟨Z1654,(R (R (R Z6304 u16 16) u24 24) u80 80),Z1654,Z1654⟩,⟨(R u124 Z2659 124),(R (R Z7455 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4075,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1148,(R Z5194 u84 84),Z1148,Z1148⟩,⟨Z1860,Z6542,Z1860,Z1860⟩,⟨Z2942,(R (R Z7611 u64 64) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z489 106),(R Z4258 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨Z2240,Z6842,Z2240,Z2240⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z591 u16 16),Z4569,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),Z5739,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2493 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z5062,Z992,Z992⟩,⟨(R Z1736 u42 42),(R (R Z6330 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u62 Z2752 62),Z7491,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4126 u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1195,Z5224,Z1195,Z1195⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z6624 u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u63 Z3017 63),(R Z7653 u24 24),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z513,Z4332,Z513,Z513⟩,⟨Z1384,Z5469,Z1384,Z1384⟩,⟨Z2277,Z6918,Z2277,Z2277⟩,Z3339⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4908,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R (R Z7335 u24 24) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z5092,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1808 103),Z6388,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2816 103),Z7517,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4151,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1249 u84 84),Z5262,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u106 Z2164 106),Z6768,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 Z3087 124),(R Z7678 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z544,Z4406,Z544,Z544⟩,⟨Z1414,Z5536,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z7082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3427⟩,⟨⟨(R Z747 u16 16),Z4933,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R Z6026 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z4974,Z905,Z905⟩,⟨(R (R Z1627 u16 16) u24 24),Z6240,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2614 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1128,Z5133,Z1128,Z1128⟩,⟨Z1834,(R Z6488 u24 24),Z1834,Z1834⟩,⟨Z2873,(R Z7565 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z459,Z4211,Z459,Z459⟩,⟨Z1322,(R Z5367 u84 84),Z1322,Z1322⟩,⟨Z2211,(R Z6819 u24 24),Z2211,Z2211⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7775 u64 64) u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z568,Z4495,Z568,Z568⟩,⟨(R u124 Z1455 124),Z5658,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2435,Z7209,Z2435,Z2435⟩,Z3501⟩⟩,⟨⟨⟨Z61,Z3763,Z61,Z61⟩,⟨Z958,Z5008,Z958,Z958⟩,⟨(R Z1658 u80 80),(R (R Z6310 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2677 u84 84),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u72 Z285 72),Z4083,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1167,(R Z5202 u84 84),Z1167,Z1167⟩,⟨(R Z1867 u104 104),(R Z6572 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7635 u24 24) u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z496,(R Z4275 u84 84),Z496,Z496⟩,⟨Z1359,Z5437,Z1359,Z1359⟩,⟨Z2251,Z6850,Z2251,Z2251⟩,Z3319⟩,⟨⟨Z599,Z4675,Z599,Z599⟩,⟨(R u93 Z1488 93),Z5779,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z7309,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z999,Z5069,Z999,Z999⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6344 u16 16) u80 80),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u102 Z2772 102),(R Z7501 u24 24),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4132,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1199,Z5231,Z1199,Z1199⟩,⟨Z2047,Z6644,Z2047,Z2047⟩,⟨(R u124 Z3029 124),(R (R Z7660 u24 24) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z522,Z4350,Z522,Z522⟩,⟨Z1394,Z5509,Z1394,Z1394⟩,⟨(R u106 Z2283 106),Z6946,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4915,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5990,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2525 49),(R Z7340 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u93 Z1077 93),Z5102,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R Z6400 u64 64),Z1818,Z1818⟩,⟨(R u103 Z2823 103),Z7524,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z385 72),Z4169,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1261 29),Z5272,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2177 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3091 124),(R (R Z7684 u24 24) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z548,Z4430,Z548,Z548⟩,⟨Z1419,Z5546,Z1419,Z1419⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7086,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3451⟩,⟨⟨(R Z772 u80 80),(R Z4941 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z6146,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,(R (R Z7406 u16 16) u80 80),Z2575,Z2575⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z4981,Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6270,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2626,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z255,(R Z4059 u84 84),Z255,Z255⟩,⟨Z1139,Z5143,Z1139,Z1139⟩,⟨Z1838,Z6496,Z1838,Z1838⟩,⟨Z2884,(R Z7571 u24 24),Z2884,Z2884⟩⟩,⟨⟨Z470,Z4216,Z470,Z470⟩,⟨Z1329,(R Z5378 u84 84),Z1329,Z1329⟩,⟨Z2224,(R Z6823 u24 24),Z2224,Z2224⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7802 u64 64) u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z575,Z4529,Z575,Z575⟩,⟨(R u29 Z1469 29),Z5668,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7232 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,Z5042,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4102,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R Z1172 u24 24),Z5210,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1969 102),Z6580,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7639 u24 24),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4298 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6862 u64 64) u104 104),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3324⟩,⟨⟨Z611,Z4693,Z611,Z611⟩,⟨(R u93 Z1492 93),Z5946,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z7316,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1009,(R Z5078 u84 84),Z1009,Z1009⟩,⟨(R Z1788 u39 39),Z6350,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2782 u126 126),(R Z7507 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z334 72),Z4138,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1231,Z5241,Z1231,Z1231⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),Z6673,(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,⟨Z3041,(R (R (R Z7666 u24 24) u64 64) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z530,Z4370,Z530,Z530⟩,⟨Z1406,Z5516,Z1406,Z1406⟩,⟨(R u124 Z2288 124),Z6952,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3380⟩,⟨⟨Z696,Z4922,Z696,Z696⟩,⟨(R u29 Z1508 29),(R Z6000 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩⟩,⟨⟨⟨Z165,Z3879,Z165,Z165⟩,⟨Z1101,Z5109,Z1101,Z1101⟩,⟨Z1822,Z6408,Z1822,Z1822⟩,⟨Z2840,Z7529,Z2840,Z2840⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4173,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1287 93),Z5303,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6787 u16 16) u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u124 Z3095 124),(R Z7726 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z555,Z4449,Z555,Z555⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨(R u45 Z2383 45),(R (R Z7117 u24 24) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3456⟩,⟨⟨Z830,Z4953,Z830,Z830⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6180,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2579 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4961,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z6200,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3884,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1117 u24 24),Z5117,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1827,Z6444,Z1827,Z1827⟩,⟨(R (R Z2862 u24 24) u64 64),Z7546,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4194,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,(R Z5341 u84 84),Z1309,Z1309⟩,⟨Z2193,Z6800,Z2193,Z2193⟩,⟨(R u124 Z3100 124),(R Z7741 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z560,Z4471,Z560,Z560⟩,⟨Z1442,Z5611,Z1442,Z1442⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z4992,Z934,Z934⟩,⟨Z1647,(R (R Z6300 u16 16) u80 80),Z1647,Z1647⟩,⟨Z2651,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4070,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1145,Z5178,Z1145,Z1145⟩,⟨Z1853,Z6534,Z1853,Z1853⟩,⟨(R u49 Z2895 49),(R (R Z7577 u24 24) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4240,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1348,Z5419,Z1348,Z1348⟩,⟨Z2237,Z6839,Z2237,Z2237⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z586 u16 16),Z4538,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1475 29),Z5712,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z986 u84 84),Z5059,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z6324 u16 16) u80 80),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u62 Z2743 62),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z314,Z4122,Z314,Z314⟩,⟨Z1184,Z5218,Z1184,Z1184⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z6606 u104 104),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u63 Z3011 63),(R Z7645 u24 24),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4325,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1381,Z5460,Z1381,Z1381⟩,⟨(R u106 Z2272 106),(R Z6882 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3333⟩,⟨⟨(R Z616 u80 80),(R Z4905 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R Z7324 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3856,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z5089,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),Z6368,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u63 Z2802 63),Z7513,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z342 103),Z4147,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1242,Z5253,Z1242,Z1242⟩,⟨(R u109 Z2121 109),(R Z6763 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3084 124),(R Z7674 u24 24),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z541,Z4401,Z541,Z541⟩,⟨Z1411,Z5527,Z1411,Z1411⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7068 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3412⟩,⟨⟨Z724,Z4927,Z724,Z724⟩,⟨(R u93 Z1529 93),Z6014,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,Z4968,Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3927,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1122,Z5127,Z1122,Z1122⟩,⟨Z1831,(R Z6468 u24 24),Z1831,Z1831⟩,⟨Z2868,Z7555,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z441 65),Z4203,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,(R Z5353 u84 84),Z1316,Z1316⟩,⟨Z2205,Z6812,Z2205,Z2205⟩,⟨(R u124 Z3104 124),(R Z7753 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z564,Z4492,Z564,Z564⟩,⟨(R u124 Z1449 124),Z5639,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7203 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z5002,Z943,Z943⟩,⟨(R Z1655 u80 80),(R (R Z6306 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2660,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z281,Z4077,Z281,Z281⟩,⟨Z1160,(R Z5195 u84 84),Z1160,Z1160⟩,⟨Z1864,Z6544,Z1864,Z1864⟩,⟨Z2946,(R Z7617 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z491,(R Z4262 u84 84),Z491,Z491⟩,⟨Z1356,Z5426,Z1356,Z1356⟩,⟨Z2242,(R Z6847 u64 64),Z2242,Z2242⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z593,Z4571,Z593,Z593⟩,⟨(R u93 Z1485 93),Z5743,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,Z5063,Z993,Z993⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6334 u16 16) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u102 Z2763 102),Z7494,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4128 u84 84),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1196,Z5225,Z1196,Z1196⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z6628 u64 64) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u63 Z3018 63),(R Z7654 u24 24),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z516,Z4345,Z516,Z516⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨(R u124 Z2278 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4909,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5984 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R Z7336 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,Z5096,Z1065,Z1065⟩,⟨(R u103 Z1809 103),Z6392,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2817,Z7520,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z346 103),Z4152,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨(R u106 Z2170 106),Z6772,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3088 124),(R Z7679 u24 24),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z545,Z4422,Z545,Z545⟩,⟨Z1415,Z5537,Z1415,Z1415⟩,⟨(R u109 Z2323 109),(R Z7083 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3430⟩,⟨⟨(R Z748 u16 16),(R Z4938 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R Z6028 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z4975,Z906,Z906⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6248 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z5134,Z1133,Z1133⟩,⟨Z1835,(R (R Z6489 u24 24) u64 64),Z1835,Z1835⟩,⟨Z2875,(R Z7567 u24 24),Z2875,Z2875⟩⟩,⟨⟨Z460,Z4212,Z460,Z460⟩,⟨Z1323,(R Z5368 u84 84),Z1323,Z1323⟩,⟨Z2212,(R Z6820 u24 24),Z2212,Z2212⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7776,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z569,Z4498,Z569,Z569⟩,⟨(R u124 Z1458 124),Z5659,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2456 u64 64),Z7213,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z959,Z5015,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6312 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2681,(R (R Z7468 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4084,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1169 u24 24),(R Z5203 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u104 104),Z6574,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z7636 u24 24),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z497,(R Z4293 u84 84),Z497,Z497⟩,⟨Z1360,Z5438,Z1360,Z1360⟩,⟨Z2260,(R Z6855 u64 64),Z2260,Z2260⟩,Z3320⟩,⟨⟨Z600,Z4677,Z600,Z600⟩,⟨(R u93 Z1489 93),Z5853,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z7310,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,(R Z5074 u84 84),Z1003,Z1003⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2773,(R Z7503 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z331 72),Z4134,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1200,Z5235,Z1200,Z1200⟩,⟨(R (R Z2051 u38 38) u39 39),Z6648,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u124 Z3033 124),(R (R Z7661 u24 24) u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z524,Z4351,Z524,Z524⟩,⟨Z1395,Z5510,Z1395,Z1395⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6948,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3372⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨(R u29 Z1505 29),Z5992,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R Z7341 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,⟨(R u93 Z1082 93),Z5103,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,(R Z6401 u24 24),Z1819,Z1819⟩,⟨(R u103 Z2829 103),Z7525,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z391 72),Z4170,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1278,Z5273,Z1278,Z1278⟩,⟨(R u106 Z2182 106),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3092 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z550,Z4431,Z550,Z550⟩,⟨Z1421,Z5572,Z1421,Z1421⟩,⟨(R u45 Z2333 45),Z7088,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩,⟨⟨(R Z773 u80 80),(R Z4942 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6173 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2576 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),Z4985,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6293 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2628,(R (R Z7444 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z264,Z4061,Z264,Z264⟩,⟨Z1140,Z5144,Z1140,Z1140⟩,⟨Z1844,Z6500,Z1844,Z1844⟩,⟨(R Z2889 u104 104),(R Z7572 u24 24),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z471,Z4231,Z471,Z471⟩,⟨Z1330,(R Z5403 u84 84),Z1330,Z1330⟩,⟨Z2225,(R (R Z6828 u24 24) u64 64),Z2225,Z2225⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7816 u64 64) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z579,Z4531,Z579,Z579⟩,⟨(R u29 Z1470 29),Z5693,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7241,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z5043,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,Z4103,Z290,Z290⟩,⟨(R Z1173 u24 24),Z5211,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z6592,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R u124 Z2987 124),(R Z7640 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u106 Z501 106),Z4314,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨(R Z2267 u60 60),Z6863,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3325⟩,⟨⟨(R Z612 u80 80),Z4694,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z5962,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z7318,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1010 u24 24),(R Z5082 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1789,Z6352,Z1789,Z1789⟩,⟨Z2787,(R Z7509 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4139,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u72 Z1235 72),Z5242,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6748,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z3051 u127 127),(R Z7667 u24 24),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z531,Z4374,Z531,Z531⟩,⟨Z1407,Z5517,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6953,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3382⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4923,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6002,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2532 49),Z7380,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3880,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1102,Z5110,Z1102,Z1102⟩,⟨Z1823,(R Z6420 u104 104),Z1823,Z1823⟩,⟨Z2841,(R Z7530 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4174,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u93 Z1292 93),(R Z5322 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u124 Z3096 124),(R Z7729 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z556,Z4450,Z556,Z556⟩,⟨Z1430,Z5598,Z1430,Z1430⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7173 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4954,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z6184,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28775 ok28775)
