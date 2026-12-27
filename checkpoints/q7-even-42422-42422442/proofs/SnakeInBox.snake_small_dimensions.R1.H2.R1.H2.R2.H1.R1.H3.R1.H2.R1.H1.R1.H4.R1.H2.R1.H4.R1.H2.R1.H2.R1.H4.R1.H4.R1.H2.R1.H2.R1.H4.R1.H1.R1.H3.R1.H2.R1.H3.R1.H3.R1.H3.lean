import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s18294 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298077833243826683932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362543159) (lf 1044953871812460580) (lf 4362543159) (lf 4362543159)) (lf 16577781927) (lf 3252619)) (node (node (lf 918828892453707914) (lf 8855401021365870575662) (lf 918828892453707914) (lf 918828892453707914)) (lf 57729796874309) (lf 62129856946281) (lf 963857187447791646)) (node (node (lf 12953313437) (lf 972867688592605192) (lf 12953313437) (lf 12953313437)) (lf 16309182611) (lf 1153056760913527000) (lf 98966515908636)) (node (node (lf 8560118005452542083208) (lf 1153003977911222292) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1827031) (lf 3522845) (lf 131953475846196))) (node (node (node (lf 2483134469) (lf 7379517371482252951582) (lf 2483134469) (lf 2483134469)) (node (lf 516123) (lf 972885284000137272) (lf 516123) (lf 516123)) (lf 7449976939) (lf 10940022812)) (node (node (lf 14161207443) (lf 864791189650931766) (lf 14161207443) (lf 14161207443)) (lf 13758980235) (lf 1085498367919587536) (lf 1144008874291871788)) (node (node (lf 88255274414894044026257412) (lf 8560172030501967134728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14967054551) (lf 14093884496544902398014) (lf 105563719991326)) (node (node (lf 131403384938639) (lf 7674728321559367811092) (lf 131403384938639) (lf 131403384938639)) (lf 15101305041) (lf 3178801) (lf 123158187999296))) (node (node (node (lf 2617434119) (lf 9298239963929923944478) (lf 2617434119) (lf 2617434119)) (node (lf 8523358271) (lf 1153051260133146692) (lf 8523358271) (lf 8523358271)) (lf 139104396091621) (lf 13691543628)) (node (node (lf 5838725143) (lf 1144019866924777536) (lf 5838725143) (lf 5838725143)) (lf 8707800064226900869260) (lf 16443547829) (lf 100061195821110)) (node (node (lf 1384489) (lf 5460875833932270125068) (lf 1384489) (lf 1384489)) (lf 1810635) (lf 141304358772929) (lf 117659019165736)) (node (node (lf 1482805) (lf 7231871356900223533078) (lf 1482805) (lf 1482805)) (lf 1990819) (lf 3490125) (lf 15033172052))) (node (node (node (lf 109962438189190) (lf 9298023798844391161900) (lf 109962438189190) (lf 109962438189190)) (node (lf 46734412161093) (lf 140753327816812) (lf 46734412161093) (lf 46734412161093)) (lf 69826438324271) (lf 810733699330375708)) (node (node (lf 3825393673) (lf 7231754255613330292744) (lf 3825393673) (lf 3825393673)) (lf 62128917192781) (lf 140204310192311) (lf 138549404860500)) (node (node (lf 57727112224777) (lf 972885281047347212) (lf 57727112224777) (lf 57727112224777)) (lf 15101305037) (lf 3383707) (lf 100067235512366)) (node (node (lf 93696104730989123407855638) (lf 8707908120375079010326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906676901) (lf 3408225) (lf 7527028272577902870556)))) (node (node (node (node (lf 1335429) (lf 1144000075715477532) (lf 1335429) (lf 1335429)) (node (lf 3825639465) (lf 1153049058962374692) (lf 3825639465) (lf 3825639465)) (lf 13282128667113555558440) (lf 3375485)) (node (node (lf 1215997189164187654) (lf 7379562419573154644020) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 14027399365) (lf 7584211049) (lf 1144001175226966046)) (node (node (lf 12886196380) (lf 7231871349203642138632) (lf 12886196380) (lf 12886196380)) (lf 12544200348022960848916) (lf 1153056760108089528) (lf 112160655638556)) (node (node (lf 7315234859) (lf 8560027921910960783380) (lf 7315234859) (lf 7315234859)) (lf 1826975) (lf 3490079) (lf 109963377180726))) (node (node (node (lf 10000343173) (lf 9371765731446508404766) (lf 10000343173) (lf 10000343173)) (node (lf 1581229) (lf 8560226100085774745656) (lf 1581229) (lf 1581229)) (lf 130857723322570) (lf 11275624488)) (node (node (lf 5704491029) (lf 9371846809433940754486) (lf 5704491029) (lf 5704491029)) (lf 42336231399437) (lf 7986913395) (lf 864790095440904244)) (node (node (lf 8412526040113757855906) (lf 1153029265873731592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14430134423) (lf 140754603131102) (lf 117658348077086)) (node (node (lf 130853629116558) (lf 8781532965983954173972) (lf 130853629116558) (lf 130853629116558)) (lf 17248821457) (lf 3359031) (lf 112163608428616))) (node (node (node (lf 1122439) (lf 810740297540993064) (lf 1122439) (lf 1122439)) (node (lf 4228243487) (lf 1098997070293794896) (lf 4228243487) (lf 4228243487)) (lf 139104396091565) (lf 14362632278)) (node (node (lf 100615985488019) (lf 963882476215369804) (lf 100615985488019) (lf 100615985488019)) (lf 1827025) (lf 69826975162455) (lf 105564055699520)) (node (node (lf 57727112241189) (lf 7231790286609372577804) (lf 57727112241189) (lf 57727112241189)) (lf 122060556353738) (lf 17248952545) (lf 95669054717996)) (node (node (lf 11363446580124630417428) (lf 1153022669743390742) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7047258149) (lf 3539285) (lf 123159664394326))) (node (node (node (lf 111060205011083) (lf 9371864818334892130348) (lf 111060205011083) (lf 111060205011083)) (node (lf 125358017413317) (lf 1153052362060709992) (lf 125358017413317) (lf 125358017413317)) (lf 16175194343) (lf 89620667334684)) (node (node (lf 237595) (lf 7231790284410349322248) (lf 237595) (lf 237595)) (lf 16174948557) (lf 17249001657) (lf 1135024762163740739)) (node (node (lf 57728185999369) (lf 1062968268711362572) (lf 57728185999369) (lf 57728185999369)) (lf 14832738461) (lf 3162383) (lf 11677630510)) (node (node (lf 135802102669479) (lf 972868789983297572) (lf 135802102669479) (lf 135802102669479)) (lf 7449944167) (lf 3195235) (lf 7527055294175667142684)))) (node (node (node (node (lf 1204363) (lf 774706002963824670) (lf 1204363) (lf 1204363)) (node (lf 12416639157) (lf 972891879862042662) (lf 12416639157) (lf 12416639157)) (lf 15638241481) (lf 3506557)) (node (node (lf 96217938911367) (lf 9371846808334429126708) (lf 96217938911367) (lf 96217938911367)) (lf 14027399305) (lf 7584161873) (lf 1134999476013858856)) (node (node (lf 303139) (lf 1153012773199069192) (lf 303139) (lf 303139)) (lf 1761367) (lf 2072701) (lf 131951865233436)) (node (node (lf 59926403915789) (lf 7674593213570546450452) (lf 59926403915789) (lf 59926403915789)) (lf 193520556818524) (lf 3227941) (lf 123157516910646))) (node (node (node (lf 11074117765) (lf 8265042151815214858270) (lf 11074117765) (lf 11074117765)) (node (lf 1482909) (lf 972891881875308612) (lf 1482909) (lf 1482909)) (lf 62129722466349) (lf 12080021539)) (node (node (lf 99516339626131) (lf 9371954895824997842998) (lf 99516339626131) (lf 99516339626131)) (lf 59928551661581) (lf 135256306770130) (lf 963869282075697204)) (node (node (lf 1368103) (lf 1153035862943596552) (lf 1368103) (lf 1368103)) (lf 15101272265) (lf 141304359002353) (lf 94569274638376)) (node (node (lf 4362461225) (lf 8707800032884510294036) (lf 4362461225) (lf 4362461225)) (lf 1892581) (lf 3350935) (lf 138551887888456))) (node (node (node (lf 1237127) (lf 9298077839840896450600) (lf 1237127) (lf 1237127)) (node (lf 175926223028280) (lf 8781695128555888640080) (lf 175926223028280) (lf 175926223028280)) (lf 9298240007368016167116) (lf 16107044931)) (node (node (lf 118209782210711) (lf 9372081008709192351820) (lf 118209782210711) (lf 118209782210711)) (lf 1958091) (lf 17114783987) (lf 1008911876090257472)) (node (node (lf 31338833174537) (lf 8707529812508821061644) (lf 31338833174537) (lf 31338833174537)) (lf 8389402717) (lf 9482770506746634698944) (lf 109962706092076)) (node (node (lf 1098979476296204436) (lf 9076680872263355498518) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 7852564517) (lf 3490135) (lf 131956428636256))) (node (node (node (lf 9887797121270128132100) (lf 9371756733043346669614) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 125358017388676) (lf 16175194287) (lf 1134996726765027356)) (node (node (lf 1279072873654468628) (lf 6789077433839769534472) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 123709085556937) (lf 17248985321) (lf 1135039058432458864)) (node (node (lf 128105521160359) (lf 8559955861018387841038) (lf 128105521160359) (lf 128105521160359)) (lf 6510338079) (lf 3277079) (lf 139649654702126)) (node (node (lf 135252279746726) (lf 8560118002699601379364) (lf 135252279746726) (lf 135252279746726)) (lf 7986798631) (lf 3211625) (lf 7527091322972686172188)))) (node (node (node (node (lf 1089541) (lf 9297942726354516951070) (lf 1089541) (lf 1089541)) (node (lf 12416622761) (lf 1071975469710950438) (lf 12416622761) (lf 12416622761)) (lf 132506789159081) (lf 3408255)) (node (node (lf 783713206178758790) (lf 9298077846437966217268) (lf 783713206178758790) (lf 783713206178758790)) (lf 119310502109321) (lf 132507057856721) (lf 864785697394393132)) (node (node (lf 1351843) (lf 8560117987306438590472) (lf 1351843) (lf 1351843)) (lf 1540295950055694358) (lf 141304224719085) (lf 94568603549726)) (node (node (lf 1433647) (lf 7674674278363839266836) (lf 1433647) (lf 1433647)) (lf 15101321433) (lf 3162407) (lf 109964048269376))) (node (node (node (lf 7231862348606289805445) (lf 8855355976573503766558) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2072733) (lf 1062968272469459012) (lf 2072733) (lf 2072733)) (lf 139104396091627) (lf 12886237248)) (node (node (lf 98966046916740) (lf 8855355995265201438784) (lf 98966046916740) (lf 98966046916740)) (lf 130306960629957) (lf 13724904574675183108148) (lf 1144013272338382900)) (node (node (lf 100617059377319) (lf 8707908112678497615880) (lf 100617059377319) (lf 100617059377319)) (lf 778323) (lf 17249067233) (lf 105564391079976)) (node (node (lf 7583834157) (lf 140751985082388) (lf 7583834157) (lf 7583834157)) (lf 1925351) (lf 3506497) (lf 131955086458956))) (node (node (node (lf 9740205152082650513412) (lf 9371756731943835041836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 565315) (lf 1153052360450097232) (lf 565315) (lf 565315)) (lf 9298226494919463764140) (lf 711654507528044572)) (node (node (lf 963870385950048390) (lf 140747420688404) (lf 963870385950048390) (lf 963870385950048390)) (lf 1071978771065159822) (lf 17114783959) (lf 112161125466188)) (node (node (lf 2751766537) (lf 7674584201973245181964) (lf 2751766537) (lf 2751766537)) (lf 6241820701) (lf 3416479) (lf 131952938975276)) (node (node (lf 65424767508503) (lf 8707800033984021921814) (lf 65424767508503) (lf 65424767508503)) (lf 15638241477) (lf 3440987) (lf 139654083887216))) (node (node (node (lf 112711552835717) (lf 7527136368864564609070) (lf 112711552835717) (lf 112711552835717)) (lf 1892567) (lf 16040911023) (lf 819744752982736926)) (node (node (lf 10551960982613777399830) (lf 8559964864919107715080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1080987069898653896) (lf 17248887001) (lf 86871887822876)) (node (node (lf 128105521160329) (lf 1153052356020912142) (lf 128105521160329) (lf 128105521160329)) (lf 15101321431) (lf 3375389) (lf 112162266251316)) (node (node (lf 1515577) (lf 8560226089090658467876) (lf 1515577) (lf 1515577)) (lf 16577847527) (lf 3285391) (lf 9371810766343270563868))))) (node (node (node (node (node (lf 1106053) (lf 9371864809538799108124) (lf 1106053) (lf 1106053)) (node (lf 3825655849) (lf 1062968270321975332) (lf 3825655849) (lf 3825655849)) (lf 1892519) (lf 3449251)) (node (node (lf 918828892453707908) (lf 9298122879135705120814) (lf 918828892453707908) (lf 918828892453707908)) (lf 44535120437257) (lf 62129856946257) (lf 1008893184392585246)) (node (node (lf 15100797085) (lf 8560027915313891016712) (lf 15100797085) (lf 15100797085)) (lf 133055269986450) (lf 1153056760913526968) (lf 100066027552796)) (node (node (lf 1044936279962468488) (lf 7231862348601457147924) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 17114587351) (lf 3359007) (lf 138550545711156))) (node (node (node (lf 2483200005) (lf 7527091324072197799966) (lf 2483200005) (lf 2483200005)) (node (lf 1007679) (lf 8560172056890246201400) (lf 1007679) (lf 1007679)) (lf 16040960235) (lf 10469531676)) (node (node (lf 115458788458643) (lf 9298023804341949300790) (lf 115458788458643) (lf 115458788458643)) (lf 1925323) (lf 1153054011731837136) (lf 1135002774548742190)) (node (node (lf 99517413531813) (lf 8707745983091911983112) (lf 99517413531813) (lf 99517413531813)) (lf 16577667287) (lf 14093884496544365527102) (lf 109961766567966)) (node (node (lf 11745411214) (lf 972885281584218132) (lf 11745411214) (lf 11745411214)) (lf 17248821469) (lf 3211569) (lf 131954281152576))) (node (node (node (lf 9597689991) (lf 7084324435803647606824) (lf 9597689991) (lf 9597689991)) (node (lf 4228309039) (lf 1044953874765250640) (lf 4228309039) (lf 4228309039)) (lf 132507057823949) (lf 13690830915)) (node (node (lf 5838921751) (lf 9371909865326282195008) (lf 5838921751) (lf 5838921751)) (lf 8707854109071898132620) (lf 1135041812513980596) (lf 1135007172595253302)) (node (node (lf 2751782949) (lf 6051198665889813790732) (lf 2751782949) (lf 2751782949)) (lf 1827027) (lf 17249050865) (lf 131952670539816)) (node (node (lf 64325255864357) (lf 7231952421693516349462) (lf 64325255864357) (lf 64325255864357)) (lf 1089999768121016482) (lf 3375445) (lf 16107044948))) (node (node (node (lf 109962438189188) (lf 918828887621337132) (lf 109962438189188) (lf 109962438189188)) (node (lf 97926681115943859833552900) (lf 140753462034542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 69826438291503) (lf 819744752848519196)) (node (node (lf 3825377289) (lf 972854494452875272) (lf 3825377289) (lf 3825377289)) (lf 62128917192777) (lf 9372058511608756486326) (lf 139646433132611)) (node (node (lf 3825541129) (lf 972891878117212172) (lf 3825541129) (lf 3825541129)) (lf 16980386013) (lf 3178761) (lf 105564793733166)) (node (node (lf 93696104703966975552176150) (lf 1153049058022850582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16443547845) (lf 3490145) (lf 7084324429206577840156)))) (node (node (node (node (lf 1138823) (lf 6420241643651337650206) (lf 1138823) (lf 1138823)) (node (lf 4362543145) (lf 7231952430489609371686) (lf 4362543145) (lf 4362543145)) (lf 16175145191) (lf 3391869)) (node (node (lf 96217938911371) (lf 7527136372163099492404) (lf 96217938911371) (lf 96217938911371)) (lf 14564270277) (lf 7584211025) (lf 774711505823563816)) (node (node (lf 15033680028) (lf 7674593206973476683784) (lf 15033680028) (lf 15033680028)) (lf 12544308438262509879316) (lf 1153055660596461752) (lf 10469670940)) (node (node (lf 3020201997) (lf 9002749779680795328532) (lf 3020201997) (lf 3020201997)) (lf 17114587295) (lf 3522847) (lf 112162400469046))) (node (node (node (lf 11074084997) (lf 7527136360068471586846) (lf 11074084997) (lf 11074084997)) (node (lf 1581213) (lf 1153035866164822072) (lf 1581213) (lf 1581213)) (lf 1941613) (lf 11544059948)) (node (node (lf 5704687637) (lf 7896125297933001785398) (lf 5704687637) (lf 5704687637)) (lf 59928820162629) (lf 16577896691) (lf 864790088998453300)) (node (node (lf 8412490009117514285188) (lf 972891877848776712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16577650839) (lf 140754603065566) (lf 131951999451166)) (node (node (lf 3154485289) (lf 1153029266679037972) (lf 3154485289) (lf 3154485289)) (lf 9445746397716005191888) (lf 3424567) (lf 13422461000))) (node (node (node (lf 10134610055) (lf 8855247895680004816936) (lf 10134610055) (lf 10134610055)) (node (lf 8523341871) (lf 1108004269548552272) (lf 8523341871) (lf 8523341871)) (lf 132507057627309) (lf 14362001475)) (node (node (lf 118208171532435) (lf 1135019264605585484) (lf 118208171532435) (lf 118208171532435)) (lf 1958097) (lf 69826975162423) (lf 105558753960000)) (node (node (lf 3825541159) (lf 7674512144379207122956) (lf 3825541159) (lf 3825541159)) (lf 1810525) (lf 17248952513) (lf 98967589650476)) (node (node (lf 11363716797751741530132) (lf 7674728322658879438870) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7852630117) (lf 3359063) (lf 131955757547606))) (node (node (node (lf 1155085) (lf 8855401020266358947884) (lf 1155085) (lf 1155085)) (lf 112163609419908) (lf 132507192058031) (lf 85767544659996)) (node (node (lf 253979) (lf 7674512142180183867400) (lf 253979) (lf 253979)) (lf 15101206729) (lf 16577798361) (lf 1144031961552699459)) (node (node (lf 101716168335525) (lf 140751985016844) (lf 101716168335525) (lf 101716168335525)) (lf 1826911) (lf 3211535) (lf 117659421818926)) (node (node (lf 135802102669463) (lf 8560036937906308562980) (lf 135802102669463) (lf 135802102669463)) (lf 7986815079) (lf 3260771) (lf 7084360458003596869660)))) (node (node (node (node (lf 1335435) (lf 8855211861385427648542) (lf 1335435) (lf 1335435)) (node (lf 12953526455) (lf 8560226090190170095654) (lf 12953526455) (lf 12953526455)) (lf 15638241449) (lf 3539325)) (node (node (lf 10671480967) (lf 918833285667848244) (lf 10671480967) (lf 10671480967)) (lf 15638143177) (lf 132507192107241) (lf 1144006675268616232)) (node (node (lf 319523) (lf 7231952413996934955016) (lf 319523) (lf 319523)) (lf 1540295950055694418) (lf 1711436586065756252) (lf 138548935098396)) (node (node (lf 15906218149) (lf 972868788909555732) (lf 15906218149) (lf 15906218149)) (lf 1585320401457348688) (lf 3260709) (lf 131953610063926))) (node (node (node (lf 13221601413) (lf 9298059819944828796958) (lf 13221601413) (lf 13221601413)) (node (lf 2072757) (lf 8707800059272789360708) (lf 2072757) (lf 2072757)) (lf 68726792233005) (lf 12080930868)) (node (node (lf 810733704834072708) (lf 9371846814931498893376) (lf 810733704834072708) (lf 810733704834072708)) (lf 100344827939109294114947140) (lf 2007157) (lf 1008905279020490804)) (node (node (lf 88859811120685952419553314) (lf 1044953869933412360) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 123159866687688) (lf 141304359002337) (lf 95668786282536)) (node (node (lf 7583686697) (lf 1153035863748902932) (lf 7583686697) (lf 7583686697)) (lf 1925349) (lf 3375425) (lf 139651399532616))) (node (node (node (lf 1368199) (lf 7895990184446622285868) (lf 1368199) (lf 1368199)) (node (lf 1581241) (lf 1153049061915164752) (lf 1581241) (lf 1581241)) (lf 9298240007368016167084) (lf 16912769148)) (node (node (lf 819742003734659206) (lf 9298239994716249522262) (lf 819742003734659206) (lf 819742003734659206)) (lf 1663119) (lf 16577880279) (lf 1135012670153392192)) (node (node (lf 57728185999399) (lf 1153002877862707212) (lf 57728185999399) (lf 57728185999399)) (lf 6510321693) (lf 3162371) (lf 112161729380396)) (node (node (lf 1499191) (lf 1153029266813255702) (lf 1499191) (lf 1499191)) (lf 6778560549) (lf 3539287) (lf 138553498501216))) (node (node (node (lf 112710479093899) (lf 7084369475098456277038) (lf 112710479093899) (lf 112710479093899)) (lf 1761481) (lf 17114718443) (lf 1144000075715338268)) (node (node (lf 1279072873654468620) (lf 7231799291609604079624) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 132505178579145) (lf 17248985273) (lf 1144046257687216240)) (node (node (lf 128104447402121) (lf 7674584203072756809742) (lf 128104447402121) (lf 128104447402121)) (lf 8523604055) (lf 3375385) (lf 100067638165556)) (node (node (lf 135252279746710) (lf 1153022670682914852) (lf 135252279746710) (lf 135252279746710)) (lf 16040927463) (lf 3342697) (lf 7527136358968959959068)))) (node (node (node (node (lf 872488965) (lf 7379508364282998194206) (lf 872488965) (lf 872488965)) (node (lf 12953526441) (lf 1153049059096592422) (lf 12953526441) (lf 12953526441)) (lf 15638012073) (lf 3441023)) (node (node (lf 1543675923) (lf 9371864822732938641460) (lf 1543675923) (lf 1543675923)) (lf 8560262142083443753096) (lf 141303419314385) (lf 918828887084204067)) (node (node (lf 1368227) (lf 1153022668803866632) (lf 1368227) (lf 1368227)) (lf 12618104422856248672278) (lf 16980549869) (lf 95668115193886)) (node (node (lf 3154436111) (lf 972878684514353172) (lf 3154436111) (lf 3154436111)) (lf 17248821471) (lf 3227943) (lf 112163071557696))) (node (node (node (lf 1006706695) (lf 9298077834343338311710) (lf 1006706695) (lf 1006706695)) (node (lf 4362592311) (lf 1098997069488488516) (lf 4362592311) (lf 4362592311)) (lf 132507057873101) (lf 12885450816)) (node (node (lf 98966516703364) (lf 9298077853035035983936) (lf 98966516703364) (lf 98966516703364)) (lf 130305886822541) (lf 16980549875) (lf 1144013269854871604)) (node (node (lf 8486285992611741450374) (lf 9003056017858387312648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 104576584825608356753915930) (lf 17249067201) (lf 109962437656616)) (node (node (lf 7583834153) (lf 8707908119275567382548) (lf 7583834153) (lf 7583834153)) (lf 1990887) (lf 3522881) (lf 138552156323916))) (node (node (node (lf 92368171745412) (lf 7527091331768779194412) (lf 92368171745412) (lf 92368171745412)) (node (lf 614467) (lf 1062977069904658536) (lf 614467) (lf 614467)) (lf 9298240007367613317292) (lf 756694358065217564)) (node (node (lf 963870386419851398) (lf 140747421474836) (lf 963870386419851398) (lf 963870386419851398)) (lf 1712209) (lf 17114783927) (lf 1144026466477916236)) (node (node (lf 7046766629) (lf 972867688861040652) (lf 7046766629) (lf 7046766629)) (lf 8389369933) (lf 3449251) (lf 138550008840236)) (node (node (lf 65424633258007) (lf 1153035863883120662) (lf 65424633258007) (lf 65424633258007)) (lf 15638241445) (lf 3539291) (lf 139654889193596))) (node (node (node (lf 112711552966797) (lf 9371810776238875213870) (lf 112711552966797) (lf 112711552966797)) (lf 1761415) (lf 17114718383) (lf 819741998096760862)) (node (node (lf 10551960982613777399822) (lf 6125057697579801018376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 5839167571) (lf 17248886969) (lf 92369446043676)) (node (node (lf 828755251310133384) (lf 7674521155976508391444) (lf 828755251310133384) (lf 828755251310133384)) (lf 1843423) (lf 3391773) (lf 12080283700)) (node (node (lf 35737953558581) (lf 8781587017975575740452) (lf 35737953558581) (lf 35737953558581)) (lf 1958119) (lf 3228021) (lf 918820091528314908))))) (node (node (node (node (node (lf 1138821) (lf 1080949679992766492) (lf 1138821) (lf 1138821)) (node (lf 35737953542185) (lf 140751985213476) (lf 35737953542185) (lf 35737953542185)) (lf 1908841) (lf 3187075)) (node (node (lf 1171471) (lf 9372080992216517935150) (lf 1171471) (lf 1171471)) (lf 57729259970569) (lf 7584211053) (lf 1080953531370700830)) (node (node (lf 15101075615) (lf 1153011673687425032) (lf 15101075615) (lf 15101075615)) (lf 64327135043605) (lf 1153056760913395896) (lf 105563585773596)) (node (node (lf 1417261) (lf 7674584206371291693076) (lf 1417261) (lf 1417261)) (lf 14967038111) (lf 3408159) (lf 139650057355316))) (node (node (node (lf 4630814725) (lf 7896026205547059920926) (lf 4630814725) (lf 4630814725)) (node (lf 11585104751532353863706) (lf 1153029269094957112) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 15906726091) (lf 10940039198)) (node (node (lf 1220629) (lf 9371810780636921724982) (lf 1220629) (lf 1220629)) (lf 1663115) (lf 1153054011731804368) (lf 1135002771931029550)) (node (node (lf 95119098552453) (lf 8781532959386884407304) (lf 95119098552453) (lf 95119098552453)) (lf 14564384919) (lf 115457101795695841518534718) (lf 112160789856286)) (node (node (lf 15973343398) (lf 8560172037099036901396) (lf 15973343398) (lf 15973343398)) (lf 15101272273) (lf 3244337) (lf 138551351017536))) (node (node (node (lf 10134560903) (lf 7527046293573482151976) (lf 10134560903) (lf 10134560903)) (node (lf 4228309023) (lf 1062968273274765392) (lf 4228309023) (lf 4228309023)) (lf 132507057823917) (lf 1335380)) (node (node (lf 47832447049751) (lf 9372081002112122585152) (lf 47832447049751) (lf 47832447049751)) (lf 8707854109071898083468) (lf 2023543) (lf 1135007169977540662)) (node (node (lf 31338833174565) (lf 6124985642184786214924) (lf 31338833174565) (lf 31338833174565)) (lf 1827019) (lf 17249050849) (lf 138549740404776)) (node (node (lf 64325255864341) (lf 7674674279463350894614) (lf 64325255864341) (lf 64325255864341)) (lf 1876069) (lf 3391829) (lf 16912449620))) (node (node (node (lf 1006739467) (lf 8855355984270085161004) (lf 1006739467) (lf 1006739467)) (node (lf 125907840344261) (lf 8781713156148537688168) (lf 125907840344261) (lf 125907840344261)) (lf 16175194347) (lf 819740898585133084)) (node (node (lf 153935386165268) (lf 7231763262812585050120) (lf 153935386165268) (lf 153935386165268)) (lf 14027432137) (lf 16577896665) (lf 1008923970718318659)) (node (node (lf 7046897705) (lf 8707800028486463782924) (lf 7046897705) (lf 7046897705)) (lf 15101304989) (lf 3211529) (lf 109962840309806)) (node (node (lf 93696104730989123407757334) (lf 6789149506826970382372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443547813) (lf 3514795) (lf 7527046286976412385308)))) (node (node (node (node (lf 1204359) (lf 6715389548831227346974) (lf 1204359) (lf 1204359)) (node (lf 106115288719541) (lf 8560118003799113007142) (lf 106115288719541) (lf 106115288719541)) (lf 15638257833) (lf 3416479)) (node (node (lf 10671480971) (lf 864790090139303988) (lf 10671480971) (lf 10671480971)) (lf 15638012101) (lf 7584194665) (lf 810740302842593320)) (node (node (lf 15033958558) (lf 972868788104249352) (lf 15033958558) (lf 15033958558)) (lf 12544308434414017740820) (lf 1024123) (lf 117658213859356)) (node (node (lf 7315234853) (lf 6789149498030877360148) (lf 7315234853) (lf 7315234853)) (lf 1843297) (lf 3178789) (lf 12214501430))) (node (node (node (lf 13221568645) (lf 900806792530427934) (lf 13221568645) (lf 13221568645)) (node (lf 2072769) (lf 140751985377336) (lf 2072769) (lf 2072769)) (lf 68727060930637) (lf 11543273516)) (node (node (lf 46732801187861) (lf 9298077847537477845046) (lf 46732801187861) (lf 46732801187861)) (lf 44535388872717) (lf 16443662547) (lf 918833285130780707)) (node (node (lf 8412526037914533249156) (lf 8560226073697495678984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9076798002144061571222) (lf 140204243271902) (lf 138549069316126)) (node (node (lf 4362461229) (lf 972891878654083092) (lf 4362461229) (lf 4362461229)) (lf 876647) (lf 3506487) (lf 123158724870216))) (node (node (node (lf 1171591) (lf 9297969753449839362088) (lf 1171591) (lf 1171591)) (node (lf 8523341855) (lf 140751985573968) (lf 8523341855) (lf 8523341855)) (lf 139104127590605) (lf 15033172035)) (node (node (lf 100615985488007) (lf 9298122895628379537484) (lf 100615985488007) (lf 100615985488007)) (lf 1712271) (lf 69826975031351) (lf 963875884313002048)) (node (node (lf 2751782921) (lf 972858892767887372) (lf 2751782921) (lf 2751782921)) (lf 6510321749) (lf 17248821441) (lf 100067101294636)) (node (node (lf 16443154597) (lf 8560172038198548529174) (lf 16443154597) (lf 16443154597)) (lf 7315693605) (lf 3408215) (lf 138552827412566))) (node (node (node (lf 42333143932939) (lf 9298122878036193493036) (lf 42333143932939) (lf 42333143932939)) (lf 1026932878649892996) (lf 17114734831) (lf 963856087936163868)) (node (node (lf 1286173) (lf 972858892499451912) (lf 1286173) (lf 1286173)) (lf 16174948553) (lf 16577798329) (lf 1135030259721961539)) (node (node (lf 128104447402149) (lf 7231790287708884205582) (lf 128104447402149) (lf 128104447402149)) (lf 6510338135) (lf 3244303) (lf 131953073193006)) (node (node (lf 135801968320663) (lf 1153012775078117412) (lf 135801968320663) (lf 135801968320663)) (lf 7047274535) (lf 3342691) (lf 7527082315773431414812)))) (node (node (node (node (lf 1335443) (lf 9297933719155262193694) (lf 1335443) (lf 1335443)) (node (lf 12416639145) (lf 1153035864956862502) (lf 12416639145) (lf 12416639145)) (lf 16175145161) (lf 3359103)) (node (node (lf 11745222791) (lf 7896125296833490157620) (lf 11745222791) (lf 11745222791)) (lf 14564270217) (lf 141303419363565) (lf 810742501865848876)) (node (node (lf 352291) (lf 7674674271766769500168) (lf 352291) (lf 352291)) (lf 1540282755446358038) (lf 1711436586065690716) (lf 139648446742556)) (node (node (lf 130303739076749) (lf 9002758786880050085908) (lf 130303739076749) (lf 130303739076749)) (lf 193520556818512) (lf 3309861) (lf 138550679928886))) (node (node (node (lf 13221666949) (lf 918821191039942686) (lf 13221666949) (lf 13221666949)) (node (lf 1417373) (lf 1153035866970128452) (lf 1417373) (lf 1417373)) (lf 110016824881924623630630988) (lf 12080144436)) (node (node (lf 85771907383428) (lf 918839882737614912) (lf 85771907383428) (lf 85771907383428)) (lf 130305886871749) (lf 68727329415253) (lf 1135006073083625524)) (node (node (lf 88859811084653856798556166) (lf 1062968268442927112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 778333) (lf 141304359002305) (lf 98967321215016)) (node (node (lf 7583834159) (lf 1044953870738718740) (lf 7583834159) (lf 7583834159)) (lf 1990885) (lf 3408193) (lf 13690896460))) (node (node (node (lf 1122313) (lf 7527082324569524437036) (lf 1122313) (lf 1122313)) (node (lf 2105537) (lf 8781713142954398154832) (lf 2105537) (lf 2105537)) (lf 8855504637150434525356) (lf 16912449603)) (node (node (lf 963857191810515078) (lf 882780298318929928) (lf 963857191810515078) (lf 963857191810515078)) (lf 1826959) (lf 16577880247) (lf 1135012667535679552)) (node (node (lf 57727112241161) (lf 7674521151578461880332) (lf 57727112241161) (lf 57727112241161)) (lf 6241820749) (lf 3227907) (lf 11543412780)) (node (node (lf 31339772698647) (lf 972891878788300822) (lf 31339772698647) (lf 31339772698647)) (lf 15906709733) (lf 3359067) (lf 139653010145376))) (node (node (node (lf 112711552835723) (lf 9297978763947629002798) (lf 112711552835723) (lf 112711552835723)) (lf 1892553) (lf 16040943791) (lf 774708756708950046)) (node (node (lf 10537312397) (lf 7674521149379438624776) (lf 10537312397) (lf 10537312397)) (lf 132506252353741) (lf 16443580633) (lf 1144046255204073539)) (node (node (lf 101716168319113) (lf 1153012773601722382) (lf 101716168319113) (lf 101716168319113)) (lf 6376054815) (lf 3408153) (lf 105565196386356)) (node (node (lf 1107986675685179542) (lf 7674728330355460833316) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1908967) (lf 3195245) (lf 864776895999770652)))) (node (node (node (node (lf 2483101701) (lf 7527082316872943042590) (lf 2483101701) (lf 2483101701)) (node (lf 864792845495992488) (lf 1153052357631524902) (lf 864792845495992488) (lf 864792845495992488)) (lf 8855486620552901755048) (lf 3506559)) (node (node (lf 10134659219) (lf 7379562420672666271798) (lf 10134659219) (lf 10134659219)) (lf 1679563) (lf 9445818464107210014928) (lf 94568939421740)) (node (node (lf 88255274378863047984037892) (lf 7674728314962298044424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14564384979) (lf 1153060609204256988) (lf 98966650126366)) (node (node (lf 7449468967) (lf 8560117993903508357140) (lf 7449468967) (lf 7449468967)) (lf 123709890961617) (lf 3260711) (lf 12885590080))) (node (node (node (lf 1543626759) (lf 1080950779504394270) (lf 1543626759) (lf 1543626759)) (node (lf 4362592303) (lf 140751985475652) (lf 4362592303) (lf 4362592303)) (lf 132507057873069) (lf 13422362691)) (node (node (lf 1237015) (lf 9371864829330008408128) (lf 1237015) (lf 1237015)) (lf 8707854109071898132676) (lf 16443662517) (lf 864791194952532022)) (node (node (lf 8486322021408760414342) (lf 1153049057083326472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1827037) (lf 141304358904033) (lf 112161460944936)) (node (node (lf 1369155862459154472) (lf 9076897043945958047764) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 1892515) (lf 3547567) (lf 139651667968076))) (node (node (node (lf 109960357789828) (lf 7527136367765052981292) (lf 109960357789828) (lf 109960357789828)) (node (lf 680003) (lf 1099005866923688040) (lf 680003) (lf 680003)) (lf 1957999) (lf 774708756574732316)) (node (node (lf 1543675913) (lf 118760409694235) (lf 1543675913) (lf 1543675913)) (lf 53331750395977) (lf 16577781943) (lf 117653516222531)) (node (node (lf 31338833158153) (lf 1153011673955860492) (lf 31338833158153) (lf 31338833158153)) (lf 6241755165) (lf 3514795) (lf 139649520484396)) (node (node (lf 65424633159703) (lf 1044953870872936470) (lf 65424633159703) (lf 65424633159703)) (lf 16443613413) (lf 3318163) (lf 7526983236581629083676))) (node (node (node (lf 774704907278172292) (lf 9298077843139431333934) (lf 774704907278172292) (lf 774704907278172292)) (lf 126458200129670) (lf 9372026984762366017710) (lf 86867056287774)) (node (node (lf 10671546511) (lf 6789140484234552836104) (lf 10671546511) (lf 10671546511)) (lf 16309215443) (lf 17248755897) (lf 94568469331996)) (node (node (lf 1044936279962468516) (lf 972859992816402452) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 17114603743) (lf 3440925) (lf 117659824472116)) (node (node (lf 3825655861) (lf 9076734923155465437220) (lf 3825655861) (lf 3825655861)) (lf 16040911015) (lf 3277173) (lf 7896125283639350624284))))) (node (node (node (node (node (lf 1204357) (lf 1134992876326518812) (lf 1204357) (lf 1204357)) (node (lf 4362543157) (lf 8781695104366632828964) (lf 4362543157) (lf 4362543157)) (lf 13282160193960349040680) (lf 3219847)) (node (node (lf 1215988393071165446) (lf 7527091336166825705524) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 57729796874249) (lf 62129856913489) (lf 1144003926154002462)) (node (node (lf 15101075613) (lf 6789149491433807593480) (lf 15101075613) (lf 15101075613)) (lf 12544308438262509879364) (lf 1108019664322756792) (lf 109961632350236)) (node (node (lf 3020251173) (lf 972867689397911572) (lf 3020251173) (lf 3020251173)) (lf 2089183) (lf 3440927) (lf 105565330604086))) (node (node (node (lf 9463472261) (lf 9297978755151535980574) (lf 9463472261) (lf 9463472261)) (node (lf 1581237) (lf 972891881070002232) (lf 1581237) (lf 1581237)) (lf 16040943819) (lf 10603749406)) (node (node (lf 3557007381) (lf 8265042165009354391606) (lf 3557007381) (lf 3557007381)) (lf 1679437) (lf 1153054011597586640) (lf 819754099167117364)) (node (node (lf 6641602578041397330052) (lf 9002893888271801679880) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16577650899) (lf 1153061708850118878) (lf 10603888670)) (node (node (lf 15973343374) (lf 8707745989688981749780) (lf 15973343374) (lf 15973343374)) (lf 17248821465) (lf 3424565) (lf 139650862661696))) (node (node (node (lf 11208302727) (lf 9297933724652820332584) (lf 11208302727) (lf 11208302727)) (node (lf 8523341879) (lf 1071975472529522768) (lf 8523341879) (lf 8523341879)) (lf 139104396091597) (lf 688195)) (node (node (lf 84023517546408279781031942) (lf 9371954905720602493000) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1712331) (lf 69826975260759) (lf 1144014369366499382)) (node (node (lf 22542605918217) (lf 6789068428839538032652) (lf 22542605918217) (lf 22542605918217)) (lf 1728715) (lf 17249050817) (lf 139649252048936)) (node (node (lf 64324987297813) (lf 972878684648570902) (lf 64324987297813) (lf 64324987297813)) (lf 7047258181) (lf 3424597) (lf 17046683732))) (node (node (node (lf 9597722763) (lf 9298077842039919706156) (lf 9597722763) (lf 9597722763)) (node (lf 112713432342661) (lf 1153051262549065832) (lf 112713432342661) (lf 112713432342661)) (lf 132507192090799) (lf 864780749122306076)) (node (node (lf 153935386148872) (lf 6789068426640514777096) (lf 153935386148872) (lf 153935386148872)) (lf 15101206733) (lf 17249001705) (lf 1080981569252753494)) (node (node (lf 7046766601) (lf 1153035863212032012) (lf 7046766601) (lf 7046766601)) (lf 16980353229) (lf 3244301) (lf 112161863598126)) (node (node (lf 101717107859607) (lf 7674593222366639472676) (lf 101717107859607) (lf 101717107859607)) (lf 15369543845) (lf 3539297) (lf 9371720694350722990108)))) (node (node (node (node (lf 1335431) (lf 7527046288075924013086) (lf 1335431) (lf 1335431)) (node (lf 101717107974313) (lf 1153022670817132582) (lf 101717107974313) (lf 101717107974313)) (lf 16175145189) (lf 3441021)) (node (node (lf 11745222795) (lf 8265042163909842763828) (lf 11745222795) (lf 11745222795)) (lf 13490495625) (lf 7584194641) (lf 918826693899681832)) (node (node (lf 15033958556) (lf 8560036922513145774088) (lf 15033958556) (lf 15033958556)) (lf 12544308438262509764628) (lf 1040507) (lf 123155772080156)) (node (node (lf 7315234829) (lf 7231871355800711905300) (lf 7315234829) (lf 7315234829)) (lf 1585320401457348688) (lf 3195173) (lf 117659958689846))) (node (node (node (lf 10000375941) (lf 7896107270340352737310) (lf 10000375941) (lf 10000375941)) (node (lf 1482925) (lf 1153049060304551992) (lf 1482925) (lf 1482925)) (lf 68727060930605) (lf 11677491246)) (node (node (lf 83418980840616371454885892) (lf 9371864823832450269238) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 59928820162573) (lf 16577880275) (lf 963869287243235380)) (node (node (lf 8412526040113556504708) (lf 9002947931467330224136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15101272279) (lf 17249067261) (lf 139648580960286)) (node (node (lf 7583686701) (lf 8560226080294565445652) (lf 7583686701) (lf 7583686701)) (lf 106994141370981130044981282) (lf 3359035) (lf 131954818023496))) (node (node (node (lf 11208417415) (lf 9371756729744811786280) (lf 11208417415) (lf 11208417415)) (node (lf 1581121) (lf 8707908152260916215888) (lf 1581121) (lf 1581121)) (lf 130307497500845) (lf 16107462768)) (node (node (lf 118208171532423) (lf 9371909871923351961676) (lf 118208171532423) (lf 118208171532423)) (lf 16040730767) (lf 13798700558169410289718) (lf 963875879145463872)) (node (node (lf 7046766631) (lf 8559955859918876213260) (lf 7046766631) (lf 7046766631)) (lf 6510321741) (lf 141303419248833) (lf 105564659515436)) (node (node (lf 134702322458773) (lf 8781532967083465801750) (lf 134702322458773) (lf 134702322458773)) (lf 7852564549) (lf 3424599) (lf 139652339056726))) (node (node (node (lf 42334217805837) (lf 810743596075876398) (lf 42334217805837) (lf 42334217805837)) (lf 125357748953220) (lf 140203907735727) (lf 1008892084880957468)) (node (node (lf 10478164980977407000588) (lf 8559955857719852957704) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16175079633) (lf 16577667257) (lf 1144037459110920259)) (node (node (lf 101716168335497) (lf 7674512145478718750734) (lf 101716168335497) (lf 101716168335497)) (lf 8523620447) (lf 3277077) (lf 138550143057966)) (node (node (lf 101167352037526) (lf 7674674287159932289060) (lf 101167352037526) (lf 101167352037526)) (lf 7449927719) (lf 3178857) (lf 7084369465202851627036)))) (node (node (node (node (lf 729663413244969092) (lf 9371720695450234617886) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12953526453) (lf 1044953871946678310) (lf 12953526453) (lf 12953526453)) (lf 16175145129) (lf 3383707)) (node (node (lf 11745353871) (lf 8855355988668131672116) (lf 11745353871) (lf 11745353871)) (lf 15638012041) (lf 141303419347177) (lf 819749701120606252)) (node (node (lf 417827) (lf 972878683709046792) (lf 417827) (lf 417827)) (lf 12618104422856248672278) (lf 14020088513050675347548) (lf 92369580261406)) (node (node (lf 129753983254668) (lf 7231952420594004721684) (lf 129753983254668) (lf 129753983254668)) (lf 193520556802128) (lf 3326245) (lf 139650191573046))) (node (node (node (lf 13221798021) (lf 7896125284738862252062) (lf 13221798021) (lf 13221798021)) (node (lf 2072749) (lf 1044953873959944260) (lf 2072749) (lf 2072749)) (lf 110016382146554406048989228) (lf 12215148598)) (node (node (lf 98966516703378) (lf 7896125303430559924288) (lf 98966516703378) (lf 98966516703378)) (lf 130306155323589) (lf 68727329169461) (lf 1135006070465912884)) (node (node (lf 88859811120682653817520134) (lf 140751984984072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 761939) (lf 17249067249) (lf 100066832859176)) (node (node (lf 4362444841) (lf 1062968269248233492) (lf 4362444841) (lf 4362444841)) (lf 1876131) (lf 3440961) (lf 117661435084876))) (node (node (node (lf 4899282953) (lf 810742496564248620) (lf 4899282953) (lf 4899282953)) (node (lf 17248559289) (lf 1153051260938453072) (lf 17248559289) (lf 17248559289)) (lf 9298240007368015970476) (lf 17046683715)) (node (node (lf 963870386419851410) (lf 118756382826504) (lf 963870386419851410) (lf 963870386419851410)) (lf 1958031) (lf 17114783975) (lf 1144019866924638272)) (node (node (lf 3825541157) (lf 972859992279531532) (lf 3825541157) (lf 3825541157)) (lf 8389369941) (lf 3350935) (lf 117659287601196)) (node (node (lf 65424767508519) (lf 8560226081394077073430) (lf 65424767508519) (lf 65424767508519)) (lf 16443580645) (lf 3391835) (lf 138554572243056))) (node (node (node (lf 112710479093893) (lf 9371765740242601426990) (lf 112710479093893) (lf 112710479093893)) (lf 1646727) (lf 17114718439) (lf 810734798842003486)) (node (node (lf 1302559) (lf 972859992011096072) (lf 1302559) (lf 1302559)) (lf 132506252353737) (lf 16443449529) (lf 1144052852273938499)) (node (node (lf 128104447385737) (lf 972891878251429902) (lf 128104447385737) (lf 128104447385737)) (lf 8523603999) (lf 3424537) (lf 109963242962996)) (node (node (lf 135252212498582) (lf 972891879727824932) (lf 135252212498582) (lf 135252212498582)) (lf 15638257831) (lf 3244397) (lf 9298023790048298139676)))) (node (node (node (node (lf 1409392645) (lf 7084369466302363254814) (lf 1409392645) (lf 1409392645)) (node (lf 516147) (lf 7674728341350577111096) (lf 516147) (lf 516147)) (lf 1925227) (lf 3539327)) (node (node (lf 14161191059) (lf 7527136373262611120182) (lf 14161191059) (lf 14161191059)) (lf 15772262603) (lf 1153054011731837160) (lf 1135001675037114412)) (node (node (lf 88255274414891845003001860) (lf 972885280778911752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 119311441748119) (lf 2089087) (lf 100066161770526)) (node (node (lf 7449468943) (lf 9002839851673342902292) (lf 7449468943) (lf 7449468943)) (lf 15101305049) (lf 3326247) (lf 117660629778496))) (node (node (node (lf 2617368583) (lf 1134993975838146590) (lf 2617368583) (lf 2617368583)) (node (lf 4362592287) (lf 1153049061109858372) (lf 4362592287) (lf 4362592287)) (lf 130307900154029) (lf 13690830883)) (node (node (lf 3691241495) (lf 1135012667535818816) (lf 3691241495) (lf 3691241495)) (lf 8117504253868195217548) (lf 16980549861) (lf 864791188510081078)) (node (node (lf 8486322024707295297670) (lf 1153051256106614792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1810643) (lf 141304358904001) (lf 11274977320)) (node (node (lf 3691421747) (lf 7674584207470803320854) (lf 3691421747) (lf 3691421747)) (lf 1990891) (lf 3293509) (lf 14362001492))) (node (node (node (lf 900812293645844612) (lf 864785692092792876) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1613893) (lf 140753059381352) (lf 1613893) (lf 1613893)) (lf 69826572574767) (lf 810737553593761820)) (node (node (lf 3825393685) (lf 5460866824533992112136) (lf 3825393685) (lf 3825393685)) (lf 62127843418185) (lf 16577650871) (lf 131952334995540)) (node (node (lf 57728185999397) (lf 1153022669072302092) (lf 57728185999397) (lf 57728185999397)) (lf 8389369885) (lf 3547567) (lf 98967723868206)) (node (node (lf 93694038668630720082395158) (lf 140751985098774) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15906676933) (lf 3375457) (lf 6641584557038233780252))) (node (node (node (lf 918820095354028164) (lf 1135002771931168814) (lf 918820095354028164) (lf 918820095354028164)) (lf 1646665) (lf 1974385) (lf 963859941058854942)) (node (node (lf 122056462221454) (lf 7674584199774221926408) (lf 122056462221454) (lf 122056462221454)) (lf 14430134419) (lf 15638143161) (lf 95667980976156)) (node (node (lf 1044928033423917192) (lf 9002686729286012026900) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15101321375) (lf 3490077) (lf 123157382692916)) (node (node (lf 35737953558569) (lf 1153035864822644772) (lf 35737953558569) (lf 35737953558569)) (lf 2023655) (lf 3211639) (lf 8855355975473992138780))))))
set_option maxRecDepth 524288 in
private def p18294 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166e0cd859a8adb00b4024805c800315b400045eb853a0afa2f2c3df0801178e0248ab08bb70e2c07f42a1854201a22ecc3fb04f9175e248848b140d175628584ab0a11166e044859b02251716201827c8b830d4c1c845bd806e2b5a2d8c50d158503c607480f081f703ac07d45178a1a145a08fc111023d03ce07480f281df03a4077426384b2098a09ac1fb14ed03e607580f88227044c09a45258a1e1492290c50f0a4116be2868a7e8a27143428945158a1a1452291c50f0a45162e2de858a8b0316f42c045a98bca178a2d3c5e50b81167e30185a68aab18342aa45638c2e158a2cec6170b51154e3028552875f17b41d745718bd60eba19dc5db067515a62ec833a8ac7175419d45558bae0cea000c5550001154e2a9800088b7014457243f782322b7a09dc11b027504be08c812e825b04640964129823204a2095c1190255049e08c812685330e1c58a41d387fe2c4a099c04f07ed011e0298a988037006c09981d30036011c201804508b609f2099c01b0266074e14a89f68267279c00d8b0f13f20fb4089801b008e01144fb8299064a09f430083fb03a604cc4fd445b864a27da099c19d0912007409941ed82de021a063c4ab09c5011e00d89bf018e011c0f689ef01be261458589f7052a006a1f5c34105b109fe23884a083db006c4fb80c702de0a5403040c7937e279c0f689f70036010402489f9052a115c4fe81dd029e116c2cf859d0b6217e42f9857104fe27fc2d7809b018e03dc12b8aac84ff27e40a7801b052a0a6402483ed062209f41fd89fb0912101a0f6c9bf03da09fc4f78563003507b60f689f680bf00b4147805e83db26fc2b4801b08ae27f414a829913f2171458783eb03da2baa2e2c01b052a279c0b780608ad326fc4f7801b052a158e0248b0888af0a541918ae88813108c228413782a604da1e3c2a105850a6600d89f9078a0f1c14c4401853a0b0a021c04300b907b62f7840883d3046c0f4413f8c1a171209bc11307da04da04ec04f023607b409f40878236100202cc08f002d006e4fb8af3003500ee0898aec803727dc47f89ef156e27bc47f89f902ce038407189bf130a014404e8add01b203dc07e89730076115c13e827f15f6256400d806500b2158c043445787fe100c0f8440183ce115a0f4c40103d1158e2b18568962b11ec296429380a20a4a16ac2d506912c4e028832b04f927d607b80ed0c0f093c08445f58c0e17d22ccc599037916be5858984844b185c2d7822485330a644fa4b1186f60eaa587c14100c12c26584805c961b046c22b4b0b80520172584c02901be2612583c17900c12b4e013805a8b332b4c2cc41d5804e017209bc1d5026d2c1614e82d895c7108421b429387ea0a4c5714b0387020d2257fc4d1078527e657f89f896030a3420e45e98c0e17a41d7413d823604f257fc9f709f227fa0f4c1e902792bf61ec826e95eb15ec2c24ab7864a2bd21fbc3f7156d2bee07a802f0105007600e859e95f3000c5394af78006003405a4af581c226fa577c003001a2bba579c4fd13fd2bc61df847c95df03d405a4aed833a04d2305c28f0c152bae0ee845a803b16c42f984068037007400d895895d30ffc573c04904f9116e089845a8c030364003805c8b37166c2b6c6010ad92b961dd8ae3864a09f2570c0070006034a54ac00301a9116e1f68041026d115e0298a9481b70e1c236852681af036c00680d68767116c1d9845695bf0f9c0974add813a035256dc3b1076611f2523ca4714861204522413f880204fa56cc36104e116ae30185aa95af0f9c1384ad58b2617f62fc85fc8b1f00d405a431f81420c7c181456580b2163c30385648b4b18042d245ef8b7617ba569c6050b41158e302856295a30c1c30785c78c06171a14cc2990c1700b41374595878612bc1a441218222165409045598c161564567c5e107210476088811c959b011402e45678ace1642565c4ad0691020e04e80b481030e2c2954005810200140414ac981d6091405f80f8958f105417984a6958b14ec2944ac388661452560c5e30bca16e205dc3170ab6161a05bc38708e614aa031c0b7000e02ea030c0630006018255fc04500c12af601a826a957715fc2ef45778c0615da55cc3d904d12ade08d81e702e204f255ac22b02152ace086836502112ac61fa827c955f00d405c4aad874e0432164c2c705922aae194834895530f9c01b826c8b2f181c2c745578aae165a550c361053a0b9c15f45839542160a553c45d034d2a9608d813e954702740694aa18c2e177a54fc097034d2a762e7839295370e1c23d852a9533046c201813e8acf18042b3456f8bf215ba2fbc6010bed2a5e1b082be952b100c09e45dd8bbe172e30b85ca8ba315ec2f045cf94de17822dfc5e50ba1156e2ad85ce8b2b16fc2ee85949527169c301857c952306d43b24a8f8846114a546c5a70c06183a545c55d0c212a261268820950f15fc3044a7b94f61eba53ac50d14e929de11d8a76950b29e41284a838b6a15ee306857a95030bec18b4a7f86be10bc28a4a7d81d20d7c0784a7b83721d4253cca6f0b6915862b085cb062d29de0df81e094eb0d7c2894a7387c609ba538c58d0b7718142cc455f8abe16ea537c60d0c1529b62d98a6b8c2e160a30ac61d0b1317942c4457f8c2e18522aec55d0afd0e5e074835301e10e561cb83350729) (ReplayFast.packedGroup 6 0x2dc62bf8bc1048a29ac5a685db810a069a064c0cd0192005a0edc24706ee2dc40ed80f88a5b0e2c296832b0bb52f7e17f834897bb106c02e4bdb8b0e2f662bb80e4862f0dcc2668aeb05f6030c18b4adf86ee0934535857f15bd2f5e02880d8977b0dd45de4bd586b610b428b4bd3813e02d25e8c53b175d2f3e26d81f2979b10542854a7994f229d25e5c417094d14ae2c0852a97930f741eb849c978f14fc5c64bc59506094205dc375017515d62ba80e696db0d645b643fd87fa11f25cbc4c5017a2e5a506c16302ce05345064bc3829624225e0c45d163912f617e84d3097a12c25dfc43d170e0f0a5dec2fb0175185612683770c2a2c725aac35f16a914ae309851688e70e1c23b84730a552eee1ba824d15d6031430a4bb98b3a15e25dbc6110aba2dba0aeca0f122205744f64bb5945a277c07089369767011406c41e38b56078a5d8c59d0ae52ebe26d8b5a975b0dcc5894bab89be03440f94b9f817e07821c0c38109c22e7a5d4c37715912e9e1ad82af0a292e9603d836908012e8e29b8b8c974308ec100825095ab2b5425c4b9f88da14b25cec471153d2e362368b8c822701040894b9b8836142a5cccb790c3d2e5e5b886158c2a03e256fcb7115be03e2598c38908e2025c598446f88de02020ecc24103b12a9e58e8aa716992e5623d8a9e97271174042838116612e4622e84a083b3182430981d916f12e3e26d8b8a971b0e1c295408d8126023204aca6f0a29016604a805897130d7c5c680f0812302445c44b8d951629d209dc04f02750236046801697170e1c2944b898116005a5c3c2a308512e16176846d082a14dc2524b838a6e2d625c0c9ff15912dfe1c5852c96fb136c14c4b7b84762a125bcc55f04a117a6062837501f1072621681c889bb12d42f4446989aa13741e1446588ca11a41e1446b87020b62233c46708d60f0a1f7c03f07dd2c4e1258b128bcb0a742f245ef807e17ba5b8c37716e12bae1238aea96d30dec5b44b6186f62d8223bc38708ed2d5e1b08b568b7f0d5c2df4ad787ea2b5a5b3c38916cd261601b89848b8b014c2e243f7806e0fda5bbc24d14d615fc1bb8b7101f2131405e832c88870d742214b7586ba0944541844296e7067c58e4b71849a14825b7c35716db02a40784b6b827207ba575c37315d52da614e82e705b10bd61b082f5075507661bb8a6b0afe03e40ec852096cf025c07f4b6586de0e422f2c5e5057d2d8e1b685c096c30d8417383aa817702ec07c4b5f85b20d041d54b5d86ea030407c4a89848e2a2255dc391157614825adc38b0a512d66236808089af0d7c079447788ee135c29344a385de128a5abc29d05ce0b0a5aac0f30b02184c28a4b5385de0eaa239c47307852d46174840095ff135c57f4b4f836a1eba0f2c2b505720d220f1c1e5043e078a229c45100f2114a54ec0ab01521c02136c28904d9065654e85148257084406b403180620f840ca812a8acb0f4c012856502392d361bb80fa96970ffc13e4b4986be14524ffca6d04a1166602989fe807706742cc803a968f0aa42b14b4587aa10722d2c6fd014e1d2a2c8c2b70b4a16422cdc7a90e0e01bc3a843ef87de166a2b3c56714e21d3c0d787a294e306b40da87588acf1d243b681b90ec501c62b38070822729c40894a7f835a1d4215bc15b14fd09b61ef82b704d92d0e1b88b32968308fc128444380de03ca21dc43b08860f0a59fc351150a145259ec23b03be094459dc5ab0b6d109e213834896730d4c57640cf8196033c00b4b3786de143c07483530aa92cd622084390785230e1b6836f11850d161a3834506592cce07d85838b060e42598c2e916090c2e17d830a87cb0efc261412f87ca04ba597c4d9070614a2596c53709b2036a595c4d905312ca6026827c8b630d3c54e85b0964f04e40fa4b258a7a2c8e237852a964313140f84b1783a617140f8460f962e183a58ec24d06ee148a152c1bf03bd01a6152806895cb2b9425b85810c262c72578c3bb15e107261ad8514830f061c0e44aa7810a2a9a094c3e102512c7e26d8528963b10cc1ad851696370d6c2d84b19896e2c3a58bc5c7061510f6222843d07852c5612085208b7f12dc28943178b7e0c5a589c45f0a45169e1ef826e8567169c1594b0f951a144a584c5ab0b0d2c062bf8522814b02940e84afb80a22a8a579c61501f52bb605380f0951b2a340e54aeb899a1482572c35500de02b407745bf8b7e18722d3c5a70c2115d62bd857495bf02f426281f295bb04e40d143db87b604a24fec3d313f9178e14b85e295af0f645804ac386fa14a24f3c3e7006e279a55bc04f03ce04f2556c03304d52a661f1827094ff0f244fe45a58b4a06f24f7c16b010d0c861f3803704dd0b56190831d069105b60b689ee85a70b4c16a403b87de00ea0e1c1c307a2047a53bc29f0851281e0198afc93ff100c09d49fd8042062c08e49fb867a0cb24fcc02b00b927de015819693df0f6c4f3c12d045e04aa4dfc1ad0ed526161f3812a92b30a5c03041278056049a162c1e7008e256458642c185820d041624973889612824acc139012e035a47fc3910aaa178230bc343068e0b62306c3b908a118161c6810c857b0a7415e4603871a042a300c3630a390e5e2bd8396826f010409b44af895e0c0a2fcc361057917ce1c480fe8bdf066c0894001800202222f6c3d904d9)) (q (ReplayFast.packedGroup 6 0xd5c17d80ab0c1d243e0ac814302b6243a4f2c9e5029a23f24aec18d12b9053e504814f13d932b664e8b38984f309c58e4cab831e03ca4bec0e312f929b66318a6d168131ee1a88c7498f331ec1708c78995313e42758b5a8aeb2db40548574994f03042c14ca595820942482c24f187916de05589048aef030c64040e781ce15dc2db825097b7318c0608bda9947081c1284a83950603c2650c415094d327e10c812303a132762e883949937092c62f4c9984822aea1c7c0a9071d322e261850a9803089c261456b837e3002044c56b011104860c58968804b00940904bb7976e2d2253ecc8b14f931966328442992f17842bd8b6e992b0d7c1598b48992712cc5c441e1837e0782648c3a71469323e2be85c7061132361208250974f15ec5378ba709ad322e5458b488bdf108c0d3443787620ee422a43ad8bde0eb421b49019266056c4804c89885e2b8e1a88514950b2a145a4448389062b8a26ec3fb078510d62fa84dd086931c61a88c7087df01941f7417582ea01824adc18d12b50e761ce82d4832b0b842168194990f321c3eb84330f71321e218842f0f7532163ac8743036e1e8a641cb6515822c22640c0a917b22db263fc42f032931de2e88b62920b02fc56481fd17b504861e98120882324dc07189b882bb05740a8814512090a7e14f82c284c7104c13184e709d624dc27384eb09da104463b8a2c97332e6458a4c7d83a607be2e281ee86870d0c1d54c7b8f5e0b743dc426388220182090c12104c531e617187a898ef03840e989de908f10c4423438f81de17441c74c75817e09142c14af594fa2bd407c4c7395da2bd45ae4c7186de09041c985df0bc2179c2bf8a6f0abe2c542898251098a12cc0fc850698df0d4c1a6870a816f14bc05b460f8b7e12dc307408f84962aea034c08f00d12e1e23a8b86832b0d440ca4b1780a22c5a439c24710e530e611d8c3898bf0dbc62f839098db0c945094877848208f411d887698d7247c140893298d3076458d4bc3978a03ca505cbc3141605344894bc382c62f0a633c36f06e21cba632ca8b1635318e11f8b5c942f2c6c3a74a1380a209f2005c00b000601f20b0c161028e284a486ca171266053c4864c61876209f262fcb010bbd31761b78b1498b7004c03e4c59850a28c262bc03304dd315649589d501ba26b240ccb1b10313106620871698a71ef416e87b298a30d3c1a687b492cb06340c58964986b30d438c4c4f81c22752626cc3b0f35285e0a68167142d312e1c68231021d31263ae8771035a1e9a623c353069e0d343fd4abb86de2aea506ca0d188e053c0b28906988f2834487814b12313116118838d0a96043a0bdc11902f5310e1a88353069e2002620c719036e1c8239dc73b0f3206c43b2480786a20d4c1a6880682f7046c0bd4a0187be09a22c1c3710b0603e24f4ca0113d205240b0890c93d324040aa89e8940328044998147142d30fe13e83bb06050c9e19382d2987b0e340874c3b8ece06b43a94c3386a20d3c41d4c2b86a2144a421cc2b108530a61a8834f1175210e3b18c291866210a50cc19f0336286261cc201167d30de5378b1a986b2c6c3964c3383561ce2618c351069e0d344654b3386e208fc5994c2f8416080439b4c2b98561d240db8732985b06b43ad431386da0c4a615c1ad03621cc2614c1ab0e9d11366018af50bd102de1c380b7089a14a20c3c0e9015a061c6014c198af629bc26b8b4900d63062543cb13150e0722613ca870a290f961ee83e508a12e7e1228b9e951f0f5454740998022003404c40c5837e09140624c25829224b2292c2470a492ff60df8bfc984703445b34a8d951a145a2cac3ff0b2930861768332983f02ac1854b9f8b0e16ac5cf48b1848a09344584b9f837e07f45cf445987ca11625b5c21516d5072e0fe81ca972f04e4126837716d62e5c0f84c1d9596130a5fecbfd180507860fe81e0983715ec5764c198856065a549ca9315d92fbe0fd8b0887d709345f7433d867a0faa5f3c24117cd0a46148805c982f0c042584b3d837e2cf2063c509018e142a5eecbdd02f52cf60fd8b3c80ff0044003807e954f29ac2bf8aa6961f12dc1ab80ab161d14961b98524982b300c54585be96f3081c5e28aec8c3f186430f81c516f1304e08c811b02f92ff60568bfc824b049403c819695ff111c28e444d95fe0d9c226412f82fa04bc0c1444d889a12fc28e45318a622d62608c52f175d303e09c81f6980f04e460785890c3a301c58e4c0f969a021456e4c0d89b62e2e29d8b8a97b32f642be459f8a6e2eba0c3c5790afa08942cf8186981704e45f4412f805604ba604c53b1535301e22e81a4980b0d7c5764c0386b202b40784c0186be02b458c4bff8af616d4584c23b04a12a9e1268aa68bd309142f44a758af603c20e2c57b14de29f40e28a74818b03141ba81e1161203e25feca9303952fee308855d15d92fe6003800d00b514ae1af852b09ad2fde0ad8159123111be298846e97eb0ddc12680f8969b09345a64bf38b02174a5f8cae100b92fbe1288a6d175124460a989108ad7165c2b542e58716025c5b3829d08f60a6416c82e503a52fb603982a0814b12cc0524be9812e2fa25f5c45d010a06a25f4c47103512f9e5cc852297cb046c0d24be380b2069a579cb1d049a0ddc5794be185d21282292c4cd0a492f0623a84790785) (ReplayFast.packedGroup 6 0x1a42329c45d1601193e2528423094d18062a286008117022c0648b6a8aa7060c015817c807b026c01e8552800300f4032800089ab13540f946499566034a322c3d707aa147231bc00700060362315cc771671188605e861489b7266c06e891688cb152432f44198a92333215fc369057d0f061ac8cbe876f124c54742f5870a335a104c211179d074629c84da833f10fc53b414397ca2f8a08dc465177d046629d8b2e816b32941c840a5833e25e40cd8a1c801318ac11486390c5608dc05280ed049e002408740a5846a1882038cb73169900860108071023900560a1815b1435004e4f2814302b2241a004c015065e194c3108013001208bc0e0801502320744597811b0d420294105800f0169046e3108015002608bc08d81d1849e1524327411b98ca093c1bc81b70c9e003c17a868e8013005431081d10c82004c10c811b0a9200220e8c1f900260844361823b04a20f04310400986be07e41bc83b70012046c17a8271045e07441208a830cfe08241828a3c84131b64632869c83a31b6c63286a08237046c37981bb0d25046e0fc8241191a2f1411785b514de1b7c2d7869c816b1a34117868a802b046c1be8621002614e458f86370c9214a4262801503f208bc32286850372106433a40158c42046c29c837d163e18dc10486490a521314009822f0c8a093c0048015023202d40e884b30d0a06e432e867e8d0b1a143738bbd0dbd192608d8539171918de08d8b83049e004c117864e8413004c117811b04121a7a1e0c5b50af62db437043bd841e23f2104c1b9035a1bc434a86a28237004c08d822f001e082c314411b80260ef41e0811b09c608441178209023218840098653014b09041af80a48237004c117801302361924104824104a216cc2bf8aeb0c6d029633f80a51505082635081b7001e1a4a08dc11b042208240fa469586fa2c92348c54905e918965bd8512843f189410f8b0e8d0f0dc4564467f94f2094233ccb4d17d62c72338c93713be03744dc4669817a0c52322c23f047619e2319c351072110665a085b50af629bc5b6869d047e2dd45b686d909ae1b82007c00f0432004c10a81f90cb618cc31b810f037e08e43298b0f0c8905ee1398302801f05ec609865b0012003c02e84190c9f18e431581b90c9d197634c82010d2d067e0cf819d12e9196e116865b0d3e08ac32e82270d2a305434e465b84aa08ac32d86690232063c4ae46698012316a32dc22b044e1884329863306be2fec5a442098236003c00a81f101b1034e1bd80d2816715ec53784d680fb03b4084405b81ee0422009c6330026041c1298015001202cc007867100b619fc334865b00fa082233fc009001e19c402d80a70c52082608d8119041227940a1898c8ce3046c004800f02322f74609466386be31ca32fc2f71965190629c8b2e8027004c3224575814e324a2b2c4cd03c10c2e1bd8b5281a715245a9401380260edc08d8009002a0f0426180b90aea034c084830b0cc62ebc320865306ae159432f86af0d722db41b98579150615fc0fc8b211629159625b85650c41198e009857501a6042418586630ce212dc32f86a716da26645ff46718026194a331c6630d6a19c44bd86c28cc7198c5c4865e8cc719fc5c486628cff081c333c1bf161d0c2e35486670da61b241ac84b70afa171c18586cd0c821af44cc856a8c83046c06884df03ed034e2ba8009002a02e41db83c10026130c08186330c72194c25b864101a61a1c0eec2410c49034e08d8995001e005429c84db01a619e44bf80c303ba19fc26c89bc8c8308fc312c9c50b7d15d605586328acb046c4ca81191316081c4cf821502861a44668869280fb02a4055865e8027004c198800f077a0cbc13e40138472004c07b8041845a0422009c015001202cc3198545002619a405589b88027005400480b30c6615141db807d0026029c3228b610c8209c408d8119130e264c6408575129a268c020814700de09842b2407d8c4a0414103863880270024009823700f927c605e8bf48d93199c60186c8938b184c2af8ca2933307f410086a889c3138414c497b83f62ff247ec13903e1059e64387530eb210b43ad40e382ce23d44e280e312f5059e0b388eb01c226620b3c0df01ba24520b2cbf702ce05940b1890282cf2fdc4f8816711f92fde0ab8bf6834f069c5f2809093ff27fc07c4cdd8a1a0d5c2aa4cdb8b66328a66cc36d1995335e17f80cb065915661b7834d0ab216fa66ac2411945334e1be85410a512a0e5418c8c99a30904667c35f16f12c461758b10978b2f145b64bbd81822ef25d7c539175d136e26d8ac289bb108c26e4ccd866210542804ccb869a0e42664c549082e1292662c3771989331e2bc860909ad2f0e1af8bc3198e2a1215fc26700ee0afa26bc4d71692331e035842b16ad33161268a6b0afe2d34291808508ba2da2661c2fb06da0c52658c35106de32c2307c3570c1d00b6016826a87d708041f54c37986e16d2660c35f178529b61038a6c997f02a4077459182b6062c2c84a95800e2a524b0ccbf1982258c155896099830abc1588a30997f29144b482ad14710bce179833295830d4c5b28ac119190e5e1cb85e0997b137c6074b339666067c62f452786fa149a65dc36f1625083610681f2997309345ae4cb78a9610542844cb58a961292659c415094932c62ac8514995f))) (q (q (ReplayFast.packedGroup 6 0x824337834d19b2178409f830901561984110c227021d082611c828d041202ec377836d06ae0974183830f19b21aec26285df0b960c5405e80c30d8e08440f9420986ae02ec12e82210d060db41838cd90cee177c2e58315017a030c104867a861f097418985dd19b10886080835704b209741108309027e178466c822284430d5c183850d0176097412d830f0d561acc1b68ccb11fe177c2f382210b96157c324430f84460db4665825d04b6177c2f385cb0ac6157c18a8221017a030c06f825104121afa146c0bb04b2097437686f706da0d3466585df0bc2172c09f8315061202f406180ab0d8a082435b422381761932066c0bb04ba096c075837501820c3c2e9855b0b1603e41118569069a193205dc28d0a9e041c05d80cd0d3e19b43458672819b02ec2a78105019a0c6c34440cd819a0d64074854104b2097412d850f0ac6170c346431b8a8202ec14686eb01820c6a2a0c0bb051a15041bb83750dd5150605d854f020a0a3434083730d1102ee2a7810701750c6e066835901d2153c307850d045a1bda066c0cd0d9618f40838657017704143138cd3098a1504116828d04ba0c6c37480c10176092454d86a486370a343258cd3098a0dd428680eb04ba096c060831b0b9a15541af86228c870404340463d8c7a0a3436e868b020a19f231ec0cd0d950a36197828c8a9f033431d428d819a18ec083828d0a9e153432882ef1499153e32182a70cb10a36311864306ba0a3431e82db06f2096412e86510a9e0eac5e3833f020a191c32b862701522ddc2e183088c8715345b086428cb3033414686430c461a6431e86930ca9183e12e860e8c53331466340cd8c520332324c31501be0942159c36301a50336066864906fe1a4415986428c93033412786488c5f0a741b0837b16ce025c5b484791556284a066c37b0ca20acc146864306c20a7432c86570cca189c1a481b50c5e2d9c06680a106522f5a066cb67012e308c06685d916d1199612082b30c8633142d981b9194618b411786348cb30acc32182e706c21a3c314c32f0c961ad434e81030c4d0ace36682b30a7a1aa41be82ef07560d945ac860686d714f41be846d01b60bbc5af83ff16510cee1ae8b7885671abc159430784b209742df84b715a10ace15986510c8e1ac4314835504ba0964287825b0cb203ac1bb85630b860c1c25983090aaa16142bc854904821aa419d86bd017e0dac05586650cc2137c10885048c531aa431446b18dc61ac435e86728d630d9415986f501a61aa635886570d920cbc35486dd0d7a19b2354c3a70d9a1b2434e8b590cb31aa432c46cd85661942364c32f0206189c34e864a8d7309ac134800318c114761348a0107c6147235ac6b90c451ac635886270d5f1ae435746b1865e1a741bb80eb0482143c12e825b0dba0d5435e85630cda16cc65182310d610ace36482b30caa08e435a46c38606003413e42b384b2096c159469d86ea1a7235ac6b501ee181a35ac6b50d861b26146863d85be18f2361c6930d861952349c25904b61a4a361c237037218b2354c6bd0cf90ace1ad82b2851b0bac146862706621aa41bf86550d830d8c2a283aa8d7b096412e86a68d73096412e86470d4f0d6435346b58d5e189a159c42d05660722354c28d0c4e1aa4357c1030c451aa635186468d4f02a46478b6c8c1f183c2e683148d470d7c12c825d01521a866478b6e8d3f041408386588d3308b431d466b86622c421b5cb5d16da19b2146c28d06c60cc42a28b10851b0bac1398699051a0cc432a836b0c961434075825d04b60dd4060869f0dc619ac1af8563067615e412281d10d411a7e1ba80eb04ba096c66e869e86d714341b2810707560dac1be86e30dd61b5c1ab80c1047e0cea34cc273051a0cc432a850d01d6097412d83770d32030436e83570ac615e45b7866d06ca2c4234cc377049a0a3419886550a1a1a6419d46a18cca2dbc360433b81d6097412d833b0b1603e2146c28d0a721bdc1bb82730dd2153436a869d98c6161c2ad830e851b14e414683770cad0a362a685390d3a03ac146825b04ba3374323428d847e0cc42c285b501f22d0407083a904b20a34518891f052e1a8451b428d851e0a3449589330d4312442a486508d3b1b5c075825d04b61a74126858516ba09cc367469f8b9a0c3a34eccdd0d951a661a58b108d2f10b45a44693885a3252347c37d0a720eaa346c0a906111a2e1ba830f0ba6162c65c430f84ba030418a430d861a0cdc1874091812203fa0a8ca2f127a054450d407194d615fc038468595da2ee40f0460f84b609742aa43398b7e183c30883390b52332a32fc04d1561196e43188550fca30544334527993a2dba203c1bf16310f2629c8526823f071c56a811e81170f240ad84068013002404544dd8012137208dc009023502de00480b68b2b00242ca40c98012032231cc009178111ce004847280b3002402c408d80120232048c009012110f6004843c88cf00242334469801211a2067c009019d10ee0048b348787002421d436780120f0a00bc009002d055e2158b9082970d9c57f40098cb60022007c14b02ae23ea004c00f001206dc31c462986ca034a007c6290cbe003a33ac4d916fd196e32d865f830a0022010c065004105762168a84828f057450789f3028e246a0a2c145143505265178a0f029227ca32ec379065e) (ReplayFast.packedGroup 6 0xbc4198868e838b0ea41d28a3c831308f45bc412384022e0206dc44b158d01c61c3807081772e7c5644093800e0c0a038c52909a211ca02dc05b01261daa02dc07100b62e54394409381261e7c03881890a9d01c602d872900e21f3c1b787c901761f34081870d01261e7c120833516f2096a05dc7cf01761c34049879f02461d5c668825c817701c43e7836f0f92016c0818728812701c402d8729012604143e4836f0f9e14d454d876b0a621f2c0d782290ead024e02d8729020a016c394809302021c32049c7cd00e21f241b787cf178e1f2c1148757017616ba038c05b0e5201c43e48093020a1e7c11b8757041e016c39480710f92024c082879f01b61f3c119877d040e040c38686950ed608f410440db80b61ca403887c90446024c03887c900b61ca4082879f048208cc3be828d16f1024e02d872900e21f2411187cd00e21f2406d879f038a1f3c04986950ed608f40e8878f040208265e287be838b07143e5824100e21f2402d872909ae186458985230ed6076622e8a9e838b016c3948b9d0ed601c43e482ef060e090403887c90c32148c22e81b119921d02091c1b90f9631943db805b0e522cc44df40db80b61ca4104807180e208e409187cf0f9a016c39480db0f3e06243e581950f6e0b9412c418980b62e0c394415786a232c40ab8c5e824701c411a87cd00b61ca43ab80db0f3e06e43e581ad0ed62cc43db80eb886632c206dc07100b6040439440938f96016c3948b9504b101c60388093046e1d5a049c0930f96036c0dc879e81b701c42a380da812701c42a180da80e3024c3e5807100b61ca45ca876b0a1a01c429d80da812701c429b80da80e31f3406d838d0126154403882270ef9024e0e287570e1a1f34637805b0e522e743b580930f6e03ac3cf830f024503ae2a580da81271f3c02d8729038a1d5c5ce876b04960e2438687cd01d60ba42bf852308ba2c14049818912e507163e6870d087a1f343868c650f6e036c02d872916621dac2a581d8824708f43868c6f072617842f381b11832157c3a08251024607143be43078af60c1a187cba7159d036e1c6810f0452016c394830f0f9e15043cf875701b61f34107846f137d0c3e3ab8c6f0e1a14f42a0879f0eae083c2a0879f04821d5c06d87cd0e1a111c119877d061e15fc291845d036e127c20b87408a831d5c06d85408a7b1edc22184778af62b3a06dc70d087a016c39480db16b21f3a06dc70d01b610f63e580bb19110c1e5b787be81b7016c39483890e1a31943db80eb05d22cc42bf876b0496148c22e8b05009a036a0ecc1ad0f3d036e12580db0313105455840db8636194c25240718e1a30543df405b83b208dc02d83710f9201c40c4879f01b61f2c0da876b023714e454d40db80b60dc43e481d900e214f417780db08da134423b843d0236103c24e41898452076202dc7cd03b20c1c3e4823500b61f2c38681890b0a135e2bd8a6f0392135c3db418980e20744564878e80b7062402d454f836a1f2a286c1b50f3d0c1e183823503b1083e0dc87ca83b31d5c0ec879f00e206e43e58537041e1dac54d8070841f07643cf81ad0ead07663ab807103121f2c0d78c090ed506265e3807081d7177c66385c10f9101c60ec879f01d61dac3e780710b6606243be824d194507662a081890efa03ac3b587cf00e218242df87be831303ac3b587cf00e20ddc1178757035a1e7c2a085df06361c3408387c919961efa075c7cf03b21d5c075822b0f3e06dc3a08c070311076e1078b9683b31f3c11a80ea83130fac3c740eb8e1a14343cf81890efa03ac3ab81b70e820c3c535857f0cf204e45b8878e81d703ac11b87cc831303ac11987cc81d71c34286879f06ee09340758757045e1df430f852308ba06240e28c8d154e16ca0c4c5850bb62d32075c70d0a1a1e7c126850f01d606dc18d874114d615fc33c81390f1e07640ed8b4903120892286c70d0a1a150611687cc8a1b08a43ab831b16e21e3c26cc21315bd0c6e1af85790c120c4e6558b48861f15e460187be860f03dc301428d86b21efa12ec22f0ef9096e119877c84b306d43b5422382061c32104c1050f9102ee308855d16da1efa058c0bb016203b414640bb8412088c058835304ba096c11686550a1a03a447f836d01750826058822d0caa082435186e2843f0f8c1344209844602c41a9825d04b6143c074836f11fd033e103821e819b0e1406780fe80ef271428a407380e601dc00b40bb8232192a058c6230176088c06683510a1e02c4104863b06a20dbc1c885e70abe08c412c4295845a0432066c0cd0ca909661208ca30c69033611c8622819708ec05a40bb8c46033405d82390cae032c12c82950dca046436842958a1a0d4414a86cf0162190a14ac1190c75096637481190da9032e32a80bb0c9a0964325862709b22d6c29b8651037208d431640b184ba096c075837111fd028e17f80cb0162028a12cc37104b10a3605d810e84b303ac12d825d0a1a0d442aa85e10c6503363238223019a0dcc18880bb04b20d34146830711ba0ccc14a831311a90c1e066828d069a0dcc18880bb061e0ccc183831311ad0c3e066828d069a0dcc18783138722096412e85df0bc2172c09f831501ba0c22187c28b051e235a183c04918c2182a146c34d06e6143c12e825b11fd08260808626819b033405d825904ba)) (q (ReplayFast.packedGroup 6 0x8e40af8c2305f21d743ed8797086630e217cc34f06de0e4c2f085e714de157c17c8c8d163608043ca42dd920a05a2068c0d1197905a6298816905ba1964080822d0bb5196613987988bb70b741c68273021e089c2ed41698a6205a411c81010f4e040432c416982d20e34341c22d021d0e3e113867a82d3057c1c781690d0617841ca46838af629bc221868196361c4a0b4c531044e057c07b868102d232b442c4681844e057c1a7836f072617842bd867b8dfa2bb43a5463f8a62308c04745ff902610cc42045d1823204322d8cccb0e4d14c630184cf871a08ac08644b5942e1e9223ec6f900de1c62231cba1101a16c4413446186e216da21ac0bf048a11f21c1c38308690c463ad874d0e9614c43aa416982be19ec40b40eb8fda16dc3f8408f81d61d9c62880eb011e19940d787b8811f03ac0b48bc70f7a023c2e880eb061f08e43dd408f8ba203ac0b4847f0c7e092c1b78311011e0e4462f8cb10bbe1784230846314d629bc3da8c2b096a0c3c2ff84cf02022ea439245d182d22f1c07587bd06de13663da8709199617445b640eb89b203ac33ec27318f103ae26c816901d62f1c337c27318a503ae33e84d905ba19bc07582730f6119f626c82dd02be09cc3a8467b82021f9a293c101186913660b4866f09b204040af8119072a1784537867706de149c33cc3950bc215ec33c45278eb61d5429386fc89b319bc0af816902320e542f08a6f0bbe29ac6338677186a2b2426c874d0b621e5233cc4430b621c4a33bc7db16361d7233ac8411636204a218c42d08622052339c819101519be11681688937126c37f45698e2a01bc3ae416982d215a4626439781be0e5a324c25702c905a6153816886732bc419c4627891e192206dc54b01b509762a4825c8acb091c2b2456d847e189a147c28f0ad90c3e1e5830e8cdb08fc4ff4565818615922e0c37b16bd05a6139816905ba17040af8a7f0ec9199e11e82410ee119960af87528cc30d4405a4653840e02d22e0c79b02d209cc16e879888fb029c57a4381885a1452000c09b000105a6302865702be0e043b781690e921d9c329877082d30e0432b81690b7e11f20b4c169165d0e060af8c4d0cc2057c1c085c10cca0dbc2d887550a8216fc3a5466582be31222e0c3810cc20d440af85c10cca16d42dc8a6f0b5214541c9836f0eba10cc3de4665835a0be2330c5c102be195c616438182be1704330838114e119860af85c102d22d6453845c18cae17043d3865986de1e9432c85b10f3519660af874e8b83057c5968566871f30a41c7865906de0e4c2f0857b0b821f8c2d887f28b83149c2e088b4871f22ec46287f7117e21841b7838e8cb31fe429388c0871f0d3c1c74657871a11ca32ac06f0e9d194e1b785b08b9b2e843c945c188862db442f438f80de0e3a29ec0a91119126e221874886732b6c26e416982d2311432842f997421d320b4c38d021e08e40b482d7071a043433a82cd04f609cc023815f0aa2196442184a102fa10ac50084fd067232c42e0416984f609cc023815f071a05a417c849b0caa0e34139816905f2150c61882db021a194c33a81f908fa0ce41ca824b06de178405a85cc82d309ec139804702be195c32c86550ca6195c2a18273071a043433a8c3103f213f40b4853d067218b4641879882d3011c0b4847c8cb3105c42146578ca60e340868675021e08e42a8465582fa210a329c45d0ca211b42a18c310ca505f60be89f90305194e23e8c9b067119460af8566891b13a427e832c88fb1dbc3b485410ebd067622f8c9a82d328644bb415f845215a20aac48d14ad044e52c89db12ce294c50a801b056e0fa40ce81128293108c1f9849308f905160a4814502a6057c4f6415182a205a448d8155141d10462088a2c828b0514504460d87621832326c5ef08a1192e3248a4f09122952324c485091a2942323c36705ae067a321c42508d518f62ea8c8a839706fc05381ca8c77325c66546359142227c130889c8c671304207850a8c5b1e2416e878a8c4f090411d88288c470c840cb461f8402320a30dc7750f3a1c1460a87a48bbb17743e3453d85ba14f2307c2d105a917f638387ab18061dda2eec7150f0a30543ed45db8e0e1eac3bb8c150f61174e04684d68ad707ec2b54569846a30f226bc56900ea005a102ca9d0e16029c3bd41ff83fe135c39a41ff840a07fc3b9453d8f7614f43da45cd94de15c22e1cba10f2d17063e287bb0f62098416e8a308b7f08445d545af99461e0a2c5c24118e20b6c0ab45718f3a1e942df8774889f0cfc4fd43398f8e1e1405587db0f8e0ce43c2443f889e10fc1b345698542005a2b1c351069a1f122abc31d05a505a60b481508aab26cc4ed80df145500e603080388a9f090412588728a8f0bf4196454181560ce2148c049052114fe45d88b50b7e222a29ec78b0ef214c60fe86668a1b1d7c0d8873489af07ec39b43078aae0c1a268c0df13bd127e66588c888e708e408740c997da0322237c0ab01c910f61a9834f0ff9078e0f1861a886b14fc591416982d224421d7c54917950e261ab851485ef0f2c25c85fd05ed02c644081b910a5024e049826e807b02c401e400181620002187c0b108690c1e05883ae85ef02c42b8428d96ae169c550425d86622f3212dc357096e145a12cc2f71941088e12280bf041f02a457a420986c2) (ReplayFast.packedGroup 6 0x22e43ff8cd10a6a225c117886488c7023c02d83330bc2089c292439798620e5c2c14435848214542428c5e872f0c3c0588724816b314405a8239072e02c43de4397872e02d4118858a872f02c41cb88bd045602d21cbc0b5072e02c4047805b061e10d4080879a886b089c41543978162023c02d83330bc229bc1878725020214fa05acc4708c602c404780b5072e1ff440183330482179c2af8ca304661fb21cbc08f0162118c05a8397066617842bd8aed16da08cc4494397919e03ce1208b790466225205ac0f30ffa200c21a836d0482326405a84cd0416081c3f887e10fda302c11787e9035a1f92079c551066617842bd8a6f01e62bb41cb88d111361454117818f10d10e5e19985e10af62bb45b68a6f04822b0464c8c5f0416131c264859d072e144c11785ce8a2729bc1208c5f0b3a08bc289886710a206b4605887c8a27090462f8cb10a6a144c210869b05ed0e5e1cb883b045e14d4407459d8d5a2264658851308420bda2a8c8cf119a0dbc31d88c88a6b2d9465885e10af632aa231cc470162118c298c2270f35118e23183330bc214962bd80b10a61127e30f87f288c702c404788cf116e023c05887fd06de118c57682271129118e2bd85e1093d10d6401830f0fb90e060618a80869f029c5ec43198186030440f430986e210d2170c0c3099a2a020a1c47102850b765d882dc836f12dc60f413f8b12187429240b1869e023c2a8808f036e0d3c058805b06da0ccc2ef85cb027e2d9c14c80bd098a0c6209fc1b7027e14d45d1824f0acd02c604781b7027e0c2429a8ba3069e02c41b683330bbe17845358a6f18c608e41a7867505c20e042318b7d0c0502c605885110a5e2a6c2ce40b18c7e2e8433780b116fa16bc1b888248cdf06b40da886a8c7f234c0dc886c8c0720540d686728b3b08e443681ad110515462dc85a90666016a29ac2350611149e0da87d686670db41c84309920a04fe199808f027e016c184834f06da0e442f0857b0cf104fe113813e88871c2c2218754832b030c060871e827f0ccc047813f032a0c2602d8239069e0db41c885e114de12d20cac101036e023c02d822d069e0db41c885e114de30d45e38c09032904fe19981b7069e023c02d80050a4e0db41c885df0bc215ec09f8a6f0cf62c6c22187130a6a018c102870b11b6254c46c82fb168e0c22199c22f066606dc1a7808f0452149c02d836d0722177c2f0859d14de1e1c3ba8c750e4215441218b950ec5154606181e1098a08e45ad87a50a6e07243d1452780b61c143158774866708bc199419586da0d3c0b4876f032a1db2199c2350665126e11c87a486670d3c047849b00b60db41c885e10af60cca24dc1b7071f2f4430143338e0a2bb43ba42a9849e18120dbc2a9071e0d3c04781b70666016c3cb836d040202d20dbc5270462023c1c782a90a4e08d41a7805b06da0e442ef85e714d6157c631849b0ee21cbc3ae81b70e8e06e409c8be90fb1126e11e81ad19462162199c23b0f2d0aa6199838f069e15442c18b650552126c11c863e89370d3c5b285e114de3264262849b035a2c6c0db866f077a08e43a2466f84721dba24dc34f16ca177c2e58c99098a08440f98755017a330a154c34f16ca17842bd8c99099a0aa43a684430e050aa61a78b650bc215ec64c84c5055206b4221849b036e0ef437d42a9869e2d942f082a90df916be0ca85cc8aa308bc199c38f049e0e34239838f049e0d3c047838d16ca179c2af8cd50b5e15443c1834f16ca179c2af8cd50bc229bc64c84c504820dbc1c683810a2602d425981f904161414281884b08360cca2d7c38f069e162e0478b650bce157c66a824106de0e342d780b504161cd420b81571842162a1c7c5270cde023c1c788c3069e0e442f08a6f047212d233cc74f08861c12337c38f0a4e023c02d82390f4a19bc33bc22f0ee919be657879c8a4f30f41c7c38f0452023c293805b06da0d3c1c885e114de08e433b466584721f6a293c34f011e149c02d4659845a1f6a293c71516c617842bd8aed044e1e121c7c38f0472149a31fc5df0bc215fc5378aeb0e9a2c6c3ca4527869e0dbc047805b07221784537830f0452149a1c7c22d071d0aa63aa813f0af60d3c17d80a907822cdc1548308871f08a41b7834f07221784537838f0c7e1a0437e463f8af62e9c221875a871f0dbc114834f072217842bd8679071d160e047805a861f093465341698492329a047c08f1656160c11c8169061e18fc3328c310cb20dbc3de4665848208ec4574659816a08043c5462d85c60e521c1c2070705048e11f8122861f0c3c0b4879a8b070c3c61e439786a60dc411f8391016a0e5c2c1461f95da222a2e7c5e10bce15ec2af8c8d040222b442d8cab19610e0e1008886861f04640b487bd061e0e0c0b4810106de19f46238709072617842bd8b6d0f690c3e187811902d21ef2187c16907061ee4301836f0cca19f463f830e89b3173c64443838456187c04783830cde0dbc0b484d881d703ac3fd461f871a187c0808ab48c3f023c0b483830f7a089c623836f0726176e2f0857b0a6311bc384452d910e2ce43f8447b8fba2bb440e446f95da2db4449443386560c9428042dd83fa11ba0b4c531011e05a423d80970a5905a616e866f02d2023c29882dd069e308c139861f0c590be6100879285bb0b740b48531011e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb43b7824901822d742c38387171e16ac5628795098a0782230c53d080f029c05587f487230d3440442438a9e21ec12188a4869f2b2c60b41e3899a078a11ec357080d06de1da834e824f0d5c0db41138382049a00ac0150225047e11e8b328047008c08f418f92ca006a0adc6f9182a1c72056c34d015a056a090c121031e256a090c1211405056e1b88461072105660ad8159125911ee037874c88df0ce430b41c7935a071c524446d8ad21ef20f1c1e315d5110e29b8b22871b110c3da4295871a0a52231c5a90b61053e2488590802b00540a7446194ea1782110c23104411166139805a88970ed41d884e287b725f447b4383870620fa1c9c55b06290e0e41e8c8910210c4e53b8366824f089c09342e980ce005a153c2e905790836217838282a31d7c0518127054e1c6c0a8835118ea0dc41a883910bbe29ac3b8824d15762fd426280bd041a1d820a8c3710466085c442815114d61a1c56f8874854f0a9c1a8871b18ea30343b042a78e36046411988830726177c5358687181a21d20d5cc5f17262d0a0a8c5df054d049e30280a3824e1d7c113812701461d8a093c15f024d051e31d877a824f049c22280a3028a1d2c63787750e020464116805b0f062d8c2f0857b14de0c4a0a2c1010ee9049e22280a30eea049c080878518de06743c04127814611143ba8229014611143ba822d014611143ba8127043604040a28146824f111405187750a96040405a82e9024e105c252845d100e326c2ee4127888a028c3ba854b0202166409381478fbe213c426836f0c7621220a2c1ab0e95049e0a3812700c210540a24147828e0f6c0a84445844e312a21ec57b16da1f0a21ac06112610fe62598c9e87971f1c575878c86db06e43a442f38b7216a40abcccb0ed1028e05181b50372057c3a440a38146093c0ab836d05e61f5a1b6c24f071a11cc2cf87830fb608442df805b0ac61f1419982fb06da177a1c9ccd910fd0db61b6857f0b963174262866903e5055e051815707261f5a0abc1570f2a0f2c5c187da87970dbc5d085b90b52332c3e24393849e0bce11b8566854f332c43f4157849e195a051c0a30eda1e041178a708147023c0518351071a167c15387710cce1d7c1b782110b7e016c19985e11576198453784c5041630ac39984b3082e055c1798506854f028c2cf808f06a208f41538785035a1d2c2258c5f0a1a117420b8be0854f08f42cf808f049e06b411788430eba105c1c940a38146093c32840a381460a9c3b0439385d2055a153c15f035a1d32051cb8301460d441008c830ee1028e1fc823b06a2023c1008ba1054e2cfc31285b30b7215fc2d48393040208ec0518715178a1f1a051c351174216e42d4833300b608ec1008b3f0856023c051836916a209ec039439387960d441b7852318ba0e4c66584a9097217ec2fb81ad09050fe63b983f904022c242dc85a902be10d4438836f199621ba21ac1ad10b20dbc665885687f32e0c3c0439798d624aa1c7c0dd13610e2e1ee845885c30fe41b342dd86e60b82072c56501860b72058c0a701ca032c0588572844b030430a4117896e300c5458bd4822b045408b82248707117c61343818cbe0b621a7c139042a11a40f8413f827e17a219bc40f088a129a184ca011572129a09ac46d199103ce512895f055a28aa075c1fd01970d3c576408f811e08e407540b1866e1582047c0b10f7602c4079808f00b6032c3c583510666179c2af8ba10f3503ae61e80cb844e03ac11c808f00b60db407980b1026a0c24443889911160d44065430980b61e2c1c78bef0b7216a421a413581d60404047805b01e602d405880d708f6118c29d89df0f1607f44e484ef171503ae07980b50162023c07583090702016c09a84c50a5e2d6a1c0c0b501d60e2c05880f3011e311c56284c500b60db419985df0bc2172c2bd846f0fe20e043fd43098162023c02d8c43072d03ae0758308826b0db409a88870fda222c1a980cb8706032a09ac62b0fe21fcc0618bef167604d2075c0f3011e035c05a80b10a5e11841b6847b00c6260421e80eb0fb911864558837112a1184464411f87a2047a23dc0c30182208a231c887103a31ec44c430981e602c40478c4306120ccc2f0857b08f631d42964309919a22ac3fe8837061222521c7c8b71176222c65788b481e703cc11c838f01e602d4058808f00b630c419985e114de118c57187ba88c7167c11a8166871f0e3c11880f2886b30c4199438f8c0a08b405a80b1011e30342318485011e02c405a8463181a0ccc2ef8a6b086a0e3c40e8caf10690e3e19985df14d602d40588b7d071d118e6068462890b0d446198c2914da2262231c8cd116e225406788c8887b029c054889281e703cc61e44359076318c45d438f98c605a443c40f3871e02d605887bd016a08e407980b5046602c462383978bb60cca079c397016a02c404788b7087a03cc3fe4397845a02d661880b1016a023c02d83330bbe17842bf8a6f15d6118c1cb84850f2622b421a889e890b02c419985e70abe177c2bf84851976127c45d887d193206ec66a84c510a20ef444c449f81620ccc2f08a6f0bce157c2428c89086a217411780b10a7d121645c8cd50462225a1cbc46302020e5a231c08f016202d402d83330bc215ec231848510022db4465448594de15ec2428c89086a127c117885c890b) (ReplayFast.packedGroup 6 0xb1405081130c99078e0f38047173a035a09bc1e7026207e402d80bd047a078c179401d826e054c00e42f78952108426582f687230404085435f98062a2c12d411586ee19b205ac11508e602d20e5ca9303950d1627a849c82270d8414e8112864702c4191884710a10c8e217842d10890b8e0b389b6857f118420387ea81771e0405380ba852b07544fb424b945a13444dc412984d20f8c2194039825200e2080c10104430b8c18d80b504420a5406782be82030c6c05a81010496088414a8c15057d0c6e11c8682819b01a40664307837202c20c3cc3704a100060c3800085f30dec19786c080030ddc287800082c3006c0b08c25121501c629c807085cb12a418341fb86460a2c5a5418786ee2a1a091c8e911d60a0447740f785aa30fa072c32f0426137c284844f068a14141eb8c1c81a30dd409140bb8f0202ac40240b185ca02ec39581fb05ca02ec39581870fae034408287a30f8602c43ec82330f0203941038793190202f411b856716d63212058c2e501761cac0c387d701a204143d1837f0a6614a41198239098a1e043888c110f26080406180b081a30b9402d80d10c821f62068c1870fae08dc3e182e501761cac0818711020a1e8c12081870fae08cc3c0850f00b61d642b38c8501ee03443c940cb84822e62058c0b1066a032a0c3c0bb0e560b940c381fb82061c420c3c187087a16d20c3c1870f460b940fd87d903a217320fdc1870f46090412882f9030e1e8c120825101761cac1728ca304161e043a181030b7e1c4402d837303f61314290857f045e0c6c3ac41fb877a0e5a0c3c0bb072a1caa07bc1fb037e061a05dc39106be016c05d8a6d0f4502ee1af805b06ea0e4417280f70fb2334c26280bb03a21e4a07bc35f00b603dc3eb8391049a0f2c33187108797041c172435f85ca10c43d183cb088a1e4c05f824508621e8c07b87d707220b941af80a70d0a2bd4262837719a61f62222c4310f460b942a684310f460b9407b87d707220cbc26f8213020e14142ba8710886303dc3eb8391019e1f0a07bc22d01ee0f6e11c810887230e443c043cb820e1c421c8c39104621c421cbc22f0acd0e5608282e4872327d411387a281d32804311400181d210b400042f186620bc436040f9885603e21c2c20701562f6a19cc29d05ce0dec19c82d887070d8415e437187b6271a1b7c431101e10bc41d43538bfe20e208ac22d016903ee1bb85b681f307f40df84b71519007e2168a7c80031a5c53e8b550c12007c535811501f2000407d434d8c1a2d12187c6270c96122c2488a64829b27ac0a68902841f0dd4060820e811f023c45842f3811e1e42172c08f0fa10b8e04787a085b7023c45342bf811e1f02154c08f10610a56047877e8497023c387423d811e1f52101c08f118d076604787ac8367023c44741b1846a2b7411481ab812e04220cec2411981062655e8035051905a61ea840882bf30bc101878682af06cc0d887a282a329ac4f84147872e051c5218283146d051e1438c58828b149c3b7411f8eea1e943ce823d0f0d044e1bd8348816b023c3e940ad895a0c0a047c445011e02b40a8836f0226051a056c0ad022602d2047c113011e1c02089c15106de047c0478113028a0546089808f02d217720a2c70b011e1564389411f86a60622089c22d015b30f4047c113011e133c056844502d21e143bd8241069a076462f4113899e02b4222814481930a7458140b5845a1e0a056c169016a032404780ad049e047a064c151015a081c0b480b506d2023c089836f19aa2f9c2da85b908ba29bc2d48ccb0192057c11c8383070a0a745b3809705920b62064c11306de02b466a85b90b52332c2d9857f02a205a405a808f00b60e5406481690795032616d87c30e4e0b8c3d5829d16ce025c15f80c8822705a408985410cc9054605680f7055102b611580ac823f2cc430240ad8906126a051cbbb0f0d023e0478151023e0dbc05680a30dfe2ce42bd85e102ad05460478101023e0dbc05680a30ec60bcc66a411f815a05a43b840ad815a0dbc04780a3023e04041168c6f02a2062623b8b3882a31c4c2a0870a823f30f40478239015a092c1b780a3090a158c32940ad811e028c0568541022705a43e340ad815a05a432c40ad811e028c056811f02d21c540c487a6815b05a4332408f811e044c38e8727011e150414a872c811f0a54056808f02a209340ce805b049a158c0d5419d8ac6329a0a8c1690f8e1f6c08985410f09047e0b48353072102b60b48c67015a1cac38d872f1626118c30e40ad888a047c3b481510a8202b43b782390dfd047e1b882e5023e1e04589845f0c3a18542d480c100b609cc3168776823f0b94187811f0ac606743eb85410f85047e25c849f023e08b43d144b986e22c4c30e85a9033a0d3402d82730c5a1eaa187c2e506660c3c24fc34d0f850cce22f822485cb05a43c282950fb615043e3416986662e0c0af8333011e0b940b48566890b1e94241c5410f390e1e3e1835183721d52199c60502d33024116816901460ccc08c810100b618ac657870a866705a405181190202016c315871282d3044c0b4815102320e1c02d416982be05a20f0c2350e2505a65e3811900b60784657835109061c9c1a88169066613643a444838e5605a43b641e18a7607821c3c71d0f060d440b44249808a03520f0c11900b6)) (q (ReplayFast.packedGroup 6 0x17140fa41ad91c22af446f41a7820e03620d0c10501b1065e1bb8222832726142fc8031152d05b6285850902da12920c6c54b08ca0cc412e8259084605b465b418787f6284a0bdc37b01b105b625582e082d70dd406085cb0629055e39c81570ec5033614280cc82d30a0c066415f8502033209ac287019900761f6801c81d32ab40744113892605a2086c877048504061df81b6813b190408085d08123134c2a34059831a0f340cd81bd0b4616842fa85bb075900de1b783528023004401b83e701b201645b4827080b3036419080590b7a024404e820907f902761f380d906f600dc56c832105160a241d589e7092a0eba048c0d906f60f9c01b8ad906420a2c4f3816b0c160efc213817b013e02840864059802200dc1f3805904e2014c15d82a101b2005c1bd81e5060213745b4405981b20f9c01b827106f60f9c01b8ad906420a2c14483ab02da279c09c8059013a09cc31c8113060209545eb80910211027611a823107ed0166144809c802300441f38037034204d42de8a7708060d9c02c8147860204ee08980d8826b00442de803707ce100c15c809705a6016409d83f7044e019e118810880230c84139803707ce05b44f3832102d616f4033813505a60a2c3058053028e00442578303095a141a0a3c017013e043209ac28905720b5c04e40678b7a00dc190828902da019c16b813505720276250830f0161019e01b809d0b7a0c84144828b13ce05ac029816d002e019c1fb81cd0a0d019e0338193027b0f1c098c36101b10436086813082770c04323410d821a0dc209ac0a105a504ce1cf85568263136c1b84127989e24aa08fc1470536033208cc35d039502b616985570159043e16f80cc821b037c07088ec82170334558810c81cf08fc073405780ae0332072c26101990366110822b0721033606687990216039406c85fc821708cc07280d90e0e1ec45b787aa81cb042c3bb823303b215e453580e5021e0462072c0e503b20466082872281cb15e4535805b023203943c48ba90f650396113811903b21534085857914d60394448410b8af229ac0ec810b023e016c087c5e91972043a08fc1d9020a15f42e3822d1066042c41781271059043e3c481d10f65042e0ec854d03b20cbc5b081c101b21c1c053832f01b208a42cd800500c62532072cbf5017a0de407240d983b2041c3cc80cd819a036454840cd83b203340e8878902161c1c087832f00b604543d5410f83b203343d78b2d06d5042e06681d906ca02c408580d281b30764066869501b103363d9811f019a07643a881310e46043c3d48629026a1c1a098c0cd0ea2047c0ec81310e0e31943d4862f026504d609a82310eed04d608f81dd0f55047e08f87b0819b047c3d880cd019e1eaa098c10303b1048e1008241199e2f14542867f01960bdc5f3410f8482043c0c3411f807208dc53d411581860804640410f83f22c6c634860915be1e2205ac33f068501fe1348a0100fd010623e8724807308b42888041016a08cc08a85430072087420b810f02690436091810d13420a1c4d2410d850a0a0c4d740398072144408640398a2202d408a8cc90262144402080b5046e08cc09a833100c204ec0828103027a00e408f81ff0297057c39c411f80c6081408f40398a2202d409d8103046e04c40028135027a0cc41198063029600e40828115081613d4275843b182e069c421414b8a2202d408a8543068a1802098c1150a86111c098849c827b144405a8331022a150c1348a011792180209dc22d07b504de38b873f0e6a0e1439c41358a220acc05a404184720102087c3a509490106020831b06c6043c220843908d211242238233022a150c1bf810300c6001409a84150932102c20b8ab9075610ec01c84f509fe305c0f884d5034e04ea09ac31b021e110421c8469022a150c2528135074a140209ac51b021d04ce0d68764823f00144a388e7133a265c142859a821f08e4116811f021d04c6205840f022a150c0a584bb0625047e08a85430945045628880b50a860d8c1858331047208b416b83fb18da0dec07f8108821b0bbc05a410b874a03641be8443049e04d439d40d9969e046c3b240cd845e1dda03fc4bf0c01011e023827300fd023e2488a66810f09040c3407f83ce07b4023813300fe051c194808702022b84135810101920da4085408783da04cc03f80470652051c0f3808715c2044c135408783da04cc03f8047028e079c0278403027a2a9404b81030c5e021c066803501d2280413f82f90432081417140878c5e2ab203fc40303ce013c09e807f026202f404780d9010e04143cc408783ce01fc08181f9010d036605e813103ce01fc0278403027a036445482190436224459e88b281b32a240fc8219043603644108115113903660fc80d903be16b42c48bf50e4503660df881b022a2222047c1f902020aa410182db011e2fd42c382190b560a940d940878f661e243d58707048e2f1203fc253008e01fc0868ab30d1d01fe3208100808f079c023807f153613a414c407f826e0dec36081ed0266171414d813703ce01fc5888b610c6e2b6454c844b0a0101fe0f38047026e013c11e8b8703da04cc2e2829b03c627bc201808703f2095c06c80d7020613a42798219182e0d9c132807f032e02c410283110372047a11ec1ed0266171414d81e303ce011c02783df01b2) (ReplayFast.packedGroup 6 0x26b40e38327060a009404d80af12ee01b401e4043850a004c10b81210086280408f4043817e085c107804315d2096419384510812190a021c013042e04840218451046e1152011c141062600ac0148022808701241dc8425084609f4235804300c22c2c147802b02820c4c011c01b149626b451884a9060a008a009c1d1041e085c09083f507aa125c2788b4509ce050412c84fb08a2044c20f842514020e04093817702e611ac02180bf0032006c51380bf1496292450883f10025049e1c0830f06920ca405f812686630394518432f836a1c6a0d4c1a90ed10c6e1b38467085104f6122850880eb26142de807502790c5605f8a4701610c4e5248a5d02be28ea187ca27144205a448b401d879e0072075c48b0161036607580d8861b0e0c06c423d847a03620c9c19301b106360c680d8826704cc06c430b8cba0362184ca9701b102d605a80d880ff01fc06c42f185e20362038c07101b10be619c80d885ef1b0406c418983120362179c30b01b10bbe64880d8838b071406c425d84ba036208dc11b01b10a3614680d885d70f2406c40b381660362173c62f01b10b9630080d885c71a4406c42e188ca0362069c0d301b10b7e66480d885b7106406c42cf96220362162c5c101b10ae65e180d88567331406c42a9873a0362153cb6901b10a965b080d885432d5c06c429b86f20362144c32f01b10a1e19880d8850b152406c428386fe0362130c2e701b109662a280d884a314e406c42458a9a036211dc3ab01b1085e1d480d8841f0e8c06c4203874203620ffc39f01b107461cd80d883870d9406c415586c60362027c04f01b1023e047815514a506fe1cc80d8832f03641bd86390b2a0d3a013c0d90086009c1478aa0820303641bd810106c2124c1538a0716ad028e05187a682c70bac06c41518f0a29b43d34121874e036208cc4910161013e1d4804e822f0e9406c40bf817e02aa087c0d904061402085c0d9066209f2083c66b01b1041655080d8802704441e882e50385003e0098163001d0256120825117ce16d419a809481e32ac400185ec81a30bb465040c585f61a9a05fc10f0161024609089610cb5013e49b81c5019a297a000c04f016202fc055822700021e343b98117045a1e52000c0d90156153402780b1044e084c0768205020a08b406c81d106ba041c0008119018a016c1bc832f09be141428480f107ae130c2bc8151012100063e387c5049a0002062c2610231013e1138039017e03b40558205018a013c3c687730f2a039425b830d0b921604602404f818a0364076820500c61534109822901a2013c08582ef094d042e0028ab904d62584055404f865e0e94184804f094d034606c80ed040a15341148213018a018c01c8a010716034419783a5009e31f4281404f882e13ac03081f303e2013c08540d181b21534109850509be31f2062c039017e03642a68331082a096421580c5042608a41c5850a818b1e343b9835f0f2902fe06280d10342065c01c80ed0e4e1f1c3e28245017e0ddc57a82270409065e05881a101a20314055835d0e4e1f1c12280010f8a2ea4119858518361dea068c0d9020a034208cc785022e1f6a083c01f0e59034611380d081d7085c2a683310c660632068c0c501560d7408380d1023212dc39680bf01d5046608c80aa820f03b40318a9d01b2153405583630cd601fc0df40d18e3a1e0c0cb8784818b02ac1168227018a03440d0872d0e3a2b94114871881a3031406c81050e4d0316062809d00b6091411380ab06ba31cc3bd40c5813a016c122820f044e027402d822d089a1e0a055c0ab0ef214c4081872501b203143de81d101a21e2a062c0ab0ef2040c39283eb0f16084456f80ab0ef2040c39283eb0f16093c2d98b4104161cf40ed822f189902ae08387bb045a041c3dd80390162040c392879b050603143de8377036a19b40558766818b040c39281070f760a0c06c81d1013a1e2c02d80c5098a07fa083c1070f36033c3da410781b2041c3848c150f69040e11d878b0206039c3de410381b2041408182830f36090414242838f36081c119877882070364082879b04761e2c08187090f7633443bc828304161cf41178753037202c46058c3a85070904141428582060a0c384423b81b204143cd81030e12080411d8283978a1ed2068c09d01a2016a073c1d101b102ae05f878b017a29b402d820709c21ef40658273098a1ed460780ab0e7a015c07342818e7a039439f416d8c9e05b213fc0dd12ad09c623d870280df1eec389806f0eb509ae17780d884c30bec1b980c119720e4c2c341f788d207da0a5cc2f0295095608180d882af055c0dd80b0834b0b2450941a3834a0b3c0d14253952a2b32121c2cb14c5077e1c781de847b05a449f83a7126908ae4da80dd13b9088651a8931019a294a10ec221043a05a40af89188443287c48a80cd145108764898135144508264eb81691399080e1d4811e83ff14cc56141ed82be033449741818b8a06020f3ca39019a296a0f1c169147103be05482dd17e603ba0efca4518da27620ecca5f026a29320e6ca3d149a05a449b41258c9e18cc0b6408f891e023a080c3310d21002610a8add020204e400481250aa6103421f41cb91e213fc47b41c1846a04220dec2bb037906fe07289aa837b125c08f41b388ae06ca07ac0f50b1d06de0248ad28367))) (q (q (ReplayFast.packedGroup 6 0x13fc27e8021004e24c4049800b09fe045c144828709fa00840138187004601ec02d80c30bb2000c0068135007901ee049800b09fe13f451f80210512002c27f8117050e13f4013807b001613fc08b84fd14a500f608b800b09fe0a1c02b808d017208641088736804f012405d4025826200fc0f285a70256001c00180f68043002c27b828700420554172802500fe169c0018007025606fc07b81e4804b002c27b8021047206141728237046613fc1438289004e00f45738025086d00f601e8205015900f602a8169040a00f2013c00b09fa008411c8185046e08cc1168117011226ca010c021004e002c27e811705120a1c05b85a7019a13fc1104027850e0a2401080b70b4e033400584ff09fa03840b4802681c3038414382890042033400584ff09fa24f2070c2870512008405b85a7019a002c27f84fd01bb057c01340cd95ce009430640b7850e0a240038003187e09f42ec860d054e04c4169408f85f602a41e08359191d023606e89af019a268203dc1690305009e4948135147d008608b800b09fa13fc04780b0803b1c5426687028017045c00e809300160a1c144802100b2009c03d80b704720524173810880f7008400e809300b20f541448287004e0fcc2118101020a13ac27a800b076e114c21f807b182e042409d808d19520b9c2374027853a05ec1c04021803a024c143828900420874013802301be038409b810502762bbc04f8c3e804f116c18f813a804b01242ec8027054d0086024828703aa024c00e81310bd500760ff8117003a0604010828701fa024c071821d01c202fc0894021850e03f400e8049024202fc5858554803b060407e8287051217141428039003a095401081f50a0605f407e80e300160a2402d80c301260a1c10e80e101be04dc0cd8af700c6073c10580250e6d008607e80e301260a1c1448ae907fe042c10e8af701c2037c09b401d88fe060407e80e3050e0a242e280930296139457483ff02f6087413e80e101be00340268021095e0d24168813715de054c48e890b003a24b20a9c0fd01c6037c07082870512171404981a9124224940d688e51212054c1f741a9850a0a1c0c1c15f1279052e2e281f50295060614382890b8a03f427581f50cbe038c2f9814b832a016a07ec181050e045c14980fd051217140c14113824224c2071c1ff0366045c14382890b8a13ac0fa85e30352002c08980e302d202fc0a581ca82270a240d984f9050e05ec08b8ab1001a0fd432f85e309d613d40d4818515de044c181834905460d9c20780bf13b5044e2588617022600ec05582ab056225520d9c11703520a1c09089db02be278a0d4c2870512171404989c3138206a44e681c708ae01240d989d10bb2075c4e781171396121c4e982850f25071e08b8022835313e44e9419b8c6a228444f88a30fde0bec1aa86a0830b08cc11c80628297105c0a5409385120a1c35c80930006169c01f409385120a1c35c813104fa17641dd83b1054e024c169413781c602b6474815f11dd002e005824503fe06fc08b8287051204dc35c81850a062be453985d9000e02b458241858d7207ec00684af027504de0c0800b050e0a242e28a0d030604dc0d081170046016c06087168017069c0c08137022e0a2414385c51562000c57b8afd01c6002c05f8417000202ac38586fb01ca282a005c003051a08a40054181850e0a240bec0610092178c2e2817c826f0a240d0828702ed04b60588001015610b4389412b856a280207ecabf064a061c095812d01fa0a9a096c325030e04b405f8285094904b6192812b025a095402d80570e7e0a0406286fa825b048421a412b88b60c7c1928a13076217140c3818101ae2a5427e812b042604b402d813702c204ec25280be83030c940bbcb1701ad008e0118209019a04d44e540bb8bb2129204dc0490c1e1762044c2bf017606e42d2406580021be201dc065042e00ea032c03b022e298201dc03b0136048449f803b013605a40908a5680b304c413082bc807700ec02c826105420c34019806515fa296a032c261061a0a7409882d5007d016601d805901121ae416382a900c9022602c82171481016602c80891466078c0908a4081131ae402c803b04f201946368abd157226ec06e89e080cb2ae452d40598076248c49c83d904d20f6462b82a0807700ec49a8121127d00ee01d805900ca00fc35c4065826a0c7409d8abd04d20ec408b81de80b304d4522821714c100fe150813b006609bc1da83b10d8500ee09a840503ce045c519401980c20504147804900ba0754015801902e6041401d896f132226844a5801b00ca066c01f808913f900ee05f847f007625244a08945128601640cd80ab12a2039424981a8807711fc05582af055a269c4c7898312da124c01f818b007626a200cc989135e25c44d28019129d049e082801305e60eca08ec4fb054904460f2801280330f4c0c5801880b30aac02c40af94be28f40af8a4c813708f4522406d926e297c0668a3c808705ec11d403d934a04d4474402585120a1c27b84f516160602011c8f511e6057c47c4021927607b449340138026146414283e5045e0eca00cc2ad0041004e142804307620484009821707be047c024827d06260f841e2820f017e018402e81d51616006c01189630282006412c83b3030a04742c685930ade0cac0888a3113aa) (ReplayFast.packedGroup 6 0x1342aa809b02de0052026c03d006202bc0ff804d0136129408c404d807a00c405781ff013629a425280ea807b0a3c018c00b006200d60e6803503b224da01ac035053608ec0988ab8806b0a940784031806201b4338803500da09ac52f80b104da00ec2408242806324dc02b82610001005e00589de802304c41b3843f053d003e0078011009a0a9c0018277002e009413d803e804b0f7c26e4017876a09ba008c07f028205ec0078053004a099413a82610276005c1808367051600440188a0d04ae017c14e80810c72067c0c989e8802f09840bd800f0282014c01280110062017c133801700d20aec03a803d016101a60bd800f00fe0504029802504ce005c0088031141a095c03480770ba60702040c14102ad01de0a0884280bf003c0a0817b00a60074012405380ee2b5a012c00f053a05ec098805305aa0092029c0110282003c48680318092017a007c261026205042f581b7001e01fc1308121023d003e0a0803100b201fc00883f5092e021c5a28297001d00f60b0890f09220532008c08902821664201829d0276024c1328267002200f41808142802302540a085990102100c55b8b6703820504049827300b6166413080110806020404380530112017c032809503d20a6455b8b67021208c46208151018203ac30a409381260504029808900be0204043801100ae240204ac14100a6022402f8081010e0044130817b0262024c324823a8127022414e813105160b542e24089828204c413080530102021c2f5800b15a6047a043c4ff023902060a081310102021c56b800b01a5021e0a0808104c204c402c85eb0276002c1ea8959161a1664029826102f604c411d81bd09ce0034122808700e604240d582a70bde0edc22985d2810f02840f940818282004402982610262059402f8ad30bd50046008803080ef002c171406f8c620dcc12081b50ebe095438081b902461d2c3b981b10e6a082c0ae82b9015500c602c8031020901960ac801a80ab055428e402f813e2f4c2c7802f0209010e11980628073012458540278342035a000c26b0002055412c8645004e0fd420e4027846609640058027034e081403189b8804f10340aa825900aa002c01381a51769009e11b826b02e2068c2b3400180aa09ac0558027082600e40098409076601bc00080650f4a1f6c0218241043208d43c1833b0e25010e13580550072004c0378001082610240058411059a010c56e8a9f15f62ed2000c001034e1c4a037c055007201dc10d806e80ef02ac1ad826b00aa00e42098409002610ac032806f02e2086410a82cd03460294086876300ee1d7a037c26b0766004c0058bb503a6141411783e480cb002c04e80e701020bac06b84ed1769010e005826b01621dbc02187db08be298a021c7a500160274073808100b6035c0ca87950402271a01cc26b016202ac01d842d00861e940b3822f0072046c0a2403984d602c4055803b085a00e40b3404384d6069c09640398fb61e0c05587a504820cec0f04027815609ac0588745069a10b401d402180c6104200ecb85003a01bc01080ed0212009c12e82db03d60192013c28500160bb400e84150086009c108816c804f010c20a800b05da0074037802101da04241418285047600e431e84c303f208541df80270b3207dc05e801d00de008401c8c810f3a1f143e38cd10ef501be142821301a209741ee818c80cb0a0c07f82d705c1010e14283dd01a10086142800b05da008402187048043105401c828500160bb401080d105c210ac22e80650e261c2c04a81dd03f2049438040218016008438a4065801600860e180d2803b09cc0108415050a002c176805b003a010c0bd82e304760d2c03287870f4e1c14077879c80cb068465a800108ba022438a401d80b6021c22584c505da105400e8093050a09542b6803900ca0344170842b08ba0254037872e81270a1400581f902d9007601c805b010e008420a8285001600740fc83ff018d021e010841500720a14005850903f2021c12a81a100b6023400ec01d0f2e1c542bb87c6811b1e1c38285770f39007600e87130f2a15dc3e2401d86e6067400e80ca810f0b6c2598021010e0a1400582ed00b602340bd8ab30475023620a8039050a0bb40d38cb501a2117421580890a561e5409f872c81131be409f8702810f0a1416d84b30072016c3ed87970e5e0dd4564858514de0344215851706ae1f1a037cbbd0f8d0086010828500160bb4021c1c3008501963ed879517761cb2010c03900de01940d080210e261e943ca87c5022a1162010c06f00ca0a1417681a100421e9c38a87970f8e04542b5805b0f0a12f406882e1066e1372010c08700421c0c385831708b1008612080890f1a02a45e28b8903f20082044ccd1048208045e2822f0ef5021e0d087870e0a1e745b685790b960b7422c406580720a1408480db0002036403280d10e2a1c4c3818701175210ac2c28a6f04b61c2a037c0390112021c01c8285015601bc084827106b6000406c80d10e021c2c10280f8810f040c0d0806f08da09c403d82470402021c37e8bc50ea90226142807f80160a9203dc6550e0900f61e1831a804f070c2388cb503560cf2011c94d04fe238a010c4b304b9003617b800b822e002c27e84ff00421294143800b09fe045c049828909fa0084013807b01ba0a2414381170016)) (q (ReplayFast.packedGroup 6 0x2c4015802f0df600240da86fe805f001c02d801d001e02c40da802f0e7e1d14067822f00dd00be02d8033085600243b78bb70ed10026173809716ce002431b802e80670164150825f006601ac01a82e7012e00ba01ac08f0ed100ae0bd8261001900860bd826100561c9c006801d00421c643968235045e056a017c17b04c22c1423c8475053a04c413b84d7028e065c21f826500b100ae00e824f0212001c00e80b1056606e4304805b005600bc11c801b08560be40428af308be1da41c4876e805f001c05883330e9100ae003805b003a02c40dc8bbb001e08d4398874d0eaa0e140ed874a804708045b68023000e02c40dd838703621cfa013c2550e1500860038306803b002c1528007000a09643d2801d00b600d43d380b100561d8c22f8bad00421864390857b04aa009c382402b800e001412c87a5016200ac12a87050f3a186c054822f14fa10bc3a7402b8056001412c80350f4e1c8400782b30e7218240ed85708043007402d8005006a08943d3401d84e609840bd802b000a1e740078739003a00d43d3800d0002137c3d28357004200dc3b1802f04aa16fc30d402f800e001401a87a701621c84084820d005d00de6118b270c421c82010c007005600140078739006a1e9c058845f00421d8a01ac0e70057001401587a70063002c12882a4805f08d43a7402b800a1e1c28f802f00ce00aa017c00500621e7409d800f0e72098412a82e70e0a00bc3b180a9000e05ec38280b1001a1e9430d81af17120fe43a7403182f600143c3826100621c8412a82730e0a016c5758619016600343d240318a3e09cc051805a804f2dbc3ce40238e061e345b7879480430ca4593401d8262032200dc26117490066005850a802b0054126823f0f4d005639082410e5d001e0058285003a0004003801503a6142200bc07b0155001600281a10426091400d800504e60002002c005002e0064122800b0496069c1138062803309cc0134017834e005c57b81a1048a00145518014802f002c1228005002e104402281a117e1005e1228014800b005c002800b048a089c0d38020800b001426f800b027a05cc0f84017801609140d38017044e0184010401784e60016122800b054a068400c8005002e00740f74005834e08a400240178452068400c800b048a069c011803500b60ecc0188969002e00da018c031008100d60d380428063005c02d402383420064005824504950066011800b048a00641298410803305ec005824502c600d400682c5006200740738245001600642f18add1736175456d8c00806b002c122804b01aa0264114817700620064113841b027204bc5cd4031801609142088023952a069c0414007882e001a00bc0c1002d006e06b805b032a005a00ccbf904910046000800b1572087c2854007803a0a1403080188007046c2b340018022006c000800300460854005804f0522001c0188bb3002900c610b80028053096400981670075006e01180610036000a011c0110006098435c401b8002002c02740038016008c09880010036047c008802905760ad40bd8349051a001c0018c3e80530044011801b0002002c01f811e8047002c000801b023e004435c401b80220004005828f00922b9c0ea80610bb205ec08282df001a183418a40118002002c14d801104320854014800d0062006c1478175009201740ea8309004602d41428013017e0a540c7831080470d24005820f015d006e00d800b00520004018829b0022086c0118131046a08ec08484e905ea0d2417e8025826209e413d85d3087e01e41614023801603a408f401b801600a4000811f0022085410c8023155a280401d801b017e0a1401a401b8016047c1fb829b001a006c4b181910621008e00580290002047c018829b002208640988bdf06922abc1948c5500460c2c24780b0804704c4005802900020a6c018834906520bf40088219023e2f7c557830b07ee086c01d82bb004a159c0118c5500720664058814f0bad00e6115893280630a6c014800d0022085410c800100160d1c1a0823b09d213cc24680310072043c01e8111007500f61a3813b00160a6c1a0823b050a00340b3403980a20a3c0ba805d03aa2b8412a812705820242018c29b068e002c0148341047600c409d801280630a6c1a3800b00520d0411d848d00a2011c27984e900220004018829500b900c6005810f00622aa40bf4031868e04ea015c7750e421e9c07d879c8053085c10182c900290046014821700520a1412280010056003c14d800b0262018408f809d04f604ec13c82ff05fa0ca41908031002200942008073006604241378b6715b5004614e8131023e0b6401c85e50022315401180b10e62062c2eb403980660ba2018c0f5031100ae0308029050a004c12c80010076002c08f8aa9017e019407483228053000400582a500c201b409480148033002c135803480032c1c27d801900160a94000803480332c1c27d800b126d000602b8000802b006400a8031005205d408b82cb0092075452f896b140a0adc2cb85f114c60fa4244808a80530054018802b00520a42015c015022e092a00cc015022e00c40308179049600c40148291002b00c401c803100c200540bc803d002e092c0308179080a01242f181d5020a04cc00c80ab01be03ca00ac03100c200f4024805d1616075401580af03fe) (q (ReplayFast.packedGroup 5 0x1c8400a810916ba09642c28a6f046a12d2005c273000e0014006800b0f3a00240018217024202ac05f800f157a00b41948c54801709cc0038009015602c4002800d000609643d2842d0016085c09080130076011401681d512c1002e0bd80070012000c10b8121041e02c4139832d017e004c1a484e705a2291a001c005001a1e7400187050386041c00e4003800e00240558005001a1e7405880ed0152007c3d281550466041c004800b01560394031801113450006006800b000a1e9c073809d04a21e1c02d8003003600640e1825501ae0c641678001138e07f433b401b846e000a00cc007000a00343828009015602c43d2842d0f3a00641af877480330014006879d0e0a1e9404e805b01ce1e1c00c872106ea088a00cc00d000a039c04e805b04a22d6c0388263098200640fc808c8007001c0028002801b001c00d80b106a208dc006401b801a055400480ab00160964167805501ca28f2006c24f004201f4003800d003602c400480ab0392184c2af80210e4e1c2c11f8ca304621dea010c00d004e001c05880090156006c0e486110aba00340768c05004208bc1c64021800e02c400480ab00360724309855f03722e840dd81b50e961dcc39a81b10ebd006e3e2800d800e02c400480ab00362db42c08613039215ec2da81b9174206ec006875a8037006c00380b1001202ac38981c90c26157c0dd81b9174206d437d86fd0e0606c437f401b84aa008401180070162002405581c90c26157c0dc8ba103761c6400d832e8047001c0588009015607243048a6b18c6116400e402184aa1cb400e8459000e02c41c281b90f0608bc3ad401d800e002c00480ab017e039400e81c5066100760038009002200b411a802880371c5c0d8871e801f03940e282ef146100360a2879503621d12004c031001200741278067000e003c004801d001a02c40dc801d04821c643a582b319b5003e004801d049e0702004c17b001200741278131053a098413982e706920bf417f8025000e159a006c00f003a003400482550f8e1c545b685dd0af616fc2da85c2801f05ec006800b003a08cc178800104aa1e140318205040e266a006c00f0f8e0034303801c801b08e43ed801d019e08bc3c2400980b600243e382fb001a1cbc00780210e2a08e400d87db085605ac3048388804300243e3801d049e016c006807c801f001c00e80b103721d72006c17b04c2095438a80c504be041402c806b08562d5400687da8013001c0bd800b054a098402d801d016209041b9802104aa00240da800f012e2c1422e852317ce18642bd81b90dfa0964011400f800e0db40584009800e008412a800f003a) (ReplayFast.packedGroup 1 0x1c0018005001a002405580b10002095438282590f4a10b400f8b55014e19dc00b4001800a0024005805b0006000428f800d0156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18294 : (runProg 6 (evenMask 217) (s18294,get4 s18294 0) p18294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h64 h72 h76 h80 h94 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s18294 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5163,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u12 Z1419 12),(R Z7546 u44 44),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2616 113),Z3854⟩,⟨⟨(R Z297 u72 72),Z5573,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1830,Z2841,Z4231⟩,⟨⟨(R u80 Z806 80),(R Z6799 u44 44),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u109 Z2128 109),(R u124 Z3099 124),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1039,(R Z7187 u64 64),Z1039,Z1039⟩,(R u109 (R u103 Z2419 103) 109),Z3458,(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1475 29),(R Z7690 u44 44),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2682 49),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R u65 Z447 65),(R Z5656 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u109 Z1906 109),(R Z2889 u88 88),Z4366⟩,⟨⟨Z908,Z6842,Z908,Z908⟩,(R u99 Z2220 99),(R Z3234 u64 64),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z1193,Z7249,Z1193,Z1193⟩,(R u80 Z2476 80),Z3545,(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5308,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1557 29),(R Z7762 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2771,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u12 Z519 12),(R Z5737 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1973,(R u124 Z2987 124),(R Z4487 u106 106)⟩,⟨⟨Z989,Z6884,Z989,Z989⟩,(R u109 Z2315 109),Z3300,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z1307,Z7322,Z1307,Z1307⟩,(R u113 Z2519 113),Z3677,(R (R (R Z4884 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5462,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1723,(R (R Z7826 u44 44) u64 64),Z1723,Z1723⟩,Z2802,Z4139⟩,⟨⟨(R u12 Z573 12),Z6721,(R u12 Z573 12),(R u12 Z573 12)⟩,Z2044,Z3044,(R Z4666 u106 106)⟩,⟨⟨Z1005,(R Z6994 u44 44),Z1005,Z1005⟩,(R u109 Z2357 109),Z3341,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z1383,Z7383,Z1383,Z1383⟩,(R u113 Z2555 113),Z3759,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5177 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u12 Z1427 12),(R Z7556 u64 64),(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R Z2652 u60 60),Z3873⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5598,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u99 Z1845 99),(R u24 Z2847 24),Z4251⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6808,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,(R Z2158 u44 44),(R u124 Z3103 124),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u24 Z1099 24),Z7209,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u109 (R u103 Z2423 103) 109),Z3465,(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5257,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z7706,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R (R Z2731 u85 85) u125 125),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u12 Z472 12),Z5671,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1931,(R u49 Z2895 49),Z4426⟩,⟨⟨Z931,(R Z6847 u64 64),Z931,Z931⟩,(R u99 Z2230 99),(R (R Z3260 u95 95) u125 125),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R (R Z1199 u88 88) u95 95),Z7253,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u80 Z2481 80),Z3572,(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5345 u106 106),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u29 Z1567 29),(R Z7800 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2775,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z550,(R Z5796 u106 106),Z550,Z550⟩,(R u103 (R u99 Z2008 99) 103),Z3016,(R Z4526 u106 106)⟩,⟨⟨Z993,Z6907,Z993,Z993⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R u124 Z3307 124),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R Z1328 u30 30),(R Z7352 u64 64),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u49 Z2526 49),Z3715,(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5480,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z7839 u64 64),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u103 Z2819 103),(R Z4162 u106 106)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6754,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u103 Z2059 103),(R u124 Z3085 124),Z4687⟩,⟨⟨Z1009,(R Z7017 u44 44),Z1009,Z1009⟩,(R u109 Z2364 109),Z3382,(R (R (R Z4819 u8 8) u72 72) u106 106)⟩,⟨⟨Z1395,(R Z7494 u44 44),Z1395,Z1395⟩,(R u49 Z2576 49),Z3767,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5215 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u124 Z1443 124),(R Z7605 u44 44),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u124 Z2668 124),Z3878⟩,⟨⟨Z343,Z5616,Z343,Z343⟩,(R u99 Z1851 99),(R u24 Z2859 24),Z4306⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6817 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2189,Z3158,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z1114,Z7219,Z1114,Z1114⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3491,(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R Z7741 u44 44),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,Z2750,(R (R Z3997 u8 8) u72 72)⟩,⟨⟨Z491,Z5701,Z491,Z491⟩,Z1943,(R (R Z2942 u89 89) u125 125),Z4447⟩,⟨⟨Z936,(R Z6862 u64 64),Z936,Z936⟩,(R u124 Z2285 124),Z3292,(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u24 Z1206 24),Z7267,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u113 Z2506 113),Z3613,(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5388,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z7804,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,Z2781,(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z557,Z5816,Z557,Z557⟩,(R u103 (R u99 Z2015 99) 103),(R u124 Z3026 124),Z4535⟩,⟨⟨Z997,Z6912,Z997,Z997⟩,(R u45 Z2332 45),Z3314,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R Z1357 u89 89),Z7360,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u49 Z2531 49),Z3722,(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5520,(R Z270 u8 8),(R Z270 u8 8)⟩,(R (R Z1763 u97 97) u106 106),(R u103 Z2823 103),Z4182⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6768,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z2067,(R u124 Z3089 124),Z4714⟩,⟨⟨Z1024,Z7047,Z1024,Z1024⟩,(R u45 Z2386 45),Z3427,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R (R Z1408 u89 89) u95 95),Z7516,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u49 Z2590 49),Z3794,Z5129⟩⟩⟩,⟨⟨⟨⟨Z35,Z5233,Z35,Z35⟩,⟨(R u124 Z1454 124),(R Z7614 u44 44),(R u124 Z1454 124),(R u124 Z1454 124)⟩,Z2673,Z3882⟩,⟨⟨(R Z347 u72 72),Z5623,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1859,Z2878,Z4326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6833,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z2214 u35 35) u44 44),Z3195,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z1148,Z7240,Z1148,Z1148⟩,(R u80 Z2468 80),Z3498,(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,Z5281,Z87,Z87⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z7749 u44 44),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,Z2762,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5721,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1967,(R Z2970 u60 60),Z4466⟩,⟨⟨Z967,Z6869,Z967,Z967⟩,(R u45 Z2302 45),(R u124 Z3296 124),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u24 Z1216 24),(R (R Z7277 u44 44) u64 64),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u113 Z2511 113),Z3618,(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5442,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7814 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2785,Z4123⟩,⟨⟨(R Z562 u76 76),(R Z6229 u64 64),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u103 Z2027 103),(R u124 Z3031 124),(R Z4594 u106 106)⟩,⟨⟨(R u24 Z1001 24),Z6951,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u45 Z2336 45),Z3331,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z1370,Z7372,Z1370,Z1370⟩,(R u113 Z2551 113),Z3737,(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨Z292,Z5533,Z292,Z292⟩,(R u103 (R u99 Z1808 99) 103),(R u103 Z2832 103),Z4206⟩,⟨⟨(R Z747 u16 16),Z6773,(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z2082 u72 72),(R u124 Z3095 124),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1035,(R Z7169 u64 64),Z1035,Z1035⟩,(R u109 Z2409 109),Z3451,(R (R Z4829 u8 8) u72 72)⟩,⟨⟨Z1413,Z7540,Z1413,Z1413⟩,(R u113 Z2612 113),Z3823,Z5147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5164,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u12 Z1421 12),(R Z7547 u44 44),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u113 (R u99 Z2617 99) 113),Z3861⟩,⟨⟨(R Z299 u72 72),Z5575,(R Z299 u72 72),(R Z299 u72 72)⟩,Z1831,Z2843,Z4235⟩,⟨⟨(R u80 Z807 80),Z6800,(R u80 Z807 80),(R u80 Z807 80)⟩,(R (R Z2133 u97 97) u106 106),(R u124 Z3100 124),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z1040 u88 88),Z7205,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2420 109),Z3460,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5249,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1476 29),Z7691,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2708 113),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5661,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,(R u109 (R u103 Z1911 103) 109),(R Z2890 u88 88),Z4414⟩,⟨⟨Z920,Z6843,Z920,Z920⟩,(R u99 Z2223 99),(R Z3235 u64 64),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R Z7250 u44 44),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u80 Z2477 80),Z3546,(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5316,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1564 29),(R Z7797 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2772,(R (R Z4015 u8 8) u72 72)⟩,⟨⟨(R u12 Z522 12),Z5742,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1974,(R Z2997 u106 106),Z4506⟩,⟨⟨(R u24 Z990 24),Z6903,(R u24 Z990 24),(R u24 Z990 24)⟩,(R u109 Z2318 109),(R u124 Z3301 124),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z1322,Z7343,Z1322,Z1322⟩,(R u113 (R Z2521 u97 97) 113),Z3707,(R (R (R Z4885 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z5474 u106 106),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1737,(R (R Z7829 u44 44) u64 64),Z1737,Z1737⟩,Z2805,Z4142⟩,⟨⟨(R u12 Z579 12),(R Z6724 u44 44),(R u12 Z579 12),(R u12 Z579 12)⟩,Z2047,Z3051,(R Z4671 u106 106)⟩,⟨⟨(R u24 Z1006 24),(R Z7009 u44 44),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u109 Z2358 109),Z3351,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1384,(R Z7387 u64 64),Z1384,Z1384⟩,(R u113 Z2556 113),Z3762,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5208,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u12 Z1430 12),Z7578,(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u124 Z2659 124),Z3874⟩,⟨⟨Z340,Z5599,Z340,Z340⟩,(R u99 Z1846 99),(R u24 Z2850 24),Z4254⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6810,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,(R Z2159 u44 44),(R u124 Z3104 124),(R (R (R Z4761 u8 8) u72 72) u106 106)⟩,⟨⟨(R u24 Z1107 24),Z7212,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u109 Z2424 109),Z3467,(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5259,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 (R u93 Z1529 93) 94),(R Z7711 u64 64),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,Z2734,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u12 Z475 12),Z5674,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1936,(R u113 Z2921 113),Z4427⟩,⟨⟨Z932,(R Z6856 u44 44),Z932,Z932⟩,(R u99 Z2235 99),(R (R Z3261 u95 95) u125 125),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u24 Z1202 24),(R Z7256 u64 64),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2482,Z3575,(R (R (R Z4861 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5348,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1568 29),(R Z7801 u44 44),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2776,(R (R Z4027 u8 8) u72 72)⟩,⟨⟨Z551,(R Z5800 u106 106),Z551,Z551⟩,(R u103 (R u99 Z2009 99) 103),Z3017,(R Z4527 u106 106)⟩,⟨⟨(R u24 Z994 24),Z6909,(R u24 Z994 24),(R u24 Z994 24)⟩,Z2329,(R u124 Z3308 124),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R Z1330 u30 30),Z7354,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2527 49),Z3716,(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5495,Z247,Z247⟩,(R (R Z1760 u97 97) u106 106),Z2820,(R Z4163 u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6756,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u103 Z2061 103),(R u124 Z3086 124),Z4691⟩,⟨⟨Z1017,(R (R Z7021 u44 44) u64 64),Z1017,Z1017⟩,Z2382,Z3384,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨Z1396,Z7495,Z1396,Z1396⟩,(R u49 Z2577 49),Z3771,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5218,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u124 Z1446 124),Z7606,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u124 Z2669 124),Z3879⟩,⟨⟨(R u103 Z344 103),(R Z5618 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u99 Z1852 99),Z2867,Z4310⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6829,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z2210 u35 35) u44 44),(R (R Z3181 u30 30) u64 64),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u94 Z1139 94),(R Z7220 u44 44),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R (R Z2459 u16 16) u64 64),Z3493,(R (R Z4845 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5275,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z7743,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,Z2754,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R Z506 u76 76),Z5716,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1945,Z2946,Z4451⟩,⟨⟨Z958,(R Z6863 u44 44),Z958,Z958⟩,(R (R Z2290 u76 76) u106 106),Z3293,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u24 Z1208 24),(R Z7271 u64 64),(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u113 Z2507 113),Z3614,(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5425,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z7807 u64 64),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,Z2782,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R Z559 u76 76),Z5858,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u103 (R u99 Z2016 99) 103),(R u124 Z3028 124),Z4546⟩,⟨⟨Z998,(R Z6916 u64 64),Z998,Z998⟩,(R u45 Z2333 45),Z3317,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z1360,(R Z7361 u64 64),Z1360,Z1360⟩,(R u49 Z2532 49),Z3724,(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨Z282,Z5521,Z282,Z282⟩,(R u103 (R u99 Z1796 99) 103),(R u103 Z2827 103),Z4187⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z6769,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z2068,(R u124 Z3091 124),Z4718⟩,⟨⟨Z1025,Z7087,Z1025,Z1025⟩,(R u45 Z2394 45),Z3432,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R (R Z1409 u89 89) u95 95),(R Z7521 u64 64),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u113 Z2602 113),Z3800,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5237,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u124 Z1457 124),(R Z7622 u64 64),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u124 Z2674 124),Z3883⟩,⟨⟨(R u1 Z408 1),Z5624,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1870,Z2883,Z4333⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6838 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2215 u35 35),(R u94 Z3202 94),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u24 Z1154 24),(R Z7241 u44 44),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u80 Z2471 80),Z3501,(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5283,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1554 29),(R Z7751 u44 44),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2763,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5723,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1969,(R u124 Z2973 124),Z4467⟩,⟨⟨Z985,Z6871,Z985,Z985⟩,(R u45 Z2312 45),(R u124 Z3297 124),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R u24 Z1219 24),Z7278,(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R u113 Z2512 113),Z3619,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5445,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7818 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2786,Z4126⟩,⟨⟨(R Z563 u76 76),(R Z6231 u64 64),(R Z563 u76 76),(R Z563 u76 76)⟩,Z2030,(R u124 Z3032 124),Z4618⟩,⟨⟨(R u24 Z1002 24),(R Z6952 u44 44),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u45 Z2337 45),Z3333,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1376,(R Z7376 u64 64),Z1376,Z1376⟩,(R u113 Z2552 113),Z3741,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨Z293,Z5541,Z293,Z293⟩,(R u103 (R u99 Z1809 99) 103),(R u103 Z2833 103),Z4207⟩,⟨⟨(R Z748 u16 16),Z6793,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u45 Z2084 45),(R u124 Z3096 124),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R Z1036 u88 88),Z7180,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 (R u103 Z2410 103) 109),Z3452,(R (R (R Z4831 u8 8) u72 72) u106 106)⟩,⟨⟨Z1414,Z7542,Z1414,Z1414⟩,(R u113 (R u99 Z2613 99) 113),Z3845,(R Z5158 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5174 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1424,(R (R Z7551 u44 44) u64 64),Z1424,Z1424⟩,Z2628,Z3866⟩,⟨⟨Z300,Z5586,Z300,Z300⟩,Z1834,(R u24 Z2844 24),Z4238⟩,⟨⟨(R u80 Z813 80),(R Z6805 u64 64),(R u80 Z813 80),(R u80 Z813 80)⟩,Z2156,(R u124 Z3101 124),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1095,Z7207,Z1095,Z1095⟩,(R u109 Z2421 109),Z3462,(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z7696 u64 64),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u113 Z2713 113),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z459,Z5662,Z459,Z459⟩,(R u109 (R u103 Z1912 103) 109),(R Z2891 u88 88),Z4415⟩,⟨⟨Z921,Z6844,Z921,Z921⟩,(R u99 Z2224 99),Z3237,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),Z7251,(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R u80 Z2479 80),Z3547,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5318,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1565 29),(R Z7798 u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2773,(R (R (R Z4022 u8 8) u72 72) u106 106)⟩,⟨⟨Z531,Z5752,Z531,Z531⟩,Z1976,Z2999,Z4507⟩,⟨⟨Z991,Z6904,Z991,Z991⟩,(R u109 Z2319 109),(R u124 Z3302 124),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1323,Z7345,Z1323,Z1323⟩,Z2522,Z3708,(R (R (R Z4887 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5477,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1750,Z7833,Z1750,Z1750⟩,(R u103 Z2816 103),Z4143⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6738,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,(R u103 Z2057 103),(R u124 Z3081 124),Z4675⟩,⟨⟨(R u24 Z1007 24),Z7011,(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u109 Z2359 109),Z3352,(R (R Z4816 u8 8) u72 72)⟩,⟨⟨Z1385,Z7490,Z1385,Z1385⟩,(R u113 Z2557 113),Z3763,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5210,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1440,Z7582,Z1440,Z1440⟩,(R u124 Z2663 124),Z3875⟩,⟨⟨(R u103 Z341 103),(R Z5601 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u99 Z1847 99),(R u24 Z2853 24),Z4262⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z6811 u44 44),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,(R Z2160 u44 44),(R u45 (R u29 Z3115 29) 45),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u24 Z1108 24),Z7216,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2435,Z3488,(R (R (R Z4842 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5270 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R (R Z7717 u44 44) u64 64),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,Z2748,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z478,Z5678,Z478,Z478⟩,Z1937,(R u113 Z2927 113),Z4433⟩,⟨⟨Z933,Z6857,Z933,Z933⟩,Z2238,(R (R Z3263 u95 95) u125 125),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u24 Z1203 24),(R Z7265 u44 44),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u49 Z2495 49),Z3578,(R (R Z4863 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5350,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u29 Z1569 29),(R (R Z7802 u44 44) u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2777,(R (R Z4031 u8 8) u72 72)⟩,⟨⟨Z555,Z5805,Z555,Z555⟩,(R u103 (R u99 Z2010 99) 103),Z3018,Z4530⟩,⟨⟨(R u24 Z995 24),(R Z6910 u44 44),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u45 Z2330 45),(R u124 Z3309 124),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u94 Z1351 94),Z7356,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u49 Z2529 49),Z3718,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨Z256,Z5497,Z256,Z256⟩,(R Z1761 u97 97),(R u103 Z2821 103),Z4167⟩,⟨⟨Z671,(R Z6757 u44 44),Z671,Z671⟩,(R u103 Z2062 103),(R u124 Z3087 124),Z4703⟩,⟨⟨Z1019,Z7043,Z1019,Z1019⟩,(R u45 Z2383 45),Z3385,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z1406,(R Z7500 u64 64),Z1406,Z1406⟩,(R u49 Z2579 49),Z3774,Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u124 Z1448 124),(R Z7611 u64 64),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u124 Z2671 124),Z3880⟩,⟨⟨(R u103 Z345 103),Z5619,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u99 Z1853 99),Z2868,Z4318⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6831,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R Z2211 u35 35) u44 44),(R (R Z3182 u30 30) u64 64),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1140,Z7224,Z1140,Z1140⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3495,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5278 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R Z7747 u64 64),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,Z2755,(R (R Z3999 u8 8) u72 72)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5718 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1956,Z2952,Z4462⟩,⟨⟨Z959,(R Z6864 u44 44),Z959,Z959⟩,(R u45 Z2297 45),Z3294,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R u24 Z1210 24),(R Z7272 u44 44),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u113 Z2508 113),Z3615,(R (R (R Z4869 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨Z141,Z5434,Z141,Z141⟩,⟨(R u94 (R u80 Z1648 80) 94),Z7808,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,Z2783,(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R Z560 u76 76),Z5989,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u103 (R u99 Z2021 99) 103),(R u124 Z3029 124),Z4547⟩,⟨⟨Z999,Z6924,Z999,Z999⟩,(R u45 Z2334 45),Z3321,(R (R (R Z4806 u8 8) u72 72) u106 106)⟩,⟨⟨Z1368,(R Z7370 u44 44),Z1368,Z1368⟩,(R u113 Z2549 113),Z3733,(R (R Z4897 u8 8) u72 72)⟩⟩,⟨⟨⟨Z283,Z5530,Z283,Z283⟩,(R u103 (R u99 Z1797 99) 103),(R u103 Z2829 103),Z4194⟩,⟨⟨(R u80 Z708 80),Z6771,(R u80 Z708 80),(R u80 Z708 80)⟩,Z2070,(R u124 Z3092 124),Z4719⟩,⟨⟨Z1029,(R Z7106 u64 64),Z1029,Z1029⟩,(R u45 Z2395 45),Z3433,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R Z1410 u89 89),Z7523,(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 (R u99 Z2604 99) 113),Z3811,(R Z5141 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5238,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1460 u76 76),(R Z7629 u64 64),(R Z1460 u76 76),(R Z1460 u76 76)⟩,Z2677,Z3885⟩,⟨⟨(R u65 Z434 65),Z5653,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u109 (R u103 Z1899 103) 109),Z2887,(R Z4342 u106 106)⟩,⟨⟨Z906,Z6840,Z906,Z906⟩,(R u99 Z2217 99),(R Z3205 u125 125),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u24 Z1155 24),Z7242,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2472,Z3503,(R (R (R Z4852 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5294 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1555 29),(R (R Z7753 u44 44) u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2764,(R (R Z4011 u8 8) u72 72)⟩,⟨⟨Z512,Z5724,Z512,Z512⟩,Z1971,(R u124 Z2976 124),Z4470⟩,⟨⟨Z986,(R Z6873 u64 64),Z986,Z986⟩,(R u109 Z2313 109),Z3298,(R (R Z4790 u8 8) u72 72)⟩,⟨⟨(R u24 (R Z1224 u8 8) 24),Z7290,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,(R u113 Z2514 113),Z3620,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5455,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7820 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2787,Z4130⟩,⟨⟨(R u12 Z567 12),(R Z6541 u44 44),(R u12 Z567 12),(R u12 Z567 12)⟩,Z2041,(R u124 Z3034 124),(R Z4651 u106 106)⟩,⟨⟨Z1003,(R Z6958 u64 64),Z1003,Z1003⟩,(R u45 Z2338 45),Z3337,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z1380,(R Z7377 u44 44),Z1380,Z1380⟩,(R u113 Z2553 113),Z3756,Z5064⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5557,(R Z294 u72 72),(R Z294 u72 72)⟩,(R u99 (R Z1815 u97 97) 99),Z2835,(R Z4227 u106 106)⟩,⟨⟨(R u80 Z755 80),Z6795,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u109 Z2121 109),(R u124 Z3097 124),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R Z1037 u88 88),(R Z7181 u44 44),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2411 109),Z3454,(R (R Z4832 u8 8) u72 72)⟩,⟨⟨(R u12 Z1416 12),Z7544,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2614 113),Z3847,Z5159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5176 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u12 Z1425 12),Z7553,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R Z2650 u60 60),Z3868⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5589,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,Z1837,Z2846,Z4250⟩,⟨⟨(R u80 Z819 80),Z6807,(R u80 Z819 80),(R u80 Z819 80)⟩,(R Z2157 u44 44),(R u124 Z3102 124),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u24 Z1096 24),(R Z7208 u44 44),(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u109 (R u103 Z2422 103) 109),Z3463,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5256,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z7705 u44 44),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2719 113),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u12 Z471 12),Z5667,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1924,(R Z2892 u88 88),Z4422⟩,⟨⟨Z930,Z6845,Z930,Z930⟩,(R u99 Z2229 99),(R Z3258 u125 125),(R (R (R Z4777 u8 8) u72 72) u106 106)⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z7252,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R u80 Z2480 80),Z3566,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5325,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1566 29),(R Z7799 u44 44),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2774,(R (R (R Z4023 u8 8) u72 72) u106 106)⟩,⟨⟨Z538,Z5782,Z538,Z538⟩,(R u103 (R u99 Z2004 99) 103),Z3011,Z4511⟩,⟨⟨Z992,Z6906,Z992,Z992⟩,(R u109 Z2322 109),(R u124 Z3303 124),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z1327,(R Z7346 u44 44),Z1327,Z1327⟩,(R u49 Z2525 49),Z3710,(R (R (R Z4888 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5479,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1751,(R Z7836 u64 64),Z1751,Z1751⟩,Z2817,Z4146⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6753,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,(R u103 Z2058 103),(R u124 Z3083 124),Z4678⟩,⟨⟨(R u24 Z1008 24),(R Z7015 u64 64),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u109 Z2363 109),Z3375,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z1394,Z7493,Z1394,Z1394⟩,(R u113 Z2558 113),Z3764,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5213,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1441,(R Z7587 u64 64),Z1441,Z1441⟩,(R u124 Z2665 124),Z3876⟩,⟨⟨(R u103 Z342 103),Z5612,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u99 Z1848 99),(R u24 Z2856 24),Z4278⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6812,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R Z2162 u44 44),(R u45 (R u29 Z3121 29) 45),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u24 Z1111 24),Z7217,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R Z2457 u16 16) u44 44),Z3489,(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5271,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R Z7722 u64 64),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,Z2749,(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z484,Z5679,Z484,Z484⟩,Z1940,(R u113 Z2933 113),Z4446⟩,⟨⟨Z934,Z6860,Z934,Z934⟩,(R u124 Z2274 124),(R u124 Z3291 124),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u24 Z1205 24),Z7266,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u49 Z2505 49),Z3589,(R (R Z4864 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5351,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1606,Z7803,Z1606,Z1606⟩,Z2779,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z556,Z5806,Z556,Z556⟩,(R u103 Z2013 103),(R Z3023 u60 60),Z4531⟩,⟨⟨(R u24 Z996 24),Z6911,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u45 Z2331 45),Z3310,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1353,Z7358,Z1353,Z1353⟩,(R u49 Z2530 49),Z3719,(R (R Z4893 u8 8) u72 72)⟩⟩,⟨⟨⟨Z267,(R Z5514 u106 106),Z267,Z267⟩,(R (R Z1762 u97 97) u106 106),Z2822,Z4171⟩,⟨⟨(R Z693 u16 16),Z6758,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u103 Z2064 103),(R u124 Z3088 124),Z4707⟩,⟨⟨Z1023,Z7045,Z1023,Z1023⟩,(R u45 Z2385 45),Z3417,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R (R Z1407 u89 89) u95 95),Z7514,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u49 Z2588 49),Z3793,Z5127⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5221,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u124 Z1452 124),(R Z7612 u44 44),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u124 Z2672 124),Z3881⟩,⟨⟨(R u103 Z346 103),Z5621,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u99 Z1854 99),Z2877,Z4322⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6832 u44 44),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2212 u44 44),(R Z3183 u30 30),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z7238,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3496,(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5279,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z7748 u44 44),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,Z2757,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5719,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1962,Z2965,Z4463⟩,⟨⟨Z960,(R (R Z6868 u44 44) u64 64),Z960,Z960⟩,(R u45 Z2298 45),(R u124 Z3295 124),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u24 Z1212 24),(R Z7273 u44 44),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u113 Z2510 113),Z3616,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5436 u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u80 Z1651 80),(R Z7811 u64 64),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2784,(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R Z561 u76 76),(R Z6001 u44 44),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u103 (R u99 Z2022 99) 103),(R u124 Z3030 124),Z4551⟩,⟨⟨(R u24 Z1000 24),(R Z6925 u44 44),(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u45 Z2335 45),Z3328,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z1369,Z7371,Z1369,Z1369⟩,(R u113 Z2550 113),Z3735,(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨Z291,Z5531,Z291,Z291⟩,(R u103 (R u99 Z1798 99) 103),(R u103 Z2830 103),Z4203⟩,⟨⟨Z724,(R Z6772 u44 44),Z724,Z724⟩,Z2073,(R u124 Z3094 124),Z4731⟩,⟨⟨Z1031,(R Z7145 u44 44),Z1031,Z1031⟩,(R u45 Z2398 45),Z3434,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R (R Z1412 u89 89) u95 95),(R Z7539 u44 44),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R u113 Z2605 113),Z3813,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5247,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1473 29),Z7689,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2681,Z3886⟩,⟨⟨(R u65 Z441 65),Z5654,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u109 Z1905 109),(R Z2888 u88 88),Z4362⟩,⟨⟨Z907,(R Z6841 u44 44),Z907,Z907⟩,Z2219,Z3211,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u24 Z1158 24),Z7245,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u80 Z2474 80),Z3506,(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5296 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1556 29),(R Z7758 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2770,(R (R Z4013 u8 8) u72 72)⟩,⟨⟨(R u12 Z518 12),(R Z5736 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,Z1972,(R u124 Z2983 124),Z4471⟩,⟨⟨Z988,(R Z6877 u64 64),Z988,Z988⟩,(R u109 Z2314 109),Z3299,(R (R (R Z4792 u8 8) u72 72) u106 106)⟩,⟨⟨(R u29 Z1255 29),Z7312,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2515 113),Z3639,(R (R (R Z4883 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5457 u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1712,(R (R Z7822 u44 44) u64 64),Z1712,Z1712⟩,Z2796,Z4138⟩,⟨⟨(R u12 Z568 12),Z6714,(R u12 Z568 12),(R u12 Z568 12)⟩,Z2042,(R u124 Z3035 124),(R Z4658 u106 106)⟩,⟨⟨Z1004,(R Z6991 u64 64),Z1004,Z1004⟩,(R u45 Z2339 45),Z3339,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z1381,(R (R Z7382 u44 44) u64 64),Z1381,Z1381⟩,(R u113 Z2554 113),Z3758,Z5075⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5570 u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1818,Z2840,Z4230⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z6798,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,(R u109 Z2122 109),(R u124 Z3098 124),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R Z1038 u88 88),Z7185,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2412 109),Z3456,(R (R Z4833 u8 8) u72 72)⟩,⟨⟨Z1418,(R Z7545 u64 64),Z1418,Z1418⟩,(R u113 (R u99 Z2615 99) 113),Z3852,Z5161⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18294 ok18294)
