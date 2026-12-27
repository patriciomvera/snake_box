import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s23962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100061195821110) (lf 57349) (lf 57349)) (node (lf 11142112669538808283150) (lf 1144008871808434220) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103367511432038389123694614) (lf 138001058758712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14093884496544365527102)) (node (node (lf 42333143932939) (lf 138549404860528) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730988573316399126) (lf 98961684234292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852564517) (lf 96766150770696) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 100065692762246) (lf 105557948629008) (lf 100065692762246) (lf 100065692762246)) (node (lf 8389140541) (lf 1116998268757901376) (lf 8389140541) (lf 8389140541)) (node (lf 138554371817700) (lf 828759098391986196) (lf 138554371817700) (lf 138554371817700)) (lf 3285391)) (node (node (lf 10847144912192639614982) (lf 864776895194464284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736550504451858498) (lf 1130512367248523272) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 113039213249465437307715638) (lf 127555160834136) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 864780749122306076))) (node (node (node (lf 7158066364012550996100) (lf 105564055928896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953460911) (lf 7896017207143898185774) (lf 12953460911) (lf 12953460911)) (node (lf 5973385289) (lf 12349300792) (lf 5973385289) (lf 5973385289)) (lf 3514795)) (node (node (lf 1140973579) (lf 85767007469584) (lf 1140973579) (lf 1140973579)) (node (lf 1515577) (lf 1116991671688364084) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 1098953083654438920) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 1261056275651919880) (lf 7516815376) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980091037) (lf 138546787287112) (lf 16980091037) (lf 16980091037)) (node (lf 17114718439) (lf 7305658333195195957270) (lf 17114718439) (lf 17114718439)) (lf 3473785)) (node (node (lf 15637733513) (lf 85769423847452) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745161) (lf 10403037198) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805189939383) (lf 9076689898154307928120) (lf 135805189939383) (lf 135805189939383)) (lf 783720904101576748))) (node (node (node (lf 11074183301) (lf 13087146056) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 963865983540854830) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820749) (lf 16845946950) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 10134659219) (lf 1116987273641295888) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1144014369366540342) (lf 16711622839) (lf 16711622839)) (node (lf 15503777959) (lf 82472767504396) (lf 15503777959) (lf 15503777959)) (lf 3490125)) (node (node (lf 846763051944411276) (lf 1135043453861691408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325175) (lf 1117010363385823308) (lf 17114325175) (lf 17114325175)) (node (lf 16577880243) (lf 9003074039953478221846) (lf 16577880243) (lf 16577880243)) (lf 3506559)) (node (node (lf 1400875) (lf 9150368781461153497132) (lf 1400875) (lf 1400875)) (node (lf 1958091) (lf 1130538756333289492) (lf 1958091) (lf 1958091)) (node (lf 13872496543863466164312) (lf 1107993268392230980) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 95668450951214))) (node (node (node (lf 10134610055) (lf 7516880963) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 9298122879135705120814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 99516339626117) (lf 98960878764048) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 9372080996614564446262) (lf 1548459) (lf 1548459)) (node (lf 16040960235) (lf 675618015336906766) (lf 16040960235) (lf 16040960235)) (lf 3539291)) (node (node (lf 1466531) (lf 783712102170083356) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1117010363386036310) (lf 581699) (lf 581699)) (node (lf 139104664461493) (lf 11140792358) (lf 139104664461493) (lf 139104664461493)) (lf 10939432976)) (node (node (lf 11068532865973856059404) (lf 864785691555921964) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933972254741) (lf 10067337238) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 1099008059235991640) (lf 2089211) (lf 2089211)) (lf 98966985867316)))) (node (node (node (node (lf 1204357) (lf 1116992774085738550) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594819598) (lf 963864885774172204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 138004279984232) (lf 135804116066455) (lf 135804116066455)) (lf 140204511772862)) (node (node (lf 42334217707533) (lf 1135043456478969976) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505339063) (lf 1144013269854912564) (lf 135802505339063) (lf 135802505339063)) (node (lf 15638241477) (lf 101164197019656) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 117659959222406) (lf 105560632983568) (lf 117659959222406) (lf 117659959222406)) (node (lf 4094009373) (lf 1144019866925006912) (lf 4094009373) (lf 4094009373)) (node (lf 1135037413930598572) (lf 1062946279015677972) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3457393)) (node (node (lf 15503646887) (lf 963856087936204828) (lf 15503646887) (lf 15503646887)) (node (lf 15503909063) (lf 1130534357481406472) (lf 15503909063) (lf 15503909063)) (node (lf 140204444672231) (lf 15570698344) (lf 140204444672231) (lf 140204444672231)) (lf 107212853280796))) (node (node (node (lf 4630585349) (lf 1144019869408149568) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 819750794525327406) (lf 3691421747) (lf 3691421747)) (node (lf 761939) (lf 138001863344196) (lf 761939) (lf 761939)) (lf 3326217)) (node (node (lf 3154239495) (lf 1116978477548142608) (lf 3154239495) (lf 3154239495)) (node (lf 4362543159) (lf 9372062981116543303732) (lf 4362543159) (lf 4362543159)) (node (lf 7986798663) (lf 127552476479496) (lf 7986798663) (lf 7986798663)) (lf 3211591)) (node (node (lf 1286299) (lf 117653516222480) (lf 1286299) (lf 1286299)) (node (lf 532543) (lf 1135024762163740744) (lf 532543) (lf 532543)) (node (lf 1144045712696983726) (lf 96767090294806) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3375485)) (node (node (lf 12416491657) (lf 9371909845535072895004) (lf 12416491657) (lf 12416491657)) (node (lf 12101532535098123517960) (lf 1130485979774369812) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9150697582724241866934) (lf 12348751928) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 94562832187427))) (node (node (node (lf 1543577607) (lf 139648916504648) (lf 1543577607) (lf 1543577607)) (node (lf 93089501971846011145191444) (lf 1144009971320029230) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241755165) (lf 1269848) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 14161436819) (lf 819750793317302288) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 1135007169977614390) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642341) (lf 11812306956) (lf 66528037642341) (lf 66528037642341)) (lf 3424597)) (node (node (lf 157236471513110) (lf 6641602571436743295004) (lf 157236471513110) (lf 157236471513110)) (node (lf 1441187619047702584) (lf 138546787516492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 68727597867093) (lf 101166076067876) (lf 68727597867093) (lf 68727597867093)) (lf 94568939094032)) (node (node (lf 90068884478223274941366282) (lf 810742496027377708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958031) (lf 138000521674774) (lf 1958031) (lf 1958031)) (node (lf 136905775554793) (lf 129755526299716) (lf 136905775554793) (lf 136905775554793)) (lf 963865983540641827))) (node (node (node (lf 1122313) (lf 138546787287107) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 9298276001523035996206) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 6789068426640514777096) (lf 1990891) (lf 1990891)) (lf 3260711)) (node (node (lf 98966046916740) (lf 98963563118608) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564843) (lf 105560633049152) (lf 1564843) (lf 1564843)) (node (lf 1941613) (lf 1098975075632054286) (lf 1941613) (lf 1941613)) (lf 3195235)) (node (node (lf 12148121765) (lf 9150368772665060474908) (lf 12148121765) (lf 12148121765)) (node (lf 1630403) (lf 9372062999808240975958) (lf 1630403) (lf 1630403)) (node (lf 1117027414004498612) (lf 891813893100847160) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 10939662352)) (node (node (lf 130304007577765) (lf 9298023798844391161900) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 1130537657895387172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14020088513050675347548) (lf 134155988795496) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 98963563118627)))) (node (node (node (node (lf 1204359) (lf 105564055601216) (lf 1204359) (lf 1204359)) (node (lf 7010555477762724118670) (lf 1116987273641852972) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135254360244374) (lf 138005219508342) (lf 135254360244374) (lf 135254360244374)) (lf 3195139)) (node (node (lf 95118293049483) (lf 1144052854756982908) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505322647) (lf 1116991671688069172) (lf 135802505322647) (lf 135802505322647)) (node (lf 15906676901) (lf 8707745983091911983112) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 3825393673) (lf 5100863504) (lf 3825393673) (lf 3825393673)) (node (lf 12953559213) (lf 5637767240) (lf 12953559213) (lf 12953559213)) (node (lf 62129856929839) (lf 882786896731209748) (lf 62129856929839) (lf 62129856929839)) (lf 3277173)) (node (node (lf 12416508069) (lf 1144000075715379228) (lf 12416508069) (lf 12416508069)) (node (lf 57729259987013) (lf 698139315498287116) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905775440055) (lf 1108019660563857524) (lf 136905775440055) (lf 136905775440055)) (lf 963856087935901724))) (node (node (node (lf 4630814725) (lf 13086851144) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 864786790799114286) (lf 12148170899) (lf 12148170899)) (node (lf 1007711) (lf 1130537660042870852) (lf 1007711) (lf 1007711)) (lf 3326223)) (node (node (lf 95667109314694) (lf 810742494416699408) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524816023605) (lf 9298023804341949300790) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577798375) (lf 135249057988616) (lf 16577798375) (lf 16577798375)) (lf 3408201)) (node (node (lf 1279055281468375052) (lf 139646433132560) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8523341879) (lf 139646433361992) (lf 8523341879) (lf 8523341879)) (node (lf 202317723713640) (lf 828744800714293270) (lf 202317723713640) (lf 202317723713640)) (lf 3473789)) (node (node (lf 15637881009) (lf 9298275991627431346204) (lf 15637881009) (lf 15637881009)) (node (lf 1663115) (lf 1130494775867523092) (lf 1663115) (lf 1663115)) (node (lf 66528440393833) (lf 130854232637496) (lf 66528440393833) (lf 66528440393833)) (lf 94568939651116))) (node (node (node (lf 2617368583) (lf 5637767235) (lf 2617368583) (lf 2617368583)) (node (lf 99517816152213) (lf 1116988373153185838) (lf 99517816152213) (lf 99517816152213)) (node (lf 1040479) (lf 15838961772) (lf 1040479) (lf 1040479)) (lf 3359007)) (node (node (lf 29139004465171) (lf 95663149137936) (lf 29139004465171) (lf 29139004465171)) (node (lf 499755) (lf 1116992771199762486) (lf 499755) (lf 499755)) (node (lf 13282196222757368004680) (lf 8707754992490189996044) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408215)) (node (node (lf 1573020) (lf 774704902915325980) (lf 1573020) (lf 1573020)) (node (lf 175926223028280) (lf 1144052852273938508) (lf 175926223028280) (lf 175926223028280)) (node (lf 112434528969722038816768052) (lf 134151425392676) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 100066497314832)) (node (node (lf 11745452171) (lf 7084369473998944649260) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 1130512368188047382) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437736) (lf 1044943972181147718) (lf 136905708437736) (lf 136905708437736)) (lf 1135002774548742190))) (node (node (node (lf 9740205138888510980100) (lf 117658683834454) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239992635415) (lf 819754095744565300) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 6789077433839769534472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375405)) (node (node (lf 188435) (lf 100060390408208) (lf 188435) (lf 188435)) (node (lf 2056371) (lf 105558754033728) (lf 2056371) (lf 2056371)) (node (lf 62129722662989) (lf 9530179598) (lf 62129722662989) (lf 62129722662989)) (lf 3342691)) (node (node (lf 15369412773) (lf 810733699934355484) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 1144052852273938544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69827109511283) (lf 891820490170613828) (lf 69827109511283) (lf 69827109511283)) (lf 138546787147792)) (node (node (lf 8707709976289488486564) (lf 94565516771372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426915254343) (lf 1130511269750145062) (lf 65426915254343) (lf 65426915254343)) (lf 114852565098911132447113276) (lf 1144013272338382900)))) (node (node (node (node (lf 1335435) (lf 105558217089088) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 9372062976718496792620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973401685) (lf 1130512370469748792) (lf 5973401685) (lf 5973401685)) (lf 3326211)) (node (node (lf 94567463469188) (lf 810733698323546128) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076653869361651925142) (lf 1116991671688134708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 8560181037701221892104) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 5972860937) (lf 138546787188752) (lf 5972860937) (lf 5972860937)) (node (lf 12685058205) (lf 138546787221576) (lf 12685058205) (lf 12685058205)) (node (lf 13503521126143666995246) (lf 8707908119275567382548) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3277175)) (node (node (lf 11879637129) (lf 1116978477548535836) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 1130533258238197772) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805995245751) (lf 9002893914660080746552) (lf 135805995245751) (lf 135805995245751)) (lf 1134996726765027356))) (node (node (node (lf 13221568645) (lf 117653516124195) (lf 13221568645) (lf 13221568645)) (node (lf 16308920467) (lf 9298023799943902789678) (lf 16308920467) (lf 16308920467)) (node (lf 2056403) (lf 138001997561926) (lf 2056403) (lf 2056403)) (lf 3490065)) (node (node (lf 149534722342920) (lf 94563100622864) (lf 149534722342920) (lf 149534722342920)) (node (lf 12416639157) (lf 963870381587365942) (lf 12416639157) (lf 12416639157)) (node (lf 16040911047) (lf 666609716570521612) (lf 16040911047) (lf 16040911047)) (lf 3375437)) (node (node (lf 10478164998020038557708) (lf 1144031961552699408) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575607) (lf 117653516222540) (lf 12953575607) (lf 12953575607)) (node (lf 16577896691) (lf 107762206408726) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 1044936280432230564) (lf 783720898263105580) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12249124496039062568972) (lf 1130511268542185492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528306077785) (lf 9002902928456405270596) (lf 66528306077785) (lf 66528306077785)) (lf 810743601377476654))) (node (node (node (lf 4765048839) (lf 136350381572172) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 95665028497454) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925349) (lf 16846323828) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 5704687637) (lf 1135002771930857488) (lf 5704687637) (lf 5704687637)) (node (lf 417835) (lf 9371909859828724056118) (lf 417835) (lf 417835)) (node (lf 16712016101) (lf 792716007318929422) (lf 16712016101) (lf 16712016101)) (lf 3359067)) (node (node (lf 417827) (lf 9150359765465805717532) (lf 417827) (lf 417827)) (node (lf 12953559217) (lf 136347495825492) (lf 12953559217) (lf 12953559217)) (node (lf 139104664576181) (lf 11812519974) (lf 139104664576181) (lf 139104664576181)) (lf 13086818320)) (node (node (lf 59926403964965) (lf 819749697698054188) (lf 59926403964965) (lf 59926403964965)) (node (lf 16309182611) (lf 1130534358420930582) (lf 16309182611) (lf 16309182611)) (node (lf 1024123) (lf 9003074066341757288518) (lf 1024123) (lf 1024123)) (lf 864790095440904244))) (node (node (node (lf 9597722763) (lf 1135024762163740739) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 864790089602433076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047258181) (lf 90169080578056) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 5838921751) (lf 100063074762768) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1135012667535753280) (lf 1548349) (lf 1548349)) (node (lf 68726792429645) (lf 792716007721582612) (lf 68726792429645) (lf 68726792429645)) (lf 3309929)) (node (node (lf 1368103) (lf 819740898920677404) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 1130494775062216712) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528440148023) (lf 13154779204) (lf 66528440148023) (lf 66528440148023)) (lf 783715955829489692)) (node (node (lf 8707709976289488437388) (lf 963864884029259820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103366625961301253300994070) (lf 1130537658029604902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1139548161054703804) (lf 100066497462326))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963870386754863158) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 94565516869676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116164807) (lf 138001864065092) (lf 135804116164807) (lf 135804116164807)) (lf 140204310388927)) (node (node (lf 42332338626565) (lf 138546787516483) (lf 42332338626565) (lf 42332338626565)) (node (lf 101717107957927) (lf 963869282075738164) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778560549) (lf 11812274184) (lf 6778560549) (lf 6778560549)) (lf 3408183)) (node (node (lf 117657878806662) (lf 105558217064464) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094074925) (lf 9298122889031309770816) (lf 4094074925) (lf 4094074925)) (node (lf 1135037413930598572) (lf 882802293920530452) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342703)) (node (node (lf 12282355879) (lf 864776895462899740) (lf 12282355879) (lf 12282355879)) (node (lf 12027736542807803314182) (lf 137997836812296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140204444672243) (lf 129754184122456) (lf 140204444672243) (lf 140204444672243)) (lf 864776894858919964))) (node (node (node (lf 1089541) (lf 1116998271643877440) (lf 1089541) (lf 1089541)) (node (lf 12953460909) (lf 810743597954924590) (lf 12953460909) (lf 12953460909)) (node (lf 8120901717) (lf 12349038648) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 1140973575) (lf 85767544340496) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558581) (lf 1135006070466281524) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986864231) (lf 1107960283043397640) (lf 7986864231) (lf 7986864231)) (lf 3293509)) (node (node (lf 1261056277933637652) (lf 136347495530512) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564735) (lf 139646433132616) (lf 1564735) (lf 1564735)) (node (lf 140203773452463) (lf 828759098526203926) (lf 140203773452463) (lf 140203773452463)) (lf 3539321)) (node (node (lf 12416589989) (lf 963856089681149980) (lf 12416589989) (lf 12416589989)) (node (lf 12101532535098123534404) (lf 16845488142) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9372063017957968363734) (lf 108863999754296) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 810742501865848876))) (node (node (node (lf 13221666949) (lf 136347495497795) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 95665028399150) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369941) (lf 138004279394392) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 12013707411) (lf 1135001672419213328) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 963870381587398710) (lf 12953526453) (lf 12953526453)) (node (lf 9076870068535266164902) (lf 90169349013516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539277)) (node (node (lf 6375530511) (lf 1144050653250650128) (lf 6375530511) (lf 6375530511)) (node (lf 17114325167) (lf 1135024762163740748) (lf 17114325167) (lf 17114325167)) (node (lf 16309182643) (lf 6789149506826970382372) (lf 16309182643) (lf 16309182643)) (lf 3539327)) (node (node (lf 3154485291) (lf 9297942734051098345516) (lf 3154485291) (lf 3154485291)) (node (lf 1663119) (lf 16845537300) (lf 1663119) (lf 1663119)) (node (lf 13872496543863466033208) (lf 13154058308) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 95668450983982))) (node (node (node (lf 11208417415) (lf 136350381572180) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 9371909855430677545006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990887) (lf 78074452492296) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 810733704834072708) (lf 98961147199504) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548443) (lf 105558217130048) (lf 1548443) (lf 1548443)) (node (lf 15906726091) (lf 82472901722126) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 1351717) (lf 783712102706954268) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1135024762163953750) (lf 614467) (lf 614467)) (node (lf 1135043461982863588) (lf 129753513033766) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 5637693456)) (node (node (lf 11068532865973856010252) (lf 864785692092792876) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327135043605) (lf 16845553686) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 15838576728) (lf 2056435) (lf 2056435)) (lf 98966985932852)))) (node (node (node (node (lf 1335429) (lf 1135007172595253302) (lf 1335429) (lf 1335429)) (node (lf 97318524510375) (lf 9150548925446248644652) (lf 97318524510375) (lf 97318524510375)) (node (lf 135254360342726) (lf 138004548419692) (lf 135254360342726) (lf 135254360342726)) (lf 140204511707326)) (node (node (lf 42333143932933) (lf 1135043453861691459) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802102669479) (lf 98961684267060) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638241445) (lf 7305793433487435923464) (lf 15638241445) (lf 15638241445)) (lf 3506491)) (node (node (lf 1543675913) (lf 1116998268757737488) (lf 1543675913) (lf 1543675913)) (node (lf 8389107757) (lf 9298276011418640646208) (lf 8389107757) (lf 8389107757)) (node (lf 138554371768492) (lf 11812372500) (lf 138554371768492) (lf 138554371768492)) (lf 3482023)) (node (node (lf 100617059360903) (lf 85769423749148) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 1130538755527983112) (lf 14430036103) (lf 14430036103)) (node (lf 140204444672215) (lf 1071986465498316908) (lf 140204444672215) (lf 140204444672215)) (lf 85767007789084))) (node (node (node (lf 1409392645) (lf 1144019866924638272) (lf 1409392645) (lf 1409392645)) (node (lf 7717953587) (lf 7896026214343152943150) (lf 7717953587) (lf 7717953587)) (node (lf 761931) (lf 1130531062973005892) (lf 761931) (lf 761931)) (lf 3178765)) (node (node (lf 9961448974183116652550) (lf 1134992876326060048) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524816023607) (lf 864791188845625398) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986798631) (lf 129751499767816) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 1269907) (lf 7516880912) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 1144031961552699464) (lf 8523358271) (lf 8523358271)) (node (lf 62129856946281) (lf 1107982275423682582) (lf 62129856946281) (lf 62129856946281)) (lf 3391869)) (node (node (lf 15637880997) (lf 1116978477548830748) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 738675560972320788) (lf 1663051) (lf 1663051)) (node (lf 9372063017957162926262) (lf 127555697705016) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 94568939356204))) (node (node (node (lf 2617319431) (lf 139646433034307) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 95663149383726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369885) (lf 2056280) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 7748434236364146507923) (lf 864786790262095888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 1144014369366573110) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66528037642313) (lf 828739303156154380) (lf 66528037642313) (lf 66528037642313)) (lf 3490133)) (node (node (lf 157236471513102) (lf 6715389547731715719196) (lf 157236471513102) (lf 157236471513102)) (node (lf 1441187619047702584) (lf 139646433361996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 68727597867061) (lf 107763145932836) (lf 68727597867061) (lf 68727597867061)) (lf 95660598910992)) (node (node (lf 11745468587) (lf 810742498443296812) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 828744803063103510) (lf 16040681671) (lf 16040681671)) (node (lf 136905775554745) (lf 130855037943876) (lf 136905775554745) (lf 136905775554745)) (lf 95668451278894))) (node (node (node (lf 1140924423) (lf 139648916504660) (lf 1140924423) (lf 1140924423)) (node (lf 31339772698647) (lf 9372062977818008420398) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925315) (lf 666607517547266056) (lf 1925315) (lf 1925315)) (lf 3309863)) (node (node (lf 810733704834072708) (lf 1135006070465789968) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 1116998268757803072) (lf 1564827) (lf 1564827)) (node (lf 68727060930667) (lf 1107982274886811662) (lf 68727060930667) (lf 68727060930667)) (lf 3228003)) (node (node (lf 11611185285) (lf 9297942725255005323292) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 9372081014206750490710) (lf 1663171) (lf 1663171)) (node (lf 1135041812513980596) (lf 101166881636408) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 7516741648)) (node (node (lf 130304007577741) (lf 9371810775139363586092) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974708232082422267924) (lf 11007123492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14020088513050675347516) (lf 130857722298476) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 98966986162228)))) (node (node (node (node (lf 1335431) (lf 105557948653632) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 1135001672419770412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108003719927611542) (lf 1441947) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3219847)) (node (node (lf 95118293049477) (lf 1144052852273938499) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 1135006070465986612) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443547845) (lf 9002893888271801679880) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 5972877321) (lf 5637734416) (lf 5972877321) (lf 5972877321)) (node (lf 12953559197) (lf 117653516157000) (lf 12953559197) (lf 12953559197)) (node (lf 69826572574823) (lf 107762072190996) (lf 69826572574823) (lf 69826572574823)) (lf 3342709)) (node (node (lf 11208532105) (lf 85767544733724) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 1130485979237498892) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905775308983) (lf 16376004724) (lf 136905775308983) (lf 136905775308983)) (lf 963856087936163868))) (node (node (node (lf 9463472261) (lf 10939433032) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 864786791067549742) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 1130538759554515012) (lf 680011) (lf 680011)) (lf 3375377)) (node (node (lf 9346855575561) (lf 819749693805658128) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639541) (lf 9371810780636921724982) (lf 8120639541) (lf 8120639541)) (node (lf 15638257863) (lf 78074720927756) (lf 15638257863) (lf 15638257863)) (lf 3424585)) (node (node (lf 1279072873654419468) (lf 117655261069328) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516143) (lf 1135043453861691464) (lf 516143) (lf 516143)) (node (lf 202317723697256) (lf 9076626829067826954262) (lf 202317723697256) (lf 202317723697256)) (lf 3506557)) (node (node (lf 15637815433) (lf 9372062967922403770396) (lf 15637815433) (lf 15637815433)) (node (lf 59928551661581) (lf 138000521658388) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528440393817) (lf 134152767569976) (lf 66528440393817) (lf 66528440393817)) (lf 1116987276527599660))) (node (node (node (lf 4764852231) (lf 117658683621452) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447573) (lf 1135002771931103278) (lf 103916265447573) (lf 103916265447573)) (node (lf 843877) (lf 16846258284) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 1946329093) (lf 963865983540641808) (lf 1946329093) (lf 1946329093)) (node (lf 1007677) (lf 963870383332311094) (lf 1007677) (lf 1007677)) (node (lf 13282196226605860044872) (lf 1062926485121859596) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3424599)) (node (node (lf 303139) (lf 774704903452196892) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 117655261069396) (lf 175926223011896) (lf 175926223011896)) (node (lf 112434676543674628493180980) (lf 828759099599945766) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 105564055535632)) (node (node (lf 15772016811) (lf 819749695013699628) (lf 15772016811) (lf 15772016811)) (node (lf 7718232147) (lf 137998776336406) (lf 7718232147) (lf 7718232147)) (node (lf 136905708437688) (lf 1098987168514900038) (lf 136905708437688) (lf 136905708437688)) (lf 1135002771931029550))) (node (node (node (lf 9195012228) (lf 1117010366271782998) (lf 9195012228) (lf 9195012228)) (node (lf 65424633258007) (lf 9150404814656219037748) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069)) (lf 3391789)) (node (node (lf 188423) (lf 100060658843664) (lf 188423) (lf 188423)) (node (lf 2056363) (lf 963875879145537600) (lf 2056363) (lf 2056363)) (node (lf 68727060930637) (lf 129751902421006) (lf 68727060930637) (lf 68727060930637)) (lf 3178857)) (node (node (lf 15369281669) (lf 7896017197248293535772) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115941660810297348) (lf 9372081032898448162936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69827109511271) (lf 107763951403076) (lf 69827109511271) (lf 69827109511271)) (lf 139648916504592)) (node (node (lf 8707655931444491223180) (lf 1116987273641525292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 1130512369261789222) (lf 48934106488855) (lf 48934106488855)) (lf 139105000128748) (lf 1144013269854871604)))) (node (node (node (node (lf 1597579) (lf 105564055699520) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 9372080991117006307372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401673) (lf 138001058037816) (lf 5973401673) (lf 5973401673)) (lf 3350935)) (node (node (lf 94568470126730) (lf 819740897712504848) (lf 94568470126730) (lf 94568470126730)) (node (lf 9076626847213796245654) (lf 963869283820683316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7449944167) (lf 9002902895471056437256) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 5973155861) (lf 139646433034256) (lf 5973155861) (lf 5973155861)) (node (lf 16980091061) (lf 139646433067080) (lf 16980091061) (lf 16980091061)) (node (lf 17114718443) (lf 129752305074196) (lf 17114718443) (lf 17114718443)) (lf 3375481)) (node (node (lf 15637815463) (lf 1134992876326453276) (lf 15637815463) (lf 15637815463)) (node (lf 57730333745221) (lf 10403020812) (lf 57730333745221) (lf 57730333745221)) (node (lf 140204310323415) (lf 107764488110136) (lf 140204310323415) (lf 140204310323415)) (lf 1134992876326379548))) (node (node (node (lf 10000375941) (lf 117653516124227) (lf 10000375941) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 9371810776238875213870) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728667) (lf 1130531063107223622) (lf 1728667) (lf 1728667)) (lf 3522833)) (node (node (lf 149534722326536) (lf 94563637493776) (lf 149534722326536) (lf 149534722326536)) (node (lf 136901614297269) (lf 100063074910262) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015)) (lf 3391821)) (node (node (lf 10537312397) (lf 136347495825424) (lf 10537312397) (lf 10537312397)) (node (lf 12953575599) (lf 7516880972) (lf 12953575599) (lf 12953575599)) (node (lf 16443662547) (lf 891795195497594902) (lf 16443662547) (lf 16443662547)) (lf 3408255)) (node (node (lf 1044931881714614408) (lf 783720898799976492) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12249124504285601153036) (lf 85222083985428) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528306077753) (lf 108864805060676) (lf 66528306077753) (lf 66528306077753)) (lf 819750800632234030))) (node (node (node (lf 9597689991) (lf 138546787221571) (lf 9597689991) (lf 9597689991)) (node (lf 6936804533563976614036) (lf 1116988373153251374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1990885) (lf 16846340214) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 29139004465157) (lf 1144009971319816208) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751533025017898) (lf 1116992771199991862) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 136355080093924) (lf 6789077437138304417806) (lf 136355080093924) (lf 136355080093924)) (lf 3391835)) (node (node (lf 1351843) (lf 9297933718055750565916) (lf 1351843) (lf 1351843)) (node (lf 12953526449) (lf 139646433362004) (lf 12953526449) (lf 12953526449)) (node (lf 139104933028069) (lf 8707691956389057855526) (lf 139104933028069) (lf 139104933028069)) (lf 5100560400)) (node (node (lf 59926403915789) (lf 9150404810258172526636) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 1130537656955863062) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1040507) (lf 129755660517446) (lf 1040507) (lf 1040507)) (lf 98960878764067))) (node (node (node (lf 7453250302387237781643) (lf 1144031961552699459) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 864790092018352180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 7305658325498614562824) (lf 7047258149) (lf 7047258149)) (lf 3391797)) (node (node (lf 5838921751) (lf 1116992771199516688) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 1144019866924712000) (lf 4362575925) (lf 4362575925)) (node (lf 68726792233005) (lf 6789077440436839301140) (lf 68726792233005) (lf 68726792233005)) (lf 3342697)) (node (node (lf 56628540203047) (lf 819740899189112860) (lf 56628540203047) (lf 56628540203047)) (node (lf 125357547602052) (lf 138000521560072) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826975162423) (lf 108863463030854) (lf 69826975162423) (lf 69826975162423)) (lf 783712101566103580)) (node (node (lf 1433647) (lf 94565516804140) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1130538757541249062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089087) (lf 100060390514742))))) (node (node (node (node (node (lf 1106053) (lf 100066497790006) (lf 1106053) (lf 1106053)) (node (lf 11142328842320922066958) (lf 1116987273641623596) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 118211661586583) (lf 138001998282822) (lf 118211661586583) (lf 118211661586583)) (lf 140204511772910)) (node (node (lf 24740957921293) (lf 139648916504688) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015777091751) (lf 98963563282484) (lf 105015777091751) (lf 105015777091751)) (node (lf 15906709733) (lf 7305739390291907379208) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 117659959222418) (lf 105558753935376) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094074909) (lf 1116998268758130752) (lf 4094074909) (lf 4094074909)) (node (lf 130307833233580) (lf 891809493175287828) (lf 130307833233580) (lf 130307833233580)) (lf 3375473)) (node (node (lf 11745419399) (lf 85767007830044) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821732469624815622) (lf 1130531058946473992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905775538391) (lf 1441880) (lf 136905775538391) (lf 136905775538391)) (lf 85766739091484))) (node (node (node (lf 872488965) (lf 1135012670153392192) (lf 872488965) (lf 872488965)) (node (lf 105564995961004) (lf 9150395804158429397038) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120901705) (lf 16845832248) (lf 8120901705) (lf 8120901705)) (lf 3383707)) (node (node (lf 3154255887) (lf 963856087935844368) (lf 3154255887) (lf 3154255887)) (node (lf 3825655861) (lf 1144013269855240244) (lf 3825655861) (lf 3825655861)) (node (lf 7449927751) (lf 9127526408) (lf 7449927751) (lf 7449927751)) (lf 3342661)) (node (node (lf 1261056277933637640) (lf 138546787221520) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362592311) (lf 117655261069384) (lf 4362592311) (lf 4362592311)) (node (lf 16040911023) (lf 882802294054748182) (lf 16040911023) (lf 16040911023)) (lf 3187075)) (node (node (lf 11879620745) (lf 9150548916650155622428) (lf 11879620745) (lf 11879620745)) (node (lf 12101460469257547055112) (lf 698140415546802196) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9372063017957968363702) (lf 1098979471933505592) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 819749701120606252))) (node (node (node (lf 13221798021) (lf 138546787188803) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 1116988373153153070) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820701) (lf 138005084799064) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 14161191059) (lf 1144008871808172048) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 100063074943030) (lf 136902151184565) (lf 136902151184565)) (node (lf 1908841) (lf 96766419206156) (lf 1908841) (lf 1908841)) (lf 3375445)) (node (node (lf 157234323701774) (lf 1144052852273938448) (lf 157234323701774) (lf 157234323701774)) (node (lf 1144019871287656622) (lf 1144031961552699468) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9224480056519836713138) (lf 1098975077108449316) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620666875920)) (node (node (lf 3020251147) (lf 7084360466799689891884) (lf 3020251147) (lf 3020251147)) (node (lf 1958087) (lf 738675561106538518) (lf 1958087) (lf 1958087)) (node (lf 13872496543862660726840) (lf 127556503011396) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 95668451049518))) (node (node (node (lf 13355901063) (lf 136347495596099) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 1116988373153480750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1892547) (lf 5534689829625983565832) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 85771907383428) (lf 98961684070416) (lf 85771907383428) (lf 85771907383428)) (node (lf 2056381) (lf 105558754000960) (lf 2056381) (lf 2056381)) (node (lf 15906726059) (lf 792724803412082702) (lf 15906726059) (lf 15906726059)) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 7895990175650529263644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 1144031961552912470) (lf 680003) (lf 680003)) (node (lf 9298276040563618513076) (lf 134151559610406) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 117653515821072)) (node (node (lf 97318390292645) (lf 864785693971841068) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 747687708499165220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056427) (lf 15972810840) (lf 2056427) (lf 2056427)) (lf 98961684193332)))) (node (node (node (node (lf 1597573) (lf 1135007169977540662) (lf 1597573) (lf 1597573)) (node (lf 105015240155303) (lf 9298122878036193493036) (lf 105015240155303) (lf 105015240155303)) (node (lf 118211594469526) (lf 138004682637422) (lf 118211594469526) (lf 118211594469526)) (lf 3162371)) (node (node (lf 42334217805837) (lf 1144050655733727352) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 963869282075770932) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443613413) (lf 882780299661443080) (lf 16443613413) (lf 16443613413)) (lf 3522875)) (node (node (lf 3825393685) (lf 1135012667535654928) (lf 3825393685) (lf 3825393685)) (node (lf 8389107741) (lf 9372062987713613070400) (lf 8389107741) (lf 8389107741)) (node (lf 1957999) (lf 828743701202665492) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 127005875364007) (lf 1116978477548503068) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 10402988040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140204444672183) (lf 15839133804) (lf 140204444672183) (lf 140204444672183)) (lf 89620667334684))) (node (node (node (lf 2483200005) (lf 10939367496) (lf 2483200005) (lf 2483200005)) (node (lf 7717969971) (lf 9150404811357684154414) (lf 7717969971) (lf 7717969971)) (node (lf 778323) (lf 1130533261996294212) (lf 778323) (lf 778323)) (lf 3211535)) (node (node (lf 11745222795) (lf 1144000075715018768) (lf 11745222795) (lf 11745222795)) (node (lf 8120639543) (lf 864791189114060854) (lf 8120639543) (lf 8120639543)) (node (lf 6912794663) (lf 130851011411976) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 1269899) (lf 136347495596048) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 136347495825480) (lf 4228309039) (lf 4228309039)) (node (lf 1657386792662171752) (lf 11812388886) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3416479)) (node (node (lf 15637717129) (lf 1134992876326748188) (lf 15637717129) (lf 15637717129)) (node (lf 7181279307) (lf 1130493676355878932) (lf 7181279307) (lf 7181279307)) (node (lf 9372058511608756486326) (lf 9003074058645175894072) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 94568939421740))) (node (node (node (lf 4764803079) (lf 139651063988296) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593222676) (lf 963865983540887598) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8523604055) (lf 16846225512) (lf 8523604055) (lf 8523604055)) (lf 3490077)) (node (node (lf 1220629) (lf 95662343831568) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 963870381587464246) (lf 516157) (lf 516157)) (node (lf 13282196226605860044900) (lf 101164465455116) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3539285)) (node (node (lf 1288081174635397134) (lf 7084324429206577840156) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1441187619047702584) (lf 1135043453861691468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66528305913909) (lf 11006574628) (lf 66528305913909) (lf 66528305913909)) (lf 95668450738192)) (node (node (lf 11611234443) (lf 9150395803058917769260) (lf 11611234443) (lf 11611234443)) (node (lf 130855441318030) (lf 1130504671606538262) (lf 130855441318030) (lf 130855441318030)) (node (lf 136905775456441) (lf 134153572876356) (lf 136905775456441) (lf 136905775456441)) (lf 95665028358190))) (node (node (node (lf 1140924421) (lf 139646433132611) (lf 1140924421) (lf 1140924421)) (node (lf 65424767508519) (lf 7084369478396991160372) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925283) (lf 81372987424776) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 98966516703364) (lf 1144013269854748688) (lf 98966516703364) (lf 98966516703364)) (node (lf 2056383) (lf 1135012667535720512) (lf 2056383) (lf 2056383)) (node (lf 62129722712141) (lf 11812323342) (lf 62129722712141) (lf 62129722712141)) (lf 3260771)) (node (node (lf 15369347237) (lf 9371729701549977747484) (lf 15369347237) (lf 15369347237)) (node (lf 1728707) (lf 1135043453861691504) (lf 1728707) (lf 1728707)) (node (lf 1135043461982748852) (lf 1107986675215024184) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 136350381572112)) (node (node (lf 130303739076749) (lf 94563100852268) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400518164) (lf 16845668388) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020088513050675216444) (lf 134156257230956) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1116991674574110772)))) (node (node (node (node (lf 1597575) (lf 107215269199936) (lf 1597575) (lf 1597575)) (node (lf 8781442908838841073806) (lf 1144008871808729132) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106603593) (lf 2056368) (lf 48934106603593) (lf 48934106603593)) (lf 3227907)) (node (node (lf 774704907278172292) (lf 774704900767711248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010591510958326464662) (lf 963869282075836468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443547813) (lf 107761266884616) (lf 16443547813) (lf 16443547813)) (lf 3440961)) (node (node (lf 5973155863) (lf 7516782608) (lf 5973155863) (lf 5973155863)) (node (lf 16980123837) (lf 7516815432) (lf 16980123837) (lf 16980123837)) (node (lf 62129856897071) (lf 1098959680724205588) (lf 62129856897071) (lf 62129856897071)) (lf 3211639)) (node (node (lf 15637733541) (lf 963856087936237596) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 96766419492876) (lf 57730333745223) (lf 57730333745223)) (node (lf 140204310421719) (lf 16510222454) (lf 140204310421719) (lf 140204310421719)) (lf 85769423708188))) (node (node (node (lf 10000343173) (lf 5637734467) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 864786791604420654) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844770111562) (lf 13154607172) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3408145)) (node (node (lf 1224988445433233416) (lf 864785690750451728) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120705081) (lf 100060658991158) (lf 8120705081) (lf 8120705081)) (node (lf 15638257831) (lf 792714907673067532) (lf 15638257831) (lf 15638257831)) (lf 3457353)) (node (node (lf 1279072875734867988) (lf 1117010363385823248) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8523341871) (lf 1144050653250650184) (lf 8523341871) (lf 8523341871)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395)) (lf 3539325)) (node (node (lf 15637880969) (lf 7084333445201925619756) (lf 15637880969) (lf 15637880969)) (node (lf 12249124504285601153092) (lf 828747553519894548) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66528440295513) (lf 891820484265033796) (lf 66528440295513) (lf 66528440295513)) (lf 1135001675037114412))) (node (node (node (lf 2617434119) (lf 117653516156995) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025301) (lf 1144009971320061998) (lf 134702591025301) (lf 134702591025301)) (node (lf 106994141370981130044981282) (lf 16846274670) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 3557007381) (lf 95665028186128) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 9150548930943806783542) (lf 516147) (lf 516147)) (node (lf 13282196226605860028488) (lf 9395961868) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3473751)) (node (node (lf 319523) (lf 7895981168451274506268) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 1135024762163740756) (lf 12953575609) (lf 12953575609)) (node (lf 139104933028083) (lf 1062946280223637542) (lf 139104933028083) (lf 139104933028083)) (lf 105557613084688)) (node (node (lf 1417261) (lf 819749695282135084) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 1130531059885998102) (lf 16309215443) (lf 16309215443)) (node (lf 136905708339384) (lf 13288276038) (lf 136905708339384) (lf 136905708339384)) (lf 1144009973803499566))) (node (node (node (lf 1006739467) (lf 1135024762163740707) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 9371765743541136310324) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315726437) (lf 675614716802023432) (lf 7315726437) (lf 7315726437)) (lf 3457325)) (node (node (lf 450583) (lf 100061195714576) (lf 450583) (lf 450583)) (node (lf 2056347) (lf 105560633081920) (lf 2056347) (lf 2056347)) (node (lf 68727060930605) (lf 134149948997646) (lf 68727060930605) (lf 68727060930605)) (lf 3211625)) (node (node (lf 125906229502117) (lf 810733702350274588) (lf 125906229502117) (lf 125906229502117)) (node (lf 15302435010) (lf 85222084272148) (lf 15302435010) (lf 15302435010)) (node (lf 69827109511255) (lf 1044942877501489220) (lf 69827109511255) (lf 69827109511255)) (lf 139646432993296)) (node (node (lf 8707709976289488486540) (lf 1144008871808401452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426915254295) (lf 137999850078246) (lf 65426915254295) (lf 65426915254295)) (lf 139105000128700) (lf 864791194952532022)))) (node (node (node (node (lf 1335443) (lf 105558753960000) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 7084360467899201519662) (lf 11879702701) (lf 11879702701)) (node (lf 8120901719) (lf 1130537659237564472) (lf 8120901719) (lf 8120901719)) (lf 3449251)) (node (node (lf 94568470126724) (lf 864776894657298448) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653869361651826838) (lf 9150548929844295155764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986815079) (lf 108860778528776) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 5973155849) (lf 5637767184) (lf 5973155849) (lf 5973155849)) (node (lf 12684992669) (lf 117653516222536) (lf 12684992669) (lf 12684992669)) (node (lf 140203773485231) (lf 134150351650836) (lf 140203773485231) (lf 140203773485231)) (lf 3424633)) (node (node (lf 12416508041) (lf 1144000075715411996) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 16845471756) (lf 48933166948361) (lf 48933166948361)) (node (lf 140204310323383) (lf 891813887195267128) (lf 140204310323383) (lf 140204310323383)) (lf 1144003926019784732))) (node (node (node (lf 11074117765) (lf 117660831105096) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 95662612480046) (lf 1482805) (lf 1482805)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (lf 3375385)) (node (node (lf 1543675923) (lf 963864884028997648) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 1116992771199664182) (lf 12953526455) (lf 12953526455)) (node (lf 16577781959) (lf 792716007184711692) (lf 16577781959) (lf 16577781959)) (lf 3440973)) (node (node (lf 12684861589) (lf 138546787516432) (lf 12684861589) (lf 12684861589)) (node (lf 17114341567) (lf 136347495596108) (lf 17114341567) (lf 17114341567)) (node (lf 16443662515) (lf 10067050518) (lf 16443662515) (lf 16443662515)) (lf 3441023)) (node (node (lf 1044936280432230536) (lf 7895990184446622285868) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12249124504285601103884) (lf 137998642118676) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 66528305946681) (lf 1044942872669519940) (lf 66528305946681) (lf 66528305946681)) (lf 864786796906020910))) (node (node (node (lf 10134560903) (lf 139648916504652) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 963865985285799982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1876163) (lf 5460866824533992112136) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 46732801187861) (lf 819754091852234768) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 9298276005921082507318) (lf 1564861) (lf 1564861)) (node (lf 7449976939) (lf 7231799294908138962958) (lf 7449976939) (lf 7449976939)) (lf 3473755)) (node (node (lf 1368227) (lf 9371720694350722990108) (lf 1368227) (lf 1368227)) (node (lf 869299194305118384) (lf 1135043453861691476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104933028021) (lf 101166210285606) (lf 139104933028021) (lf 139104933028021)) (lf 10939367440)) (node (node (lf 11068532865973856059428) (lf 9297978762848117375020) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51133264076869) (lf 1130538756467507222) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007723) (lf 1062977062656868440) (lf 1007723) (lf 1007723)) (lf 98966985834548))) (node (node (node (lf 1155085) (lf 136350381572208) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 9150449850652492824628) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852630117) (lf 91268592222216) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 118209782145171) (lf 1135007169977434128) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 963875879145603136) (lf 4362575917) (lf 4362575917)) (node (lf 139104127639725) (lf 675621313871790100) (lf 139104127639725) (lf 139104127639725)) (lf 3359083)) (node (node (lf 10847144912193109418018) (lf 7896026204447548293148) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125357547602052) (lf 1130504670667014152) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826975031351) (lf 1044943977013116998) (lf 69826975031351) (lf 69826975031351)) (lf 810737553593761820)) (node (node (lf 25841409253391) (lf 1116987273641558060) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511405016791359471638) (lf 11141341222) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14093884496544902529086) (lf 107214598111286))))) (node (node (node (node (node (lf 1138821) (lf 100063074869302) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852366) (lf 1135001672419541036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 16845766744) (lf 135804116164759) (lf 135804116164759)) (lf 1148555360443678910)) (node (node (lf 42333143965709) (lf 139646433361987) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015777091735) (lf 1135006070465953844) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443580645) (lf 828737104132898824) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 963875879145439248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 1135012667536048192) (lf 8389107765) (lf 8389107765)) (node (lf 138554371817644) (lf 96766956077076) (lf 138554371817644) (lf 138554371817644)) (lf 3408241)) (node (node (lf 15503581351) (lf 85767544700956) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504384708614) (lf 1130533257969762312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905775538359) (lf 1062977067220303976) (lf 136905775538359) (lf 136905775538359)) (lf 85766739353628))) (node (node (node (lf 2483101701) (lf 1135012667535679552) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 7084369475098456277038) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (lf 3178761)) (node (node (lf 3154239499) (lf 85769423388688) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136309) (lf 9298276004821570879540) (lf 66524279136309) (lf 66524279136309)) (node (lf 7449927719) (lf 8707908112678497615880) (lf 7449927719) (lf 7449927719)) (lf 3162439)) (node (node (lf 1261056277933621256) (lf 139646433067024) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362592303) (lf 1117010363385823304) (lf 4362592303) (lf 4362592303)) (node (lf 17114718383) (lf 891809493309505558) (lf 17114718383) (lf 17114718383)) (lf 3219847)) (node (node (lf 15637815461) (lf 9298122869240100470812) (lf 15637815461) (lf 15637815461)) (node (lf 12101532535098123534344) (lf 675621316220600340) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9372063017957968232630) (lf 1107986671322464312) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 864785697394393132))) (node (node (node (lf 1006706695) (lf 138551552344136) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 1135002771931070510) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369933) (lf 138005219033176) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 12013723795) (lf 810743593928343568) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 1116992771199696950) (lf 16711622837) (lf 16711622837)) (node (lf 66528037642343) (lf 1098975075497836556) (lf 66528037642343) (lf 66528037642343)) (lf 3391829)) (node (node (lf 157236471185422) (lf 6420241642551826022428) (lf 157236471185422) (lf 157236471185422)) (node (lf 1581121) (lf 136347495825484) (lf 1581121) (lf 1581121)) (node (lf 2007157) (lf 11812503588) (lf 2007157) (lf 2007157)) (lf 85766403489808)) (node (node (lf 7181033515) (lf 810742495758942252) (lf 7181033515) (lf 7181033515)) (node (lf 1630351) (lf 1130494776001740822) (lf 1630351) (lf 1630351)) (node (lf 13872496542763149099064) (lf 9003074065242245660740) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 95663149309998))) (node (node (node (lf 13356032135) (lf 138549404860500) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 1135002771931398190) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 792714907404632072) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 98966516703378) (lf 963869282075574288) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564851) (lf 963875879145504832) (lf 1564851) (lf 1564851)) (node (lf 9224444023324234301610) (lf 828759097989333006) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162467)) (node (node (lf 10773348927598900822020) (lf 783712104586002460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 9298276023513268551766) (lf 1614019) (lf 1614019)) (node (lf 1135043461982863540) (lf 882806693846089784) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 117653516083216)) (node (node (lf 103915728511141) (lf 9150449846254446313516) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762089264516544363790356) (lf 1130504672546062372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072701) (lf 16375513176) (lf 2072701) (lf 2072701)) (lf 963869287243235380)))) (node (node (node (node (lf 1138823) (lf 1144014371850010678) (lf 1138823) (lf 1138823)) (node (lf 105015105872015) (lf 9371909854331165917228) (lf 105015105872015) (lf 105015105872015)) (node (lf 135254360342678) (lf 138005085290612) (lf 135254360342678) (lf 135254360342678)) (lf 3187075)) (node (node (lf 81000834017446539126980612) (lf 1144050653250650179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 98963563315252) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906676933) (lf 8560172030501967134728) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 5972877333) (lf 1144019866924613648) (lf 5972877333) (lf 5972877333)) (node (lf 12953559221) (lf 9372081002112122585152) (lf 12953559221) (lf 12953559221)) (node (lf 69826572574827) (lf 101165002326036) (lf 69826572574827) (lf 69826572574827)) (lf 3178869)) (node (node (lf 11879637157) (lf 1134992876326420508) (lf 11879637157) (lf 11879637157)) (node (lf 48933166964805) (lf 16845438984) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905775440087) (lf 15973351534) (lf 136905775440087) (lf 136905775440087)) (lf 85767544659996))) (node (node (node (lf 4630683653) (lf 5100863555) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 9371765740242601426990) (lf 12282405043) (lf 12282405043)) (node (lf 778315) (lf 1130534361507938372) (lf 778315) (lf 778315)) (lf 3244303)) (node (node (lf 11745222791) (lf 783720896249823248) (lf 11745222791) (lf 11745222791)) (node (lf 4362543157) (lf 9150449851752004452406) (lf 4362543157) (lf 4362543157)) (node (lf 16040927463) (lf 134149546344456) (lf 16040927463) (lf 16040927463)) (lf 3375433)) (node (node (lf 1286173) (lf 138546787287056) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 138546787516488) (lf 516151) (lf 516151)) (node (lf 202317723713644) (lf 7305739397988488773654) (lf 202317723713644) (lf 202317723713644)) (lf 3441021)) (node (node (lf 12416589961) (lf 1144000075715706908) (lf 12416589961) (lf 12416589961)) (node (lf 1925323) (lf 747682760227078164) (lf 1925323) (lf 1925323)) (node (lf 2039929) (lf 129754720993336) (lf 2039929) (lf 2039929)) (lf 963864889196724268))) (node (node (node (lf 1543626759) (lf 10939433036) (lf 1543626759) (lf 1543626759)) (node (lf 101716973740181) (lf 95665028431918) (lf 101716973740181) (lf 101716973740181)) (node (lf 778327) (lf 1130537662727225452) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 1946329107) (lf 95662612267024) (lf 1946329107) (lf 1946329107)) (node (lf 499763) (lf 100063075008566) (lf 499763) (lf 499763)) (node (lf 13282160193960349040712) (lf 8707745985290935238668) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359063)) (node (node (lf 1581213) (lf 774704902646890524) (lf 1581213) (lf 1581213)) (node (lf 175926223028284) (lf 1144050653250650188) (lf 175926223028284) (lf 175926223028284)) (node (lf 68727329169461) (lf 129753378816036) (lf 68727329169461) (lf 68727329169461)) (lf 98966985670672)) (node (node (lf 15772000427) (lf 9297969755648862617644) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 1130511268676403222) (lf 1728595) (lf 1728595)) (node (lf 136905641238713) (lf 135253084520516) (lf 136905641238713) (lf 136905641238713)) (lf 1116988376039227438))) (node (node (node (lf 4899086345) (lf 117655261069347) (lf 4899086345) (lf 4899086345)) (node (lf 65424767508503) (lf 819754093060210740) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990819) (lf 6124994647185017716744) (lf 1990819) (lf 1990819)) (lf 3195179)) (node (node (lf 1237015) (lf 864791188308672528) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1144019866924679232) (lf 1466539) (lf 1466539)) (node (lf 68726792478797) (lf 101164599672846) (lf 68726792478797) (lf 68726792478797)) (lf 3309923)) (node (node (lf 12148056197) (lf 810733699665920028) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 1144050653250650224) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023543) (lf 12349472824) (lf 2023543) (lf 2023543)) (lf 138549404860432)) (node (node (lf 6936768500368374268044) (lf 94563637723180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761367) (lf 138000521805862) (lf 1761367) (lf 1761367)) (node (lf 14020088513050138345532) (lf 135255768875116) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 1135006073083625524)))) (node (node (node (node (lf 1204363) (lf 105564055633984) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651726) (lf 9298276000423524368428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426882133) (lf 1130511270958104632) (lf 66526426882133) (lf 66526426882133)) (lf 3293443)) (node (node (lf 85771370446980) (lf 783712100156669968) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651925158) (lf 98963563380788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369543845) (lf 891787498916200456) (lf 15369543845) (lf 15369543845)) (lf 3473729)) (node (node (lf 3825377289) (lf 136347495497744) (lf 3825377289) (lf 3825377289)) (node (lf 12685058221) (lf 136347495530568) (lf 12685058221) (lf 12685058221)) (node (lf 69826572574767) (lf 9932832788) (lf 69826572574767) (lf 69826572574767)) (lf 3252619)) (node (node (lf 12416589991) (lf 85769423781916) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 1130512367516958732) (lf 48933166964745) (lf 48933166964745)) (node (lf 140204310421687) (lf 882806687940509752) (lf 140204310421687) (lf 140204310421687)) (lf 1116982328255512604))) (node (node (node (lf 11074084997) (lf 13086916680) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 9150449847353957941294) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 16845930564) (lf 1728715) (lf 1728715)) (lf 3457297)) (node (node (lf 149534722342924) (lf 94562832187408) (lf 149534722342924) (lf 149534722342924)) (node (lf 106115288719541) (lf 100061195862070) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577847527) (lf 6789068428839538032652) (lf 16577847527) (lf 16577847527)) (lf 3539273)) (node (node (lf 1279072875734867980) (lf 1135024762163740688) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1040447) (lf 1144052852273938504) (lf 1040447) (lf 1040447)) (node (lf 7986896947) (lf 882787996242837526) (lf 7986896947) (lf 7986896947)) (lf 3359103)) (node (node (lf 828759099600830600) (lf 783720897994670124) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12249052438445024641036) (lf 1130504671472320532) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 66528440295481) (lf 8560181070686570725444) (lf 66528440295481) (lf 66528440295481)) (lf 1144008874291871788))) (node (node (node (lf 4764917767) (lf 10939662412) (lf 4764917767) (lf 4764917767)) (node (lf 103915996881045) (lf 963865983540953134) (lf 103915996881045) (lf 103915996881045)) (node (lf 1892581) (lf 1130538762775740532) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 5704491029) (lf 1116988373152940048) (lf 5704491029) (lf 5704491029)) (node (lf 516139) (lf 9298122883533751631926) (lf 516139) (lf 516139)) (node (lf 16712016103) (lf 129751768203276) (lf 16712016103) (lf 16712016103)) (lf 3539287)) (node (node (lf 352291) (lf 774704905331245084) (lf 352291) (lf 352291)) (node (lf 12953575601) (lf 1144031961552699476) (lf 12953575601) (lf 12953575601)) (node (lf 136905641320629) (lf 1107982276497424422) (lf 136905641320629) (lf 136905641320629)) (lf 10939334672)) (node (node (lf 24741897609229) (lf 7896026213243641315372) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1130533258909286422) (lf 14430134419) (lf 14430134419)) (node (lf 136905574121656) (lf 127556637229126) (lf 136905574121656) (lf 136905574121656)) (lf 819754099167117364))) (node (node (node (lf 2885804043) (lf 1135024764781297750) (lf 2885804043) (lf 2885804043)) (node (lf 93694038668630720082395158) (lf 864790089333997620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852597349) (lf 82472499068936) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 712727) (lf 963870381587218448) (lf 712727) (lf 712727)) (node (lf 9224227824150015983770) (lf 1116998268757835840) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 62129722466349) (lf 135249460641806) (lf 62129722466349) (lf 62129722466349)) (lf 3260777)) (node (node (lf 125906229436549) (lf 9150395794262824747036) (lf 125906229436549) (lf 125906229436549)) (node (lf 13222035588) (lf 1130485978969063432) (lf 13222035588) (lf 13222035588)) (node (lf 69827109511223) (lf 1062957276011003972) (lf 69827109511223) (lf 69827109511223)) (lf 774708756574732316)) (node (node (lf 8707709974640019669132) (lf 94563637755948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 1130534359494672422) (lf 65426780905495) (lf 65426780905495)) (lf 139105000063164) (lf 100060390408227)))) (node (node (node (node (lf 1597587) (lf 963875879145463872) (lf 1597587) (lf 1597587)) (node (lf 106114751783085) (lf 810743595270570030) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 1130538758749208632) (lf 66526426865737) (lf 66526426865737)) (lf 3482023)) (node (node (lf 1171471) (lf 85766739034128) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 9371909858729212428340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 1044909887320686600) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 1261038683465875464) (lf 117653516156944) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091053) (lf 7516880968) (lf 16980091053) (lf 16980091053)) (node (lf 16040943791) (lf 792724803948953622) (lf 16040943791) (lf 16040943791)) (lf 3449251)) (node (node (lf 15637880999) (lf 963856087936303132) (lf 15637880999) (lf 15637880999)) (node (lf 57729259970569) (lf 96766553710606) (lf 57729259970569) (lf 57729259970569)) (node (lf 140204310192311) (lf 9002902921859335503928) (lf 140204310192311) (lf 140204310192311)) (lf 1144000075715338268))) (node (node (node (lf 13221601413) (lf 7516782659) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579237) (lf 95663149350958) (lf 31339638579237) (lf 31339638579237)) (node (lf 137453047988378) (lf 13288824902) (lf 137453047988378) (lf 137453047988378)) (lf 3408153)) (node (node (lf 5570224147) (lf 94565516541968) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 1135007169977581622) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781927) (lf 8707538819708075819020) (lf 16577781927) (lf 16577781927)) (lf 3457357)) (node (node (lf 12684861581) (lf 139646433361936) (lf 12684861581) (lf 12684861581)) (node (lf 12819292335) (lf 117655261069388) (lf 12819292335) (lf 12819292335)) (node (lf 16577880275) (lf 127553416003606) (lf 16577880275) (lf 16577880275)) (lf 3473791)) (node (node (lf 1044936280432214152) (lf 783720900679024684) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663175) (lf 1130537656821645332) (lf 1663175) (lf 1663175)) (node (lf 66527500640313) (lf 1098986069003272260) (lf 66527500640313) (lf 66527500640313)) (lf 864786790463569966))) (node (node (node (lf 13355786375) (lf 117653516222531) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 9150548926545760272430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876131) (lf 792710509358055432) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 99516339626131) (lf 864790088797028368) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 9372062982216054931510) (lf 1548467) (lf 1548467)) (node (lf 109412288176133265261412394) (lf 7305586271203111387150) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490139)) (node (node (lf 1400995) (lf 783712101901647900) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1144050653250650196) (lf 565315) (lf 565315)) (node (lf 136905641205941) (lf 107763280150566) (lf 136905641205941) (lf 136905641205941)) (lf 5100822544)) (node (node (lf 11068532857727317475340) (lf 864785691287486508) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327403610181) (lf 10403102742) (lf 64327403610181) (lf 64327403610181)) (node (lf 2072827) (lf 15570108504) (lf 2072827) (lf 2072827)) (lf 107214463893556))) (node (node (node (lf 42332338626571) (lf 136347495825475) (lf 42332338626571) (lf 42332338626571)) (node (lf 93696104730989123407757334) (lf 98961147363380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 882802293115224072) (lf 7852564549) (lf 7852564549)) (lf 3522869)) (node (node (lf 118209782145159) (lf 1144014369366392848) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 105560633147456) (lf 4362575901) (lf 4362575901)) (node (lf 139104127590573) (lf 82473304375316) (lf 139104127590573) (lf 139104127590573)) (lf 3244399)) (node (node (lf 10847144907794593103878) (lf 9371765730346996776988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1130511267736879112) (lf 1630279) (lf 1630279)) (node (lf 113038991888536552793096246) (lf 13288996934) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 819744752848519196)) (node (node (lf 61026049777679) (lf 1135001672419475500) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215052822) (lf 16845684774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14093884496544902398014) (lf 100066497560630))))))
set_option maxRecDepth 524288 in
private def p23962 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3211dc16104750f6e1b683da8bf3177c2fc4e23861a388a1bac36706e93b1625e8f0c9d1b0d047464e7386ce39ca750c2ef05d20a5a1c0c49f06c23b441c041f987363b120c0c4a102aa3a840c041f383e60b840fc4f278276038c00b80949e4b13842804e7785220402332c49f0cca39dc75d4ee5891e094a719c33f1c651a9e11e80e88cdb1a3c336466582aa0d8433286a703023b941c24f23806a3a52141c28305ed3b160178e8f1cc23b12750cea109a13c8621b84128d8f1cb43634ec586be11e4762437b86ce0dea78fce3f06913c461b08f109e3b0ebc2804f1b82aa07fc0bf437386be0dca78cc15503013bce0aa84a11de53c5e05980709e2b11dc2dc8eba9e2702b40104f1187e60e12787c49f1d991bee31486fb099d3a0e2938e829e1b0da4032840907190dee021837a9e1704bc784c34702a11c5e23f83e30aa11bfe38b86fe8e071464336868f0e053c1e01c80728d0f1ce434382da9e0b0c5c1314f038a72168a780c31b04b53bfe1358edc9dfb00d40394efb8b260a6a77cc59308213bde1b3837a9deb00cc0394ef384d606021bcc4370815094e1b3803f06f1093e129824f05ed3abe0aa8eae9de304ec0a8429d86c209d414e8edd1dab3b5435544a5880610fa1c1c4a507053bbe09d803b012d3bb62c184709dd714f417b46e98e4e1ba422a4ee982aa012c757c4ab1d5d3b9e27085049dcb0fbc13381069d933b242804ee38c8e194a770c1d305ed3b7e0148ec69dbb055425681809db7099c1f785a889530d8425483f10709388600280151c413b66002801101c93b5e35086a89dab1b8c3354ed388ea1342768cecb09a13b3e2688ecd87063b2e74b86f29d9311a42b14ec786be11fc1ef83729d3b0da474e4ec587c20dca761c3671c4119fe13a867e853b12a41fb838485370a6c173829c9d23054c748467f82aa19fa317c7170c5d3b06004800502013afe00281028cff128402a818084cb162c2c6810484c3099416f82608adb38240a44567868619fa084c30105f60bf44e7410582120044082450b8ada116c2b345078a1611642834ebd8bb2111c04485f709f6078439886758e1619d275dc49f09a13ae60e182069d6f0cfc14a46fb8d1e1bea75ac0c101d101e603c80b08b5701e404c45a78b4e118c2d543bd86760ef2759c7430d1b0b6c34e868c8d0b1c7c342437d86ce116c1be42938b4a168c149840c9d6304b40948096839b057c0e680209d5f09b40c04ead802611c2755c4ad07070d841c14ea986c201641c247118e021c42753c22f05ed3a960ae84bb08e13a8e75188eb0a922392751c54b0a9a24ba750ce1d0de52efe60e8241177d3a7e39786c98e3e1b2274ec03906f53a6e23885e30a7e10fa74cc2ad056a2aaa38ec3270695187630e871c86e30d7c1b84e978e4a1a9a0b2c15302c917ae2ec85ea9d2b017403945e98bb217a2749c5e30a7610fa748c24108f600b40b34e8f88f20e6c268409d8182039204dc09b000e0272746c5e10b3e1822745c32f01ea0522744c3271cf117de18584fb0bdd10ae2f0833d0c1212dc18a85f709c203b21dec1cb043e085a1dcc3b908560ef270ac44709e63852743c5e1067a182a0a3c44f01ee051c742c3fb0da61952076c5df0bea17dc29c848d08e1039e073800901d9184e02183768c23000c30986108c831c7c3204e838686181a740c48906e939fe23d81649cfb0da4259838c9cf708bc14b4e7986020d3a73bc7250de539d61a9899901122562202c3bf080a10fa739c497008a0de2733c101002e02c232fc7270cbd030e06182f68cc70304020825901d1186e30d866280f704b403d420d841a082c17b46519cce1942737c3c71cdd39c628682169cdf0f1410b40c7818e0402736c0c1020119fe2f085270c15188e311867e9cd70c6c734c5df0bed1a8639386a08d9f1ce436746738e5a19ca733c7390e511b4e30e86d29ccb08841ae46a38d461b8c3304e638cfa1c7c32446078bc2181a730c6a10e4e1bd272fc54b060e17b272ec7370a5d396e33e871f0e5d39660e582129caf12c426d4e5588ae1692729c64d0e65394603e84e91c89393e25b85a48e6f1cdc39c87048e1314bc30fc61f0e1138d61848e349c9b381c3944e43860a390a725c29f1c930bbc10d4e4782be058417b4e45839607d2711c5d91c451896312868104f5390e2ec844b0a9617b2712c3251c49390630f8637016d38fe34986478e5a191a31cce2d0695188631086389c7b05a418b81ee9c77092c349867b8e5a19ea71cc36b06da10fa71bc3d107f5384e70985329c6b112c27a85ee9c6708bc0e5831705ed38c622581349c5f1764158854b069617ac716c72b0d2538ae1e7843e9c53189436783fa9c4f081c16c827a9c4b08a413d4e23889617b2710c49306f5387e32e8e1d8e4a199270dcdfd06a11b9e3a1834b0d37188c34d460f8c1e1b9c22a46798e1619e270cc2070e0a19de39c86769c2f03040104e158a5e17bc709c7070e571cb43954e1186520d3c707c14b1c1b1a44705c7390ca138263a086598dca1962703c7390e6d381603e81f49c070b7c14b4e01862e07c26ffc34f1bfb1cdc39c86909bf70c9c6fcc2ff069e021434c81370c9b18843264df7810a04dc6fac0b71be7191c396863486a70d4c4fe808711810d4e042808d12450d461a982cd06a137c6154832506a1) (q (ReplayFast.packedGroup 6 0x33d2776c51b08e11b66043813689a71624776437385b20c941a48269040109fe24f802908f209fc75d8423083a134c1b9427f80521bd437986a11d2e0dcc20c8fe684fb09fc16a827c85a70b4c36c45418cbe1502764c48d1d91400624e85b109a13ffe12381669ffb09ac0c04ead802a3ab27fdc0d901ae22621b8c47906e13fe63bc80850f41059670f81649fef11440a54ff588960c342f74ff39c1a0d321a9c35311513fc609481509f0711447c18e091d153fbe25683869fdb123c7f5c0391ded3a7e06c8e9e916f244444f808d116d3d762288f5c9fd302344574fe7809a05fa7f2c12b025201040724fe3893a16d42684fe1825604a40724fdf916e253c04389ec9fbb0ecc1cf83708e071c0c0aa4fdb86520d327ecc08d026d3f5e1b6836908193f561a686850d293f4e0e882168ac315642b084709fa3118c22b856883c710dc20741df83c60b440ef4fcf9c0e382c19b8fab0296143404f83cc9e433c841e64fcd8612021409b46898bb21a2274fc4430a9e17c474f8fc89f970c842fa4fc987a210641f44d8b8a2e362a7e3c2fd1f393f16234856a9f870e2c1e64fc18a4e085210cc58b0c11085610c82e904293efe2c58e829f7b060c14d46898d1217ba0a6c0ef013e05327ddc1831ed73a84109473d8bfe1cf41588f6a9f730d0c3054fb786963ed66fe85fe9f67152c2a68b2081970f5c0654fb18112335a7d7c3151cd13eb628b8fab866e11443004fa9847e1a1a1d8c3b100f53da60668f689f4f17d47348f2d891a3cb42824fa5888e17ba738c09f1ce13e8e2ae825c9f4316343044f9f8bb6176459b4f9d838607827cdc3211cd117de22385f69f330b541254f978aba17d2773c48d1dcd3e5621683e89f2715bc14d4f918c2e1b7a7b8c44d1ee13e3e19585fe9e9b1cd47a64f8d860e153c2f64f75863e0d0473486090c1613f47ba4f8b82d2096a25ac4b509b53e2628b86009f0f08bc12f46898d121cca7c2c56f01de0a6a7c1c4511e893d0e22185c31e8617b27c0c4f306963dfe71685ee9efb0c7c2fa4f7b8d1e0ed27bcc3071cb617b27bbc6850ca93dd625b80ec9ee7193c36647238d361c8a7b8c5750bfd384e70985e89edf0c3422584e90bdd3db60b4825c9ed715342e14f698a8e097a7b3c5171cb93d960528cd89ec715242a58a809ec309542854f5f80ca39b272ece5d0c013d7619b85ff1c12052a7adce930ad13d662bb857d16c13d5e06a81349cb7396c1254f5585de07c27a9c2e903e13d4622185490bd93d3e21783ba9e9b152471149ad89f626b239ec61d0e793d2e19d82169e9315f42ff4f4781f209ea7a2c3310aee17fa73fce7f07693d067a083b68273037409c4f438c3a1cba7a0c6bf0c951a3e34787329e7f1cbc30e85c69e7b123c79dc1ef1e73073c2804f3780861c7a79ac0ef0ade0a62799c1830421348631b865698f70cfc141821a98df348463d805900ae31ba63dcd2118f601546394d218092012c0268d209b8f121c2448dc69c2f018470b4f31895a055272fc3e31cbd3cbe25085bf1d1d3cb623485688a83120c2a04f17807e0dda22cc46908b215a2023c025008e3c5a37dc6fb00e1094e24482529d87010c7614f2b877639fe35f86d88c57090c24081668c4f08bc14c460d9cfe189a047c60d0c56023a794c05504d63c62793c22f067e0a62759c05b1de91a9e01b80728d47120c0b286a306e517f675985fc8a8300c4353816687b316b41ec854101953c4602b8f109e2b0ce41ae46f78afe1b8437b4f0d83a611c277fc5ad0a72175a779ce6108a53b3e24f84791d9d3b761a082f69daf1a541a84ed580aa3bca75ec13b01cd39fe74b8eaa9ccf11dc2dd84d09cbf11fc1b94e4b81ee03d455c4e358c5a02aa001c0030155389601c87188c5f00e426ac05f00e5000e317800289a73b5c0bf445389aa114c2694e1580be39f26fbc33f1c951ce602e8e950012040a396ce0b02911c9e23c84ce8e4b3b54768471f891e3bda38cc4891ded1c2e260838c852712fc14947018bb2385237ec3091bed1bc601d8f268ddf0c2c75e437d80120df2376c0611ccd1bae1ca8f14853b016414e46e580b23bfa371c1531cfd17de2ec85f6885710ac74345f18bb217c20b3c15302cd0e161518e2482ff0d841c2415582aa05fa0bec15502f917f62ed85fc8bff176c2ff46cb8bb238d234ec5d91cbd17b62ec85ec870f0d841c345ef8bb217ba300c5db0c01196e34e865a8c9f1a74327463b8d3a18ea344c6e50d111b0637286ca8d1f1b9436046438dca190a30cc68f0c3118c634786308c531a3c31446178dc6185a355c6e30d551afe38586be8d6b1c2c35a46378e1618da359c71f0d6519f638f867c8cdf1cb433746158e5a185235dc72d0d75137e39c84de8d171ce434546818e721a02370c7010e31072639381c88c1b1c9430644df8dfa137a22ac6f108a91b7e37784548dbb1bb422a46db8dd6115221ac6e108691b6636e84348d171b6421a46898dbe10d2337c6db08690b6e34582da8c2b1a2416d41c98cde0722001c6150005183630680028c2f185c00146198c32000a1c1c05307053b4602c8edc9d570164755461386ce184a740c3671d01032e09580ca8a8b178c2a246058bc21812304c5e10c11182e2f0860a828304a40a0437786ce0dda273c5e509cd17d62ef85f48be7177c2f9438d86d2) (ReplayFast.packedGroup 6 0x3e5a7a3c5791e8d43c61eb843e82df0c64070816ea1df0bf41a750ed8caa43ae3208122a1d3151c0668fc89e6b114419b8e0b1c0e3cd27d0c3411f41439e12d849504bd43961128d6ea1c712542b150a1889e106485050e1888e13cc2f850df8caa190408f50dd88420dbc1f284330769436e69080b4a1b3005c0724147814a051a86bcf710e8219647aa50d58b560782869c32b069d43460308100a19f38b471150cd888a035c21183ec9f2b19143248e070d923e5430050cb899614ca849c0d72125432625e85a4a18f0ccc33b9083040d431625f85a4a187192c33a81dea183191419a8e0b205d42fe36383e8a17b15e485dc3d11d0b113c74250b9839608740f850af8a3642ba85ac445216942de22282ff216b035c09a47098e121a5a859c33b06b93d4e7a9835ca163035c7e445978c16182428d8596a15f14842b050518ade03bc82850ad810e04ca855c30d0db142a62bb8d949c630c3471850a7819a047a852c0f519c5428e1ea85850aae08ca850c3d11d0915b619b84510ada3eaa84fc4e90e11382619b8e08a13b08bc14a509b80de109409250999906342c0858d2ca12f043c6964815861a112c40a506f821e31b22fed06f190509a613485fca12b039412d508b8896403406b908aa0cf419c6665093861a38c47a6c64f1e99001e00380b0a123132c2984eed8b123bb4305508f889e0cdc79880fb0ad94236199907ea1173dcc7e4425184a20bda844c6810c8917f6196826d03fa17f2399c7330c9a4032843cda91a7a0444652508580ba041a386c63b0e19420e286860a9c13072c1088e59013e14347048ff682eb05d471550818d8e18fa83fc517205e38267048faaa04b409439a507d87be366a83dc421024d41e604981ee9c6f106471b507781ea09ea83ac56f01de0a7a839c4511d1541b605280b8a09708bc8258e330bc641b2807c325201d17b618085ec8c0f167c30350718d220d42837ccc9016633b2836c22f1c660cfc2f28586a0d70b441a45069a06e40ba833c0b319113f1e7e382fd0ce6413a832c49104c509c60e98270828f11040a35063875e146c2735061814a33b281dd03b0db1417e71c80ec82df05bc12d505d8ade3a0a6fac0871be9416e0e38511040d416617481f6a0af0bfc36c505586de0ee2829c0ef052941462b68f489e6b3d2479a8148a09f1a4c1a74e719f5639c47fb504d85ce096a825c31702ea157c12e42019c1619dc1008686a05f114481746218c4202e2824c1750abe0982720ce410cad411e81e8348a08b0ccc0a54f13815e3c4a820c44b061a410409a4f438a92108c7a15043814a0ccc81550419ca6388a2d5c6750c9501e603c80050b5540fe33b864481bf037c0708020a07b38340a2503b9c7e0d3a81ccf55206f38341a7503586520ad47f98f54a06702940a2464385de0b8412e4233846615122cec6430d3109c61d784e6846308c40104201840209c40a245978b3a165a310c6210d313c367238f0d05ed09e611382ef04f205e410d50319c7e0d42817c0a50295406680c8262a05b3fcc745453f8a7e11c2291c52308e1165e2cb8470a057113c0a550298a1a14ba813c0a519b91bbe18085f70dde1cd416b90258d360d3a811c693200540861508350a03f03ec2278148a03b1cd434d90029f4b13cc7d2501b88963f32365c6cb0896394c7e6458788e2161c0c68296a0330bbc0fb45878b0e1644238500f85520d2213fc39104fd3b3e1c88ecea003124c1ba4f89866a3e227ffc477200112062408ffe9d3f0c1c74f4f57860a3d5a7b6c3171ed91a8e03081028bbb00c435144df8bba137a0e4c15703913e361848fd89e9311448074f3186623d2266fc30d19bd3b7e02c8f309b8f12146e34e5f88863e32717c39d1dbd00be0178e5e8e170c04717406780ce1c2a80bc3371c16381c228900f029215bc077840e9fb311247ec501588920d3471f8fd8a02739cc77281eea0231cd434d8e88a01f0cdc2ff4f69861a112c323872b026a3da4711500d8886035c1868134a017060c75b4f49889a3d227dac44d065615d47da9002a0130bf41a45007888a3f32802c4511c16381c0a4826f0bfd1b6622486d8a0070ad41a84e27865e0ab407a81450cae195433c86851c4d3a1674281489ecf052c69080b89eab113c07b81489e670cfc7994f3786563d9a715c3171eaa0972670c3011ea1337e22581368b1314842c486048493029405b406b80d60cf41a18a31120202941a08aab06460ba416e80f5028a194c32b867b0c6e39a45768a31120202940a88ae3016e01f4044814113be03340fb816302d229dc1528229060e092266ec0f50289205609b864f0e6a17ba1e1c449010e051e05b86330c6a382c35d8f4f029501ae0a3806b067a2b8c1a18a31120202941a08aab06460b7407a81450cae195431b8641016e01f4043898102820334302858b15d63a64091842315c9051e035833d068628c448080a515ce0d0455580fb05d6178408286050ade20546708147078638aa40ac41915c901ae19e8ae309d20d0c5188901014a0d04555832305d60b742f0850d0a36180c2908ae9102a2b9c22780fb0296195c31b861f016e02e4296807d010e01ac4c08141020a3cdc1e483c519ba337c13f8ce0902b240451880a5102a0f0421f4815902a20441ea8ae508e2121424685f515da0f242e88aeb0a92))) (q (ReplayFast.packedGroup 6 0x11c3568eaa808f18a46778253008e3332314c0610cda04647688d0f0c37099c73640718b9a01c46b745dd8232343a23fc1131a6901c62e68d9b1b5217246d98ea9191238bc352861b0c521a7c74b802923ba11fc83e81a7033635242ee802d02ce35740ea8d0f047a012c03881131a6a1bc476280c120ce368c35183ef09593aa62e691d8895b12b475451dd8b9a366c6d4839d23b732248ecc1b31add475e018862a87c70f8c68b458da3ae164c2c68b2aa3af2ae42c58ac0a3a7474c652507da0fa36ca8eaca0309f62cea8dcc30f23720d727a9c3111ea5474e1c981111baa3b1469e51d186de10846e151cf862a17e28e6ce311dc605228e5cf571dc63d52728ce5106a1472618084f51efe43ba893c305026943ee34d8350a15b1124856427f809a09fa240c31f224d00b601684808a3f02b487d42718a3e09c2332c0590cc91a2618086889f9f11447e7473d86561cf2513c331144d470e17f91c282eb121c0ba51c786560c9c1928a2ea38b0c2409b51c39e3e04da8e0ce530bed46fe1948f549c0b3da466f82ef1c0941160529044a37b01941c650d3898211c2022c04506ed327e6de8c8d21a6327a8ddc457071946e617382dd04b946de1bc83cca36b006404a4017802e002404c501980de04926e8c2ff026d36f680c8dbd07263742869c391192d40661cc839f1b691c9e18090d286e31c9c73083708d83383487746998d821a62022c045203140561849014a3670c6c2b085f8a3630ca41a751af9192407c46951ad803a04028d5c6471f1946a62478374a34f0ecc4f64e0f8652383a76ec5e1045e3b7280cc317007e010c80c50719c1641c28d2c2fd06021ed28d1ce0b1d1508c618c81291c8e08c417b5025860240942f64ce199c20c0431c51a1886e0f328cfc2fd0602230a310c62106a1467615688eea337446c771901e83fb0ccc0fe51999f1a38fc87750c3811a13dc8618f8c8b57023427b85aaa32f0ccc7aa4ee79f963b9c7cd5195891a141286fc0ef21bd464e091863d0c7e1a04323827b059e42d2341d077045245bc3415191883a03dc8768f54a31f15348ac4e4d9f1239347d25175866245d20fece0b0d021a1c0a281fd04ed463615980e71a1d3f162468fc50a01462e094905ea2e70cbc8b95189867a1822756c5151d5a11c2003c05b000e01ca750c2c103063a84799518789ae175283cc16b20f1419e8338cee870b0c941c2453f9c7214fc21f43c3866602941e14ead9d5a006c0585185878a3a1a893c4ff0ab617e27bbc32f1eed04e61828445027140be246856a818f03d4893406380c6031a346c0a51ecd08fe19a902e83af0c0c0eb8243047e1a3286fd0df0291460e2c98102a3030c5489fc339227d45fe0ff8d58a2fb0bec125517b83d60892834c2fb20d145b617d834e8bdf0c042f74e5b9cb645b28bcc58507aa102a8bbd1051de93a6e25e8e9a9f9303647e45175a0e615dc8b9c6550d0a41da8b8c425024d45be0e183030c2941de11482a520ed45b618385f0a0170b0480550d7866e435a8b5c2a5049545a60498140a2cf1cac7d25051867e060c19b84512016414414b51659d2615aa8b1c2af20623d5a8b0c31f0aaa17d28afc2a31fe5457618f82f6870b0a8c1c2515b83de13842488500a2b30c14888911a8a2b006400980b0898f14542638530a2af0a9413d51558a9a3f228a9c6471ead398e7318f56a22f0c3488b512f867a44ba104c21f06760c4410450ff866e43fa11bc237052d382610e8183067e38228a8c21d03060cfc72c46e786561b9a77fceff0ba9453e03981b69ce3382c7038e70a29b153c22180d91ef1452e17d9136a2930bfc1a7503b85fe40ea8a3c3071f49451688d8e531cbd450e1578f1f1ead06e60ad815d037145062c985d4a27f0afc1ae511181ba444289ec3112277088c89651398a2e363a728ce510d2144de19582b10699047e059811ea26b382c7038ff71f56027c286821aa26706346fb513186760884897c2c906b9181e1a08606a25b0ce415e835c9fb312cc23845ab9f3a16ac7ec512b8a723f442d25129830637da892c69120113dae19f818304420af489286590e823d247d5856f0a1a3daa892c2bd04420cdc2288ff70292027c07791251e65449e19786811c1609dc0a28179013e0842892c2ef201543ae8758648a2470c948044fd59faa4472346c68d0e6a17aa105c20b1d4139467058ff68413072c728873b0ca639c2102c20905ae0812890c48b03e53f5632787351c850e167ea8384a23f121c2b5511d88963d5a88dc305088a037409a5119864a0d32728c30d0896191c3958e509ce30cdc7385117a156394c7d2501f865e407a728ccdf1ca217ba88ac56f1f1d3dde07d844f04f63ddc0a451138cfa1952867c301219e0d22888ce630495443e2288148a21b00640058096a217135c2c783890985077617e81dc8a471474291510989c60f32883c0f51a59441600780050131440e22883370291401619b90049fef0cdc7fb470d8e1a02e2880cec11d2943fe1a68e0d20e543f627a8c529a43108c6d441779a420512070c0e102ee0982373c6e70c0143ee0e883b09fa7057c0ae82129e273c4c7e950f98922140a87bc187042942ce18790b2a1eb08bc2af85570b0d3b862f28ee0a1e7147c29284709fa708547e9818b004109ce19884511e9209cc0a44f978636) (q (ReplayFast.packedGroup 6 0x1360208191031e3004026829d04fe311417a825904fe11ca17ac4950bc6177c2b5429d809a30c408b81111772198c5e7404d808206441cc849f009a3b3424f8e67184906f62f185e12191068e2dc8e8e808301040d18c1481cb178c2f085a30b4a0fbc13381e8808301046268c2500020b9417682f1034e06f426b84b1052e03941ae81a59d322af41548aea81cb056c24580e51ce606920dec15b091603940d381bd184a17942f18c6d08e2301417682f1186e0e4c14e829718221ff41368bfe853b30dc1c9829d0b9220dc62583df18b10a7661b83930bc617842d185a507de099c14e81e98e4a12b20dec04100022e140d38b7a81cb17942f183691fb101062098e73000213140de866b008201347678399093e0bd402bc399009a3c3a020c66b1ce6000426281bd184a015c0208bf1184e12840728ee91c3a1bcc1e28c2f042607a217aced303d307a461640e5984e3b1461940418cd611e41cf80410d421bd4268838709362fcc1e28bf68083309423a8057184a19ac26685b70bca177c0ad80410182047407480e502e205a428482f5187a04ec0128b9685eb179421e82f506d23a6c62345b7873e11e424e84d10dea1bcc3508e1d1dd22fe47178bf4899b0e7c23c85e30bbe12542db849d09a21bcc70e8ee90ad6096426645b7892a179421e85e305ea177c0ad819306d23a6c2db82590ad519ae61285e30bbe16bc2dd90e318b116de08b8bc0899b045c5d84475823a11ce08b8bbc882700045c7429d823a2fd20c9c11d1871015e000805716fa2f340898c1a804b009423a8fdc80af015c0d38193053a2f2402b8193053a104c41e81e90b6e127414e8ee91c3a1bcc10984728827064c02b8413053911ce0888bd6882720f40f485b7093a012c7578e1d0de604445ec8bd71da60e641e28bd083d317942ef81e8853b069c0008b8516f22ddc2db8473082619ac5c484b917021a9c14e44138cfe387437985b7094200042668479082519ae2f285df0a562e1c0f4c1e921f111ce33f8e1d0de6128400085e50bc6056c6368b7f08f21a942668b8106d211c42488b870a560f145c4419380ae069c17882ed052a00042f185e1032611cc5c28b7916ee2e2c2508ed5097a387463685a50de62dfc2d78e8f170511ce41e8473097a19aa239c04b06d217942f185e102b631b42388473092a21345e48bd3178e16b25e9cbdd18ae16ec7fe4bc78942012c2f185e10872103c2d285af1ffa13445e78bdb17a62f1c37a4bc982222f525e3c6a11c5d21364268c2b15b30e74621484d87420e7c614419380ae069c17882ed052a00040c98c6d109a30ec56c8399073e309a56cc0010d4e2e02426cc6f0bc617844268ad9170a2de45c58b7f04d6169423c85af03012b66088884d8bc617845ea8bdd17a22f3c5f985ad0b4a0fbc2d7817f1d961a920c9c00103262de441ec111178d064e0008193096e2e2c335c11117b9064e0008c6f00ae069c17882ed052a130c0c9826b17c5064e24c81a700023c6433586ab03260fbc41e8bd102222e0241ec00102fe1a9c1cc8e7318751a9e0008b850722104e7398b7e8327126478c8e1d0de6115c0d380010bca177c2f085a70b5e31045f18193043a140c0888b8517122e1c109c4750a5613320c9c1a700022f8c109819302222e220c9c5e10826064c56044138a2e064c55d42139452064e6268399171d015e17882ed052a000421c815b037a122c0c986a70932135c25784b30826316c63782ed05e20a546008c0505e60bb410985e100ae2f1c5fb826f07ee20f456c851715a5015e757866b0d56015c5e4483d945a28ac2ba8a2e8d4f056c17882ed052a00040de848b032617942f18c6d08e20da40d2843906d2104c17882ed052a17843fe883d109a15f460f8bfb04d62f720d2c1a5170630e41c98c28834b06945bf8397184d06961c7839d1701064e2f285e30bc212c42d68fd708e100060d2800103261a9a5f7c7110cd11a9e73986a6976716dc62d46a78d4e0e441ca8c288d4f30e41cd8c26834b06b40d28c088327017c3534001834a06b46048ebb035206940c98e1d17de30042508ed517923aa437a86a11d5630441368eaf1da230146008c110b6e301c0008c03092e3a72000c001006e07e47638bb3181e096475a4eab9c3a300476a8bc91d2e3aac7628c049d7706a40d28193035a1bcc6048bef18023aa660384a11e5e16fc6018ed31fda302a636c5e50bc6056c1b3849708e12fce24f84a117e530ee61d8c2b07262e12378c3150be91ab6356893d09f62482356c4f709ea2492352c47907223aea1c3c4a109a1015e02b83f7070d1a7e19482fb04520d240fe86908cdb035c87590b48c1b0aac88c407181ea3a2c15290ec808f011c336869f0c1a1a940388c951b763b140888d388d4b045408d8d391e46344a306c0470cda1a7c1ce838f0d4a3b1464e81b30c191a96023866d0d3e0e7408a8c770d4706cc696469f9b86474c0d98d848cdb19b40d98039008e361408a8e951a5919b626c804706f618a63148ca5023631b2314c11d022e345a306cd851afe0e3c6bc447f822a31da038c071194a0e4c6e14071871e0e5c64a40478b9a36a402391db072e368c762847e808f01c42e684d9008e3fac64440478b9a36a423f85cd008e3b146d140478b9a18340238d5c8c1b17340cd8d6e808f01c42e68da90c1a) (ReplayFast.packedGroup 6 0x342384021801a0082072c30f0a11030615d8e7a807300e41bb406580ca03044e484f31395030627d84f5151d019654989cf09ee2a8a030c0430e3101362f285df090a1402023c2a921fd00be000802f17ce2fa41228bac805f2efc1218247176d00b68498b22804b017477a401582aa00bc620800117da11ec6258395002a316c1f885b5070100560238c55005e31046258395002a1784016802517fe039422b80610b4e099c146804d03d101860178c41008e3154625839500022fb460a849f002a0fbc25681af00ca009c5c7402d872a127c0008bed08f616bc2e584d118b21bd4379865f1d2e00b4788838317862f8c5d180c1051a0184332810717fe0fbc0ce8fe7171d011e0178c4118960e5424f80150bc6178421c804717fe12ec0b88293051606742e585ad171e31641f78fe71d961baa0b8c00d0bc617940178c411896011c5ff8ea5072a131400a82a10bbe10e462d840b07e216d45948b270ba2157c2a3849315062c7461b83dd07c23de411482c11571011e1ca800117da11ec02c804718b63f8c76584a8808f01640008bed072a127c23d84b701ca16bc1c381810de6099c74b804680cb00045f685e50bbe1aa4355865f0df21b8c0b881d50a56140c629402f805e312a02ac05f1de900be02a8c5b05da0bc421c8065186e00bc5f1840f07ea019c5ff829f04ea2ae41cd839d189a38545c7402f80aa316c032802f02ab05fc626402f80022fb461b8031002a178c2ef849d0b6a0e6c01781f91d1e31645e186f504aa03042a0803b205e0bca032c05518b600045f6843902fe313423d81551fc61bcc70e806517c6103c33f806717fd019602a817f02aa00540328199171e06f45ff8197182906f60008bed18b6313423d8fe30de6387424e804b02323c6430d8bc283330194783415580aa316c0bf8c4d0b6a127400a83a1171e0f147f683c718aa314c5d18213033a1bcc5ff8e1d03fe01440aa417f802a06c460a40559d8a2f8c02a8c4d189600540da8113171d01567628be3002a312c0cc8b8f033a2ffc250805502fe0e6c61b83c51fda0f1c62a8c531746137429581ff0e0505fe7628be3002a06645c7819d17fe01540008bed00be11ec2dc838703021bd4133865f037a172c62c802d02fd16e600a8ec517c6312c2ef85af0b7231640878f61178506667628be30226312a00acc25002a2e3c08e8c4a802b005460a417f9dfa2f0a023c4b70bc6178472785ad07de05fc1ca8047189900562df81b3189a0054625839b1e0e30da00ac1b3189a06645ff85bf184a00045f682e505e20044002805f00ba31045f183910dca30dc3338e210cbe097474880148b7f2e242df81b3189916fe612800117da11ec2508c4b0b7e134437a86f30cbe38747488ed517863c8c5f14b8983322ffa179cc3718a600045f682f305ca2e740fb81db234d2e1e7d98f63150d2e16157866a9707035c0994b819d122dfe706823e96fb0e247904b7b85de0b8412d4b7980123afa5bbc153090600c47c84ad985fe1832426c6911fb5211e17f82848c4f0ce43134841856e39ea41ecced22fe363a41bc33b043e3962418c31122611ff618490b48c4f0adc31347df866e3d523c4c06f01751d6619d8e648e4b0bcc392436b861e0daa399c32921dd1c9600081f08d4f035c85645ab861216aa352ce4102951a8608b8cfc8d1b0c047d2466ba37e38347ed466385823ef231cc31f1cd1185632390b48b77035409145b786661a322d1ce0b20891426826835c899f11148aa4497a2363dcc1f4446b824e190434a834c88cb46fc07b90ec88bb1c8c2e3436d864205021b5c2b71e290da6180903484ff38fc09a42618602403a0cac22f056e007e19c829480370b1c0b48260802b03a45e1400d892e1d6422e801508ca136c00f800d1062006c2ef8f971c7220dc3ef81291d621e24075808701ba2e4200dc831108211ac22e836b06da211c28084f318a2314c21f4015892e0da400a800d003638e40ca8c4118963134039827f171d006e006801b02521e243ac8831012e021c5cd44cd9b7a0e5c1d0839d1b6d12fe1c78395191d126e1cd8c98892f06541b484971c7231241c78c3e892f06541b48c4b071e310224ace1f0c5511e63998ff485070a0c7184475845e0c5c7c54473a3823e32229c311044644ba14ec29d215510f60ab81590c29104e2258f7b1fe90d9e2a3904085eb08a48ab429d810e3d02142c32b06990a0e7298ff484b3151c0669040834701f440a419586ce30d461b8e3883270a14141418f88ae11842824173a1b23bba0b8c47b099d015e2c7840a809b0fcc5f14041861a18e47fa402f9d8e39840d140258bc6178425f828b0b4900060008041032a009414e84c118da00bc0268ad9170901361cf839b170500be5bf8c2b074230a2012c04d04b2056c020805702e205cc24a84910326104c0c8818f032a30246008c0f181600bc17a8024805f14ac1e28c0c804b16ec22986f50d4200bc012811117523af45c942f580520bd460e8c1b0b723bcc76342f59d6a11d20c9c193082601040c88c17023a30a20c9c413009a01040c8815b092e015c0c98c18853b013412cc041031e301202bc5e50bc60da4869404d8082063c0008b7b0082063c0ca8c090082063c24f8399009a125c63684bf04b2015c5d98ed30bca177c2808c0a84b301040c8818f1801)))) (q (q (ReplayFast.packedGroup 6 0x542017c09708be002c0af801d08de058425d814f01c615ac429835b06b20d5c12082f70bc200bc3f887e30fde1df419b8451028e473407780f5003e1f5a429c4bb10230b243f3c15d0016004c0ad914e8c2b112c8e5401f82ba058400f44bb8c2a1f8c4e782af05f612ec30a80970026007443387610fce21ac7d0858b0202161c30247e782ba057c5c090ff1fb61f143ff88330d210d9e06a8366897700740098103012e2044429874f0fb21f9c07b91bf1c161964348874109762e9c7a487f0974f1f647d082610fad12ee3ec83010ade2e9c3f88fa10c121f5c1a18ba509752e9e180815d02c22e042be8fdb0f721f5c1508eb6972315f417a485390a6273e30a881a90e3151c1254853812e204418382af10e20d44349872b1f4a2e144294871970a21c2408c7ef139e209443b82fb0cd51d5e114914c8c2b1d5c005801d01d2117c23780970ad618545c888250a9e345421088109723004c00e82af105a1dbc56788911f42040440580f5174e1a7c2b387d0959f114419482af05f605740af916d21fe1aa4348880b0fa220ce19f91348f3b0cac3ce482d86521e765d88e5e8c2b025c30a4757812e036430ac7d90fde0ca422187eb204a1584279884e89770ca45d69046828f035c06c877c812f025c5db83231f363f2c190861500160074074814f028201f4772879d028e03643a9800b0026006404c8073102207ac0378c66828f151c03e84e901b2051c3ae84bb0ead051e15782fb06460d2415780d906461a4c34a867b0c8245f411487dd0ff220b419f81470f811f76037907a8f3b1d8440d82af05f60d2434b86370f1220ca04bd10d0bbe11b422f815f02b6054418a8faf0a0a07bc04b83570482391a3bcc0ef220518563ce861517220a840ae81610ef2164c3ee82968ef30a843eb8779062a2e923eec79d0c2a2e4415082dd06461f743228e0b159e05747d08efb0fe203bc8874b91976e3e6c0a784e90fb22e943eb8fa1067e1fc43dc84511e6e1faa30ac7e30f3a0a840ae8013003a1f9c30a8bb7029e0c8c0818ba508c63e4c3eb46158efa1f8c3ce82a10c2a1f743228e0b203e1f5c7d087df0fe11f763be87e30f3a0a842ef815f02c21f7417b90b70fb20ce4567c7790fad1f763ce82a10481185616e82f9062a1f6419487dd0c2a194a3eec44f02ba058480f814920a61f5a3cec00b003a03a4005801300321f8c3ce83211f360504772874f0fc202640f587dd00e601bc1b78c7e8f3b1f8c3be80d71a1e1e7418f80978016057c0ad801902a2025c1ad81ee8f3b1df406b85df001600643d1874f02a202540428355062a2e44723477997721de43be8acf003a002c0718013020203d45d78cfa8ef32b3c1208bbb0ef21e043ce8bbd984a391a3cec013003a040407a83571a451de65dd8acf003a09040af801302c2309417b8bbd0f3a0d0c080877901ea2f2c34f4bbd85f643fa5ddc0d5003a002c5dc80e3159e343a5dac30522852ec639a8ba98d3645b2567c01d002604045674ba5854a0aa43ec4acf803a002c5dc80e3048205740af8161159e2e9417b82a505521f6407a835719f12e965d8826b17512b3e1528bb9175e1df2120c00b002600740948bb901c62b3c0808bb504821df407a8ba5175f035c3f14241803a004c5678101184205740ad8baf04822f141358be4975f2ebc1358ba4976b00740098acf0202002c0948bb901c61dfc3eb80d5176a2e9408a8bba959f0bac0ae8013003a05845674bb9801600740b0815b21292ede09485df0642391a5d9c0a50f9d2eb605287b88e5b1a44213872c973b01bc8b84b978f661e8c2a587b497270cfc0ae815f22692e3e89a86909717383c1a847af82ba057c70591bf0f5e2e2489a87b69713167c7414b1d86820cfc3db87a1014a3942567c29523060a5a4e7c7ef055e2092427c7e10a9e213a381c797010a1eca2cdc59b0c091be60c18e7a8deb0224043895c8d5b1ab445c88bf09e6230a379c4bf1915003e0078005012d1bae8758e308dcb105c85e46e39fe60522355c5d9088619ba219c44901ae2e0c1b7864b0c921afc36483b708660f9a354c329206e411233fc69122d9199622090dc89a31344567461b814a03bc0a245bf814a40f2268c8f909a216fa2e5d017086e3f3a2dfcabb158a01bc2dcc36f194a00e46e1459781de14342b645958b3616540834587878a10422b0c3011efe0d3a2a0c58b0aaa059430240ad8396024405683b08a47108c15a866c84ff0bfc13f88468a370bec22591428a133e6c7e584a92329134e876814889a32b3c2108aba89770dbc2108d1089730c6c2fa449f8c12127c30544b785fe0ad4256cf1f2169125e22280dd092d118e07b90a082cb148428d81068097009c02581651e3109be137826b1aad1186695826d1a3d065e23082bb045e118c22b819689530c7c8b084811cd213f4083449f896e39a427080ec88e303541579031026110ae27084b9020d0f8605a8df3026d0f7618091b0870f0c047a883839c5a098201fc03f1dca3bdc24985f8801b003470b4381801a46ca118c00d0461037e00680de85e700347894293801a43d2146c00d21e50a2e0068522848b00348574213801a3bb20f4c00d0b2d07360068f0c837b00348254199801a134a0cbc00d0b0d0606006856082ff00347ba4171801a07320aac00d085503b600680ec820f) (q (ReplayFast.packedGroup 6 0x3f2c0dc47d98fc61e9441181b9176e1f643f087e310421e9441181b91f363f2c1908bb700261ef41128515014a42340f5882902820d043fa8e6d055a03d466d87e784aa0b2a3f1c14f03711f863d281ba8fb30d0c19f88290f5b3e0c3fa41b99e1206e43c087d9221a1eb466447d9810e205a3d6cf0903721e04410910d0f5a39a418f87a7010a335c27b88168faf0ccc3de47ad9e1206e43c0910d08da117c2828817043a021c3de85150fad06e688687ad03711f5e0528cb28f870cac19387d48f8302943dccdf520ad11c617f84708f670ca481d47af82ba057c3f0881710ba215c42c82fb226e0ca483f869110661f0a3d6c46d08be3ebc11185048f4b3e5c01741b982be056c18a81ef03711e6644284d10aee21f23cbc7bd0ea6208483f88288f1b0294720477f814a2e2a391c2ff089204d2385c5170ad91c0e0ae831106ae2ffc5fe8e468df305840ad831704b51b9618b82bb1771160615a85808d0705840ad8f048cdb0f4424b466985721be230dc16102b6172612e825904b5160615488088ac721cc79888088abb117c23782b905821592256c41d0af2170a189c0f50dc9047e17f84ac81c7329469e810b1a2d026604c87e701c60ae4163876d0ec2108c189875081c7038c22f846f005e15a2071c0e30132047c3b644618fde0364433411f88c2047c04c87e705420ca43b08ce11f961dba127c0f50211047e04c81b90ea50426211866c81c702c43f340998fce0264058c2c7005d02663f382a10372038c08480b10132095408f8151049e1e943d683871f961ed2127c1b902a20a8408f8255019a304c0af855d064a448c34886951c1619042c085e1049e0d0c2b190270f891606233846f0b4a42a44358563884603d4091455d8ffe0ca46708fcb101504c60428130823f03343d9880905fa448c19286910d261a5470586470c82157409d88090026007408080f5197a047c0a2455d8e0604c43cb43138026007408080f51a51026618981090636002c00c846101320502294c5c30e460d42230c1b902a10c4e05887e70212038c150845f08de05840ad856304c60c6418987b30f4a1ed41c387ac862740c418990070efe1e5c3cc832519c10c4e3c6901b10cd06ee233845f02ba002c009815b00e6136c0dd428786320502058c7e70212038c0dc8823062606e460987f501620334150815f065e03d4091863d1c1641cc0a28829014a17843de8343049d02c60dc87f51046117c009801d08de05840ad815102020c6407a82630ac62edc0588f83105102c60dc801300320d0c3de80b11ec9042607187e703720b2a071c7e70572042414380e28627108c40d42878372004c00c8287067e02c483087bc850f06e43ec882308be11bc5db88250aca152c6c940e383721f643d3800b003a006404a878101c6021423041098fce0ae418981b902a20a8422f801308de00641438bb70212159419483490d2214a45cb87af01621e840528ce88a5306e40a88bb70212304c22f846f0aca0ca41a486911c1614a409f88811c8d14a619485290fde33843f14529865205740b0815b0a5246fc56788771122167c5c4829f0c361f42294c54b175e1c2a143c2a100260064191828705120d0419f8b1d201202c434886931c16381c2948ceb0a6f02947a487d48a53004c00c833f001614a404c87c3011201cc3e0806f18bd14a60098019067e02c41a0832304ce057411f87f1237e02943dc8b9f19ca03cc8b784ab1e3214dc33486e10b010c4e3f382b905421ecc294855d0ade0ca480486911c160c4c1a0833f111a08fc3e743138652382c8df887302ba058414f831301de22340a28b89176515762ae888d06822edc22f846f0aca0ca480486911c1646fc439859f10c636422aec32b20120c4c34845298fda002c00e8019012a1c0c3cb80e308c3035465a43139c1608fc5c987ce84df2e943eb82af0fe906e618983390d06118416e816102b60b1412e825b0aba14a40ae826f0b9206e22aec0131cd9118634182c308de0c4c19e833908ce1694294815d0aba09be402826f08c2348a137c27504de354a402cd6d04de34aa2aec013235914a634181b90a52119c22f84da8a530c4c16e868302c2056c19c87a50586097419d87bb067a203c236846708be15742948805177e140c6c546838d060c4c19e833b0672203c009801d020203d43dcc7d5002600640588f650ee51a0e18987b91022007418983390026040419d801901620cf4191846708de169434188090fae1d4405282b306aa339a341c15d0d0602946728ceb04ea3362341c5db0eda1d3c3a485770d051ee619c833b0f761ee4009801d020203d419c833b0f760a941aa8d2291132eb43f0401f81de007a440c863181d0c4e60a831283730b0c0dc431382be0584189831511011dde22f846f0ad10c4e4448ba70f6a0c4c3bb830f0f4645143d64ba7974e22225d6c54b10b12e9e1898ba7175a2eea5dfc80b09ea20125ddccc902b6076c6a34baf998e076c6a24bad801646d2444c15f02c22202431c86311121fbc2a6886690c7218c3f185490fd9218e2a5854f10c52e9e6c6846d08be140a440cc1305ed1fae3f5887d0a9622024e7c76d0ede152c3a7485388da117c0af815b221a14040fb47b19cf21f644109147102d1df620291b689771ec42fb885684830a8c1a841478ed202943e54097825e) (ReplayFast.packedGroup 6 0x7bc60987d901d61d4c3b687690f2e1dcc0ff8101220e1d42075c14f221900be017800b037500be005809908da117c0af815b005e140470040b19d1638346f8404b85f61eea00fc2eb0c15006622385608017002c2b3801e801703ac025800b10522244442832906020d3c349872b1f4a2172005c01f043a03ac025801f027a02c400a82a100160cfc16580190f5a208a00cc451067e0c8c8d2834f0d22381c2ff8799008e0a243a8400b820604a422f84670016057c009846f02c200640e6823105f204fc0ae815f226a0cdc348872921de1ec4412413f82ba057c3d39135109904f6075804b020604a422f846d0a06007c233800b02be004c237816102b600640ec8015039a08c409e813f005e15940fb8d0f1b6635246668daf048e076c3d141f782c2414413741039e121e043d388210ea61b2c412404b8442007e00f822301d607dc025801f0206158a0fbc04b003e03ac081826b03ee09a43de426b8096007c11187f484d303ac00f804b020607dc3a980a5009611bc22f846d08ce3ab4009801d020242920fbc013003a0d6c1ac87e10e060404610826b17bd040e19481030ede1f4440580a503af37c407a903c82070ca41808103084e110c3b086a90f89040e180834f0d261cac7848561204a13a42a381f702761a0c01787eb1f4a2222025c267003e0754075815d02b6075c08181af0aba0ae40d888631aca32bc6f48d5108f6128402541ff8bc20d04723410382ba004c00e816103fe0d0414a82970b3e040a0ffc45f08da075c00f80eb03fe053c2b187c30a0207dc09d86f904d21f3c3d782b50fc636bc68784f308c109a63b7874d0ed21d744e78301202243820ffc01f01d63c242b1835910a5075e00f802f05761be423680eb08be1b9409d850103ed025607a82a9208d007e075846d08ce117c0ae846f1d5a08941ad835706b209cc13a876f0e921d342ec830b066602543f088591c8e1dcc5ff826903fe1d4400f856c812b17643a4800b02b600640948beb184202543a28b9b0c36075c3a74275844a0d641ab80eb0016006413a83451c8e04a404a8ff917350d163d087d108da117c28190fd0f9509d6237845f08da119c756822506ae0d64052827397422e8c72341d983b208940758343067e20a444888850f6e203c07a872c83b3076407588250f4e0c2c41083a720e6194c8b3881683b3076407591a506460d3c34885fb02ba0d140dcce071c1611440dc814883b303ac8d28323069e1a447038e0b0bb611b422f815d02b60cfc28184bb0f6a202c228900502923d2413982750d0e350c0ec8d5a897703ac8d28323069e1a4c39582dd097617ac7d284f50f5521661ab835917791f563208ed683ef057c0ad831d03ed06e67c28f4881d7051c07583570ea61e943b681b906821dcc3cb8768837303ac1ab81470ea61e943b682b506a21a440a88e0b05ba004c00e8751020241cc07a87731f960d0c7348d35059609548bd836c81d703ac1ad8bb702a103ae0758147176e1d140dc835906361d4c3a783510d26191c88d87608373177c7238c2101d7051c5db87450bbe0a843ea875304420c54111874d1c8e1d2419981c3061206e43a78745001600740ad876101d6446c06e8b750c8a3ea45d541b980163f840dc47d585422edc0a3815d001605841a3885903721f5404e876d052a0aac3a848598ea60abc3a7416d82da42e242bc301008d000e02780750005213e22280dd07d1212619085f89083121c24285f28e5b0ca4877872d239120ce686810b190d0bce19f82f285270aec1494313865e0c4a40dc2fb170920462228b82899f037426744bf872e12fa3eac31b0fa9202619c88408e4b0b9439241d783b6075a134c1ff04d108061968200900b177c82f48038bbe462a13cc2e704f10dce16783728fff0c547d342f39fa60bca149c33f05251fe61938fc6808b46a4022438585f60e123f8c2ad1e8d06f615d81bc82eb12140ba47ef865e41da0f4c34103d11fb619e82188fc3057c0b085e1067a0bda3ecc5df22b91f5e1a182f68bd705840ad85eb0bde151c223825d109d1f560b0815b1f451eb615c87ac8f770ca48af901e8f2f0ad47c18751067e1d343bbce1b1f591606151822922f9158e3eb87968a6f0a8c80a43cb886e0f2c2054515888a0374158827e874f0c8c3fa833f06821e5a148c3050db106e60b0815b1e01051e3ec81b9176e1e940a38343067e0a24268887d1f062212144c01d00260cfc080846f0686119c2d2858106a21a4434a8e070c820a2414883510d2e1ad43488e071c163eac72890730a1a027c40487f91e42132c212806f05370dfc1d342918ac6435c7c188028513223440780f5213621220a3c01d002606e45db82890682040428a829109a203d40a38ce2852306e41448f9b09d21f643d28bb7068216043f0832106a21a5c30f9029003a004c08085810a2a0d1c0ae829b059609540a0917b1a5a20f4148429b82ba35746d88cef1a6a07fc148c0f50f750a263ec83470fc2151c0dc8bb706461e941a287cf056a0d443488e07053615bc14482910a5234d408985370c410a6e3ec87a5068e06e45db83230f9e0ad41a2815d0eee1f5414d47e3910a11440a38b8a8fab03bc1a886911c161f8c81987d48fc70d4434887799c161de23e7c87d111a41fc3e7477783722edc3ec8347068a0ae43d287770fc3))) (q (ReplayFast.packedGroup 6 0x176c34586c507e90a361698177048a21ec07b828c85a705dc1228451089e21ea0bbc0c5029e05da146c29d088a03141af836506c20fe414686d10bb21b1c449835907c9031614e8245018a207c409841506be0d941698783088a035c1f386c50d9a382c3278135059a3d52169c29d048a031440f8813082a0e0424f882b07e2209a14ec0c5103a0b4c122836506c2053c0bb887b10961dd422780f708360fe436a86b5083d05de8c4856f01d609141b2829d10f205dc07b8e850666159c3e9429d848a0fb43c9876708960a7442a43eda31215bc22785d906ca0d841b180f708021b4436b866f0cb6112c23642d3848a217c41a868907d90a4677a8efd06d909160628245052220ac40e80c510261d540378421083e159c35b87bf0c7641b2148c245018a1d5412280c51032176c409836506c61144148841f0d5e1a2c220881c852303144098421103909160a786b1048a118421a84490d721dac224835f06ca0d8c04383b70d861afc32786d905a60a442288892852303ac25d42458d6210d422484130522091442280eb1f5e212c27486e485230d7c1b283630ee214fc7d785db08a213a473f424588920d7c1b28363010e0edc35e86c30d7e1acc32786d905220b4c12287ed08a217aa122c451048a222c075888e848b0d7c1b084cb048917ae2f58892886b1e1c3a3806f0c4610d225dcfaf09d2221c2ed845109761e52372c5db08a212ea230c0eb08c2220c35cc76b0f2a0a761af836305391ac6417875f00de1ac421a453f818a1d7c3a3853f08261dc2230c4610f36112442d428d86ca0d8414646998d320d12233c54d068905de43c841b108903160bb80c5105e119c358c42110a1119e062882f00de10d61af836108cd05de3af80c5818a10d441f876b0d6221fc7d08567100e1f3419480f500de02940bb80b88d63031421a876b107e0d7c1b0856700de10943e683a5014a1adc31d80b88d57106441d46898842106c42f46838c263c5c0a0462f88922ed2233cca51b8618bc6ea4435886a119c062886088cf0314210883e886b119c19585db018a2184228835f08820d941b1868b0d8a0f9c357883f06c210d408583a488cf0314443441f86be0d8403783a486ef0ddc1ba800523750e8e037846a837b0dd48d484930be50316062832908a20e8c0de841f088220d43b1806f211a3d9c3e3809f08ce1a447058e07220641cc7d58f4901de20042d4c50d0abb15bc8944467a2da400c3f28f9710c9107e1af80c50bb60d8c1b284510d161ae41da84e90d220e8c0de8329069e0be473443a386ca0d8c23341bd908a0d7c1b0877100de06f46dd8d79192a06bc02f8dc31b363bf408d8d12837b21141b083a3037a37521d1c771108a01bc3178ca5037b108443440c58aba0314449868306be0d840de888b09960ad421283a321f61ada0decfa1101a0ca407a82a90ace1f4c1a886911c1605140528770818b1a0c78480c50379091621283a2837b0d7c1b2836106c606f4447886d0996110420f83a30d621aec36383b507ca13a42a38848837b0c842ef812906be0d847e583a720023e6c6dd83c50c0a12f429c85a904261292062cf0906523e5c7cd84e900f20d7c1b187f310da11041da8ba90d8501e619085951f363f2c24685df025216242aa8245037a07a4109843f07b60044062838d028201e411846838aba3c244258845064239a427483a70ff63f2c246835f06c61a0c1da844110691a0e35c86c31c161a6c80f835110760aac0de88428abb0d7c1b1855c8c4710843c7461b81b211aa209c35f06c6104a171c2eb05c606ea2f5cf970fe516561a181ba8abb0c04223855c8acb153424b45638d36188c7cc83488abb13cc7bd8fa48aaf0aac670428d851a1b441fc45418c8e42aa29fc75501d61dd2284c32103750e0622883371eaa10641c04503856a211a25dc36506c611240438f2a893f113c1b2836308321aac24f443586ca0d8c21a865b02910e0632a86d3070112a61948301209d12861808fda893f1b441c0446f856a3382236c747208a159c3bd4467888e13cc34444618896111c3c5445f89e63fd2209c4f3082510ae2bc832f01f63a121fac0d707cd0fc622783810dae196c19081bb06463d521f6c44f07021b5c32d87de87d70c841d3c34103750e061b2836101ee0fe21acc5470de10d5e1878ea68417060c160833f1d42082c10d434587d610a41f642f5810e1e3482242939eae422417a428d86c60d94337428b8a621cdc7d54289854a0aa453e4173807605ca13ac21d1e6505d626b81691c0205d471581cf0aae00ba139c33f04420af47dd426f87ea0fc4697426b85ce392200cc4f3003109a66978d3307e234c2123c24701aa03644c3424792de035c5404245805e14148b08500846313848844213891a138c01741ff88ee1542005c00b08550596005816483ef002c2ca41e9801612a20ecc00b0a1106f600585408377002c24f41978016065a006c00b0019066600583808303002c29f40df8016037a0bfc00b10050586005829282bf002c146415d80160a2a0adc00b048905560058212828f002c0f4413f801606f209ec00b1009041e00581988207002c0c040ed801605fa075c00b02a9026600580ec805f002c08340218016008200eceeb0be9004e087811b1a45002e005809902be004c00e816102b600bc0a3831f0f4a) (q (ReplayFast.packedGroup 6 0x150603780b8893f0cbc81343f58846213a1f8c4f3077509968228e8b1455077603b85c904ca15042b3849f04120fc41fa8f831faa191c32787351fea01941b181dd0d962b4a2a0c5af07e2159c24f43f1818a0c342ec8209066e0fd4322864f0c9a382c703873520e63d247d58e231fea128c26e847d0a6a15fc38a86e902ae056416d426580ee17242f58265047e42343298541167d09962e4826507e22d048498b3887e301dc88b83f0893f2d9488b8b4484cb01dc24f8077231209947d084530136183459f86cb13f1127e24f80871689183688b808715a603d466045eb94ba445c52645c9934601dc4ca84f30c1a17ac2e489a88c1b265403b89550a0e026c7d845eba11a259419d821f039639c43948fa5060e25cc16190b28b933a1c2b3850d12ca16e6052858989e61c0429782d1059a3862219c087084210ca29fc32f01ea12ee06b91cc8953053c233449f96ca298c5a2844709e61182236ce411fed119e03b8ae700de2b9c5798afd084216e2230c0a5016e18cc31a8e0b0d763d3c822443580de1c34865441f9d121c9c5314415864e298a209d06b040d029e10f80a687eb406c85589f887e32d848498b5287db088c7a943e5855240b21b9c22f1ed10a5615b83f4840729848468b6283d703d456a41dd93ae3e0c5054195a2e63a2a0aac6090b06055209bc31702d208bc2e440a9865637fc7c440a7858a42ca03bc137014e02a403b80eb03d6241a09bc0a9014e0c7c03b88a501d60e9c06d890711ee24d456c86930c8e42dc49440db8b1207a2053c0a900ee029c09b88a4814f24dc05389071266036c25440a7926e02a403b8453014d036e18680da826f07ac09b40db8e563e9448f40a7926a424c494408f809e029c323872b011d02a603b88bd0152036c483832905fa065449b832103ba10c41d385951f963e6c47b88d309d2070c3fc90ef00fa1a441b68687040208a40a1810511ce0aa412a8d3483bb02a40ca89370642036c4838077074e02c447b4195917a036c483832912660dcc8e440db829e02a60a880a901d601da054c8a5117a0fb449b407792720cdc03b88d312663eb43a1869b015224dc06d814f120e0d3c17d88e71f2e400c49a40db927201dc46989331f5a1d0c34d8337114a036c8a4890681b7229449c807711a624cc7d6873b0c8e036c0ee88e681b702a449b893900ee234c49985170ada03bc0ca822307e2036a054c765032a0754499893900ee234c28b856d1f5a1cec323872b0e8219647fb80a9014e023c45287430d363a2409bc14f120d023e062830d089638c409b8fa5017a00ac0474195927201dc4698337117a065448390ef0d22381c7d68932832b01dc46988bd038624e419b89331f5a145c39d873f0ada19e4077820302f20f944698939117a176c19c819511ce45bc11382bd052910063438227057a3cd21fac30f045e3da41b143f1858646041178339213a189c7b681891e050f9607a88f6839308bc15c905081a30c047a28dfd0c1901de49c81c901a20f9448383f1126e0c842ef88e702520fd449982af00ed0fd67cd8fcb091a177c19b88e705f60d3c3488e0b1fee027c0948505031e11a411883af071b10fc1c6801107b50fc64738907066e0bec1a786930e56247c7d2893287cb24e41108f6b01b723dc082910681a303140e488e703f624e419b8765114a0c141f28907069e1a443498e0b0c8e440c7fb891f08921c8c6e880d101b6000a1f2c8a5039224e41f28937070224d447391751ed623da1f2c20907e10e0618a913083bb446c49441c99272114419b81c902520c641c089370bbe3e5c49a8f8311ee0cfc1178e331dc20bdc45e81c103a2053c4839003056a0bf434886931ca21b9c3718e070ce6027c28680ef0bfe15bc6fb818d0316066408180df09d2098c0b181dc8703114419b814f120e1c9c18080470d2223dc19f822f1e6a0a841c083e51269072649c8337114a072445e830907ea24dc20089072332247a200cf97126a24a47c190b511ee191c1b143f583920fc645e83ed88e6247a1c0c2bb058a23dc0588906839303140fd83370eca072448382ff069e1a443498e0b0c8e440c7fb8381123e1c8c04580bd00050e066e884451251072610f90b3058a0adc49a8f8311ed01de3bb88d3039611442ed832903aa3944058835111ee1a44719833f1c16381c47382f72206180417d822701e6143c3438077039107ae18e8381126e0e9c2ca8fcb11ee234c7cd810501ea0aa45f08d350d3e34b447381eb04aa05021c0c38111ce0fb449a8fa111ee041407a82a9058e34d21f6c329056a0f96670892887030c041f2893505623f6c349872b07010f9618085d906523e8447b82a304523f6c3488e0b0d0203d413b814503fa05e404f91af043a3f021c0c69d06e7111c48f436585ba3cd21b1c6530e763d24881856f01de189a0e4c1c91c690d862c9862686bf163c2c2802e84670bfc07d844f0dc504f61ea8232803f1784305801f05ba04f421f84e31cd1053611482a7231d015e1c48057082205348d04359819a0db2169cbb10bdd0a76877828d83721a4213dc2fb0a9a1a641a641b9830606e2122c37304f500fe190803f06da010c7618ef7091e21220bbc0d908cd0316122829d018a053c0bb82d3051a1e4c1c0879e85a70a7412286890d550a36146829d088a0b4c1af836506c6) (ReplayFast.packedGroup 6 0x42043ee407f812a01242b3846700ee031403f899505fe2d14195813280ff01fc03b809508ce012406281c3065640ec3c880831349070e2b389a916d2415c323902280ff01dc04a8467009203142b3807f168a0cac115407f9f2e070c195903b12e6262403f899e838726a454f844922c5031606283210b2a070c1da8b44838703147cd84e906421654194838d056a0d4434b86370d6a187c0e1834916550e361948b69164e114403780b11cba0e347b38ad50a1a15fc54e809f06a20bec34886e31c0e03bc2ae8f48876b2d042288f83056a400c5c58ac30d22027c102ce0b1c0e440c7d582051e910e3622880b103922b521a4cb271072020a132c1c103c1070e2658425219601bc3c483b3075103161948f97018a2a3459c807f1625031619085951f2e0ca40e184511f96156c2aa815f007e099417d82af22da38443718691013e03bc703838d0bfe07a42b780c52266392a062c1cb00fe09d40624265952a474454141c3953e2d5c595807f85f60abc06c83490b3a1f72024c467012a01dc0248b3f14ba0c9c03f903b134501fe03f8b61056a070c5b082b506420e9c5698245814a0c9c07a824483870d445bf8b6480ff0c9c7cb8079153641a45b2404988ce012403f81c284573e5c5468995176a111459c41c3932a0bfc52683270267107c1a7407f8092293403b8467012a0c842c183a7014a075c561404980ee119c04a8049038608ac195856100fe40ec18f89651cd2145c2748132845701dc2338329207626a4233832900ee025403f903b01da25944be8203814a075a0e1c077012a119c0248f970c2e070c195807f20760d3c18f89650d2e39a428b909e838701dc2338049038626a43e08a628387119c19480951f2e01dc0248fa101b6089404d8413172a070c4b28a21137a14dc51541c38c2e02943dc897312aa070c4be407f844a13ba024c07708ce0254024832b00fe13c2099c709200501fe19583210bea151c73484e91f2e42345108a5722da1a4c35d86c70cca2902024c0950642119c03b8e6909d2012403f8a6316d2029421a8b2a80ff01fc19083a7020a39a427485f5056a0d4434886930d2e382c35d861f04ca432c2178427077601f41b687e71c9634d203fc32906420e9c52f80a515aa127c2f582030265012619085f50a8e39a42748f9700f210545318a9f16ae0bec22080a508c201f4044807f06da283c06681e909320abc1a486910d261a5c70586770cf61aec31b9045028a416c8be824d017210bc02480f1045618ec1da44f1a11a1f2452f808388a20ad48018e510d221a5c05180a11c16381c31b861f220618047a484f101e2144c28785710c461844036808301750e362ef81291f963e6c2ad8555031e1414109838d046109ee157842301b209ea33cc481020d19be15a877e8c4f024c010461785fe0bec4b94583968a4234526415d8b0605722e4c21b03a614120f0c08909ee07822dfc4ff09fa00ba2b0ca5f16821f044d244f1899213c4299451996ca3d6456943db887e150c1ed44f99c1a1c9a100c2ab0e39070e0e180a5064e0a8c1009124882b0cac20a44ef80ee026c2098cc883cf191c70241e583ca079c17b44c7a18242aa209c4130112021c4aa441393f202144ca424582660514101c56f0cae382c30286790d221434209413386520aa407a81450cae195470586790d0a1a4412240b782d2039204ac09502662c0c1948077168602dc2b38b6b08a202c456b8203141a43bc3488e0b1c0e3fdc3379102840b03bc2d44203812a11440588e0915ad02de53080b704062daa05bc0a503ae2b5c1948fa116ce0ad41a886911c16051407980f116c62b5c7d08b67056a0d4434b861f0c6e1a4433b834110ea02dc263808300fe18343338f19210608120ebc32903ad04ce04a8b63012a2d0c03b84ef16d613e40a789a70892021c0998a0d0136141c27b8cd6826711b404f833b0396087c1de8e710a1a18cc322856d0176042c09944f994c208fc3298647029e269c043881116a913be04a8077067a053c4d384ef0ace2982277c08705a3029405b80a50c6618d4863864705a21b620eec4510652006422383010ac240941a784f909de1a447038f8f1f56128c29a8518818b02c4566409580ee077406280950ace16fc2e445198a321bfc31345bf86560c0403b834f0d261cac3488e071c16185c2df8fa513f21cb47fb866f9f563d2432dc0ef013e16a230bc3010c2e1bbc0238ac28c2f011c4eb45c9968a1bbc507457f856a0abc54e447d88fa15462a887110c2d03160ee80950ace0c042bf832906020d3c349872b1f4a1724062457f968a011c7048ac2818b0c041a786930e561a4470384471f4a1584812886f16ca13bc27c8fab1e92011c25185350afe1b8430b4003818a000a31dc0c516ed186606286188c4f031436d4623818a1b7a22ac0c508a9185e06286dc8c1f03143074611818a185a306c0c50c2117ae15a82a915a9025604a81dc8b7f2cfc3778a08812b025419485bf16c2172615a8ce116a516fe1948301069e1a4c3958fa516823d4459c441f8d26191c85b8b38812b01dc20f830114ba0ccc0528b8116ca3e8404a84d0883f0c042df841f0d261cac7d28a4d17022d122dfcfa10b92293456183271d1203d42df45c9860212a622384f30e02158428683230c15077625481dd08cd127e52f849f15a9))))) (q (q (q (ReplayFast.packedGroup 6 0x178c2f2802e82bb3a0c0ae8fb8871b0e3472f914715fd1da61948b8f069d1d9e1958f708ecb022427b81de853b0cac14e4763a3aa13d427989f68ec313d427989e08ebf0c9c7f990428ebb113c3544759920a24bc07589308eaf382c3ef40a38396028a39bc5170e6d023e307808e8eab03bc3314753914e3f5449d4563855e158a3a8c0f90e050cd619a8a3b065a2aca36ec3011f01051e8738146818b0acc06240a3863a028a308c4452161079600081e48b1f110c36e423b86521842064c0c90475015e2c78056814704a4051401f803e18123a7cb0106de2baa37dc39f0df51d3627a8b508c230cdc1998a3a86a739d41a9437393c213cc4f442a782e2249a09cc08d04520a9c09c436586ca0dca14fc611140109e6741852703a315bc13c412d825a07420c5c33f03160a7a379c18d053d13367068732897f0c2486a91c48937327c37984cd097e126a3a4cca318ea0fdc64b47479b820fdc69b474592561ff445346e3861e1b8a3a1c45b08ae16b2350c6a118e91b0636091be81fb3e3407e473f857645022a1c11b022a473211dc54304751cee453870fa01a24aa00dc54700351b36159824a811f0ca474486910d26382c0a5808f0291183e194844b239115d619b857508c5154e307870f0aa519e618486cc8b0341cc88985808853035409184290dfd18f65f78552818b108c0624429885218f2038ce8b032a01c432985b30cf11cde07b856c8c4b0b3c312469981ea0ab408446798cf6095a318c4d7005d04f62ac813c8a3b1a4421891a288ab0abc71d916c84ff0ad43bb40bd9dc21a62045c0ab0c621152001c2ff0656176c4238693087a114417f84490656211c8e186b704fe1a4404580bd1c16000c0a54139860a04e42a69110899f04e47b984ce8a23073c831400b8822002c73444ed81ba15342c044df86863ee4304851d0cf10eb6186854f2236394c87041c7875a144427681c709bd185e22782ab01f615e47bb82cf0d6d15961e884170ac9055e0ab81590d0d06ee18d81ba84b305a471e861704b22dea396c66102cd05ce0b980e4803b1bc47d7848d062a177c19d821f0396304c00e85bf02be061c41b4723877e12922fcc31f09fe121c2fc44c18a4a130438ec3c704291bce64f84cd0de51c5605287118a1a1622352c4270d49161e2c585870e111c36094831d0a6d1c262c5860481ff0c5c07f4703854a1bfe37f8f568e031c047ab4429885238a21a2c34513251c0606a82b321d50dce15d83728b770abc2dd46ff81aa43aa37cc2e106b91b762a78fc884fb0aa413e425b85724272128c37f07f107460e886de832f08bc15c816904b643a47b641618cd2270207fc16909e103f62fb88aa81c3164c19f812906320aec0cb822f21461b7407f8ee1005e03f40b090e701c2008412e81d104a10f9619483e48deb191c85a891c8dcb13dc37246e985fa0bec45842638206098a372c2fd23320b5c36646e385861d62370c271005d1b7e19f8ea68d333e6c0c786988dbb0aec79346db9f1a284236cc2b70d3d1a7679f869c8daf13dc4d646d589f62dc2368c0f5055a134a366cf8d011a4352362d1ab0c691af636589988d73424c48e46b38a92254a095c30d0255166e15985ba87eb0fd40438089128d0fd67f4889682e31bd4456808d118901ee0b8807a87e315341fa4233865e08ca1abc44707e105d6163817484af0c142cd425184ae09420bbc42302ed0cc619c8356851f0cc43594063851e018a13ac1cb04e919a619f86688d3f087c8594197867e065a249c49322c90a8e151869e8d6f0ca437146b381f22e42256c2ad095905fe190817e8d63261425b8b108d573a3456d46998636040c2fa468b817a000a344c2a9108d079e18b81e68c870bf438e4611942a13cc50d45998a2e233a20fc4d5006700cc20f457791ae15dc46441e78e563dbc0f340cb812204ec06542378b3208da0f8ce73202607c2051c5df1f3600742df40a181460284308463b8ae20242314c4852241189e22d8e548bbb3b8c89343078c5232242ee8da882570c1c4ba40c38256030a311cf3b03e5185e0b486431c79003e0078ef48bd70b248c344919a0e35ac0868d2883eb07d424881ee8b3b3a4c88f40ff831603fc77d407b8042024403d459b845203548b545218a42166a008c0111cd901161ba849300890f560fb8604876b0c7c1ea85f5076a39a22c1c89f1226446c470457f87aa16fa2b8c12b21e115862b4853b081515767fd88a301aa239229bc5e103961f5a289c2b523390a2629b82890a262aba29bc2890a6d151607f80fd004114de15a82af14e514661548adc8a270acc53644e789ce00ba144c2ad05110a7e117829e89e3072c10e81ee89df361484b8d0a84a30004128433586560cd4513449f8712163c20844999b5234d40898c8888cf0f54207443584863532209c1cb043a104a20fc03506d910561ea854488270c7483c40918122189a1dac4ff0ad10e3657c8af11cbe29e21a4c1ef03e6121479c4345854a1d5a008c011000a03a2115c10d1a7908160a7804883870ad4099d031216d03162a685c6810701f43c4407f9bee06340e6404980fe0254024846700ee2cfc0418b61056a159c5b283510d22381c7a48519056a159c5b28e51013e0d44102869081072c9404189a308662d4a041cf9715363f2c2a38b5306de108406c82af068a) (q (ReplayFast.packedGroup 6 0xa3447c8e8d045e0adc03b844f01ee47340668146851b053c45380eb127a0a3432986470e1d10c618c89150d0624ac8e889208537174c2438164851b407c03b80eb029e1fb449e88a712760c3407a82ad021224aa0fdc2c70ba9058617f8522805713cc01540838392271c228816103f60a6c0e2808306021c9c14686910542381c72886b70dce196c7c7429b88a20ca417f834f0d22382c70391031fee3e3c32d860083f71144194806f039222c437482af22da06e63738e510d6e1a44286809f092d05860dc81fb068e01242328fb5013e3d7421885410ade0584374408389f20a6c04144f98372038428e809f1ca2150415788b0810706e4460808309f114762c986630b2e082a14dd003084a132c34886970b961ad414d44f98652285c1b681c9019a273417d82af08d61084502449781de381c88a912888cb11441a380491f6a1f7c07b881b0cb215b43a0850d1f1e15bc0b0820b139905861e7816083730cac319863703721a5c8104431865240dc81543cf804a0f3c7cb8a0d0862423c0e489dc88633e5c506873713850f3e1a380490e4e1d5c3484365869e0aec117869106ca1a4a146c329051a1c9a012ca091406106401289f086b710641ad4025879e071407b814f13ca0ca48df84630caa190423280d9004a22fc80c8497055210c224bcf97142615bc2be84d10cd22e044df4465889e03dc1e883cf038a053c4f291bf0caa1b4c1fc86410ca61b1c2328121055e0e4c01283e71f2e110c50943cf825e0f3c0958f971426062419b8333142a159c4df43cf838a280c88d86451c160f3c504919b0fbe10c64ec8fa114290f3e182911b0c8a10c407780f513b2164c20783cf09f2151c24b842113e113e616085d28863382c8818a151f423efc4ec89bf04520a94745843103f910ce19b91ca87633d0c312871a8547032421f41c59e1225344ab81c512b20a8c4ae8e870a1a253c265842507621c8430f9090876303ac4ad91890ade1acc2e042a3838a2564784894d12ae3e0c4a58895211a0a8a0e2cf09129a07144ae8895129e254c210845100de16dc4a382c90dc63dac6d48949054a252a151cf6b128d0716784894d0fda07144aa424181ea090428e82a286b70abc06c8464838b3e844a5844f1d16195436980fb231215bc71b895282971d8c50340238442168401184330446053c4b584f911b2294c7c6864b0c6e1e24523402388660884075802311b629240758a550112053c4b686c50f1102ae36386108047088c7d784e908660884011835b029e026c33080ab12be28f47c686450c96382c31b9103017604440898cca815701bc05d86350c8e1aec0558f8d20aa258a055c961200e292a011cfaf0de2123428283af09ca138427485df119e1d2c2288337029e026c44b86791f1a07143228e0b2206052c7aa80f101e6027c03b80ab07623f0c2b8862d0042008c30644338446088445789b9029e251c4db84331375168611182210b42053c457894713720fd4855864b0c6e1e244db466187ea02144b045a1829e1684111822109ea179c283809b19ae0fd446786cb12c1168611082230cc2299c46a814f0b42259a330c8d5137e3ebc274814f12ce021452c90070c961afc5279055148516c62838cd68b4326fc04288150b4226fc27d8a4e8b4313d427989b889f323644b580851385130e26186a1023a046c63244c398e234c408c8cfa897705c4042899c853f0a7c25d84f70e9912ee36a8b4a88bf254427a899a87d3255c36b8996874b3ebc3564359854a08a42a78e5a85233cfc2f4428386ae1a3c8a341df89e60a0a015c30d08be0a0c40a87290056382c0ab81490d16052a0b3c33f0b421bca05fc3370bb6108c184844501ae1ff4322864b0c92382c0ab86750cfa1b247fb9103219a0fa405f8085061212fc0ef82d9090600c405086610d9a059a0c4c44f01ee12ea095c12b004a0542095c8e9004a25d40c48aa501d63a1c551850d0896159c51182510256272a128c0a506663f3481f8eb882570624552802501d62a8c095833d12ea0c441118453225a0d745508a71054203d40848a96831300944ba818901ae2a5a0c4c451004a25d40c486451c1641cc8228a711ed6288a0c4d0ad151d04c61848130804b09440128aa111d216c455284510fd20ad43bf83510d2e1a5431b8641151e2a143c481dd173a01f41ac8aa2804b16c4552802514e241cc32a8641029e29ec15480f511d22a1480c8421152d00960c488e90b622a942288593004a03bc77c837f152e2a140378421151e0dbc1d286af1c1641143318a22804b009454b8421150900962d88aa522061954320814f14f623a41488121019a329427c8aa306da009469e429180de2a120c4c1891535016e02d829083130624128c14f14f506262d88aa5066e3d5432c87411e9215bc07b856d0a1a423c5388e0b0d22195436984510e6613e44e58aa303d22a5c0c484d708320f4412884c289f316c427c8aa48b63053c53d85b1064216541d38a2314e223a4122c2a9048916c6474814f14f616c45508fa114e20aa407a8aa306020ca437b8a9b1f7e288c05290468def2a5c0a78a7b0b622a847d08a7105522a8c18083290ebe118c82e8a228b63053c53d8aa306520ad46708a96879312742d885350dee3ffa13ac275079245423b5c1cb22b63912214c2b30851179621186d08bc7) (ReplayFast.packedGroup 6 0x143427c82fb14de3e5c12a8abd034a348455b44f988a20cac1a78e110d22027c7058e0722063d240778e4b0ade405c5be857e89bb242c211890489770c941958ac0896b2474211892288fb14d426e857b08f9125e705867e8923114405842a79cc6095a063c32f0d0e070406341bf837e12d40db41cd8bc607320eac1d509760a9a218c1d5086222dc042898488f32c5c3588ae288eb129c78d446b966a108c59144658922004e0098cf9022a340222cccc5196a043c65e4453913a2414849890c88772e1c68e4195825603540ca443186c222da214c36119690e8e4fe86bd16990e1e1c38d3b1b3a044464b4387870e34bc0898c84870f045408e8c7284570e1c1158115023633fa115c22b1a2d0e1e6d48d0f021e34d21b8c51312160aa447d4367863a45a21b0c087011207121acc13b0a3e037a15bcab512f21ee4478426f888603641ac40bf857211d2015c30d017e00aa001c7770005094619490711ea900ae22885db0055093e2798478849b09bc6d0419785ba416205fc4511c9902f60ec8b4b017e2b1405e8b4900da2bd4228814f132e14fc59d40bf80da2bd405e8b49049a07645a58295032d02f60368af5049a07645a58f970de23ebc5a3814f0a8e13a459d833708a202644cb842301ae1b4456280bf017909360368af5049a03bc07b80f5167e2b1419c825116921bc47d7848d021215a429c853d049d042615f859302124602128c24d00da2bd407780f7167e03d456285e704a22d1c0f1c2bf0b26175420781e30ba6121c21d916484a301b457a812b029e3f544cb424d825607645a5806d15ea053c4cb9103060a194c32390b5167507660368af5029e265c8c4856f01d62d240ec812b223a191434087ef158a3a347d08b3f168e113c07b824c83b302640ec8567149d07660368af5029e265c0758b4908963a1c286825113f607642298b4683b302940368af5231215bc743850d03b2389c56241d980da2bd40a7899701d62d242258e870a1a094405ec9fb04460daa036c09900da2cfc0ec8a4f064e02f45a382b51f6a2d2c8df875f0caa0b3c17e83010d0a1fc44fd8b4901da2b1205ec2b70256076452780991f2e2d2405e8b81169502f60ec8a4f01323e8405e42b781320764527806d167e0abc17d875e83b307645a5806d167e206c847812b03922b120eccf0b132e0d0c2848b49060201b459f81d9168e3e84562829b889e0f920eccf0b132e0d0c2848b49060201b481a8b3e817b0914562406d9e16265c0948099167607645a382b505362b1415b8b4b065633845a485df064211443bf8a4f067e01b4095822f1c6602f2036c32b08460ad406c82fb2296153439e827b074611ac34a857300da18741b885c6856f0a6c7468ac4853707645a38b3b1e16265c04c838716920c8414d8b4b0b2a0ada14dc1d91f062d1a0eccb3b03b22d241808f0b132e02641b08b4b0f3a2e04023829a86c302647d08fbf158a0ade1228a4e83b32cec785899706423e5c734812b01b20adc4fd84fd03b2036c5a542b79f2e04ac15780d90652026480486950c821f7458a41d99f2e04ac785899708a20abc194809903b22c5403790df093d0a6e0958a4f01c22b120cbc14f132d065609580d91341051e18b819681e70cac7db4099828e03cc03b80991036242204cc0f300ee03dc2278147013224fc0a79189114e15bc0ca88f91f4224ec126c41d085102660798077013224f40a38337029e185445340f381e6242427c824d11f203d419780f31212026449e81470896035414991cd0ade11448c4893e85330f5c074424d81e6242404c893d028e09342c982bf029e174c1b388a6849b03cc4848147013224f40a7875281e7026449e8147105a24aa04cc09912120ca40a380f30d2a45b2079c09902a20c840a389091f96151c49580d91cd213a417d86c90ac61b0c48a8665124101fe19f807e818b108c06c854d055e0ca417d845122961cf426986930d2a09ec235857301e619ec30e8029049a031424186fa8133051c04c80770de2151c4958419029e19b4453409989f203ac49f8451062a051c04c893b1256446c3228e0b22063a2c07788f9227e0afc2c981099df6066c2ea4099828e03ac49f917511f224ac19c82b30b5e0c143788315047a463c08484591fa2089c0778099049f0af414c4147853623e4127893f028e3e0c49d429b85362424095830f056e44ec45f42b78256093c49f829b12120d8c323814f0e890a6e0a3893b049e24fc0958f8311f20ae40a3893b056a24542128da8851b14842df424f8256093c21888a6849f051c49d828d11f20ab4785890901d624f4186824f12550a36146812a828f04ac0a389091f2e24f414d822f05760adc07780f700ee164c79388d51256404422185ed0bde151c7b686ac853723e41b08465127e07ee85187090b160b1c14d81fa88cb3e5c49e814710ae24221b0cf97127a051c484830100ee113c07b82b707ca23e215bc147056e24220a3c465028e24fc19b845106c2125c27cc14f114d125e7cb893d239a035c495436181ea03dc47c836100ed11960778147127e440c32986471f2e24f40a7873a856f0a3449f91031c161a4423282b712751196146893f2206382c3489002856f3e5c393893c851b3e841a0893b037624f40a3890906520ad4670892a828f053c45380eb127a0c3c2b388d50666))) (q (ReplayFast.packedGroup 6 0x17d457789f505be0abc2dd864301de402c52440ab9656070c57781e7151202ac48d41e7a23a1924364858f1645070e595891b08960c3419491bf0cd6206c3ae8df90ca60a845448a4913ea08740f340b7966a0b5c02580b715de070c59140b785ae012c5958b35083a02dc54480d5060a0acc07b91910b361bac16a863f166e19ec43886f0816f246c16b804b165602ae07b844f0dc6292482186530c8e02dc59b86f10a8e02ac59140b78dc6292419982c3203647344fa80cd044602da16bc265056f053c577426592362cc40418b1a84ab0dd48d482d683c317cc734855505c2139a0d2c09b016632ea0a1c9050cda237a059c4311fbd020e0a18083065200640598b37079e159c52340b38652006484684912076291c050804b034a02cc54341a58252038415d813f053a0692059c49101424234523845105f60abc35b80f301de15bc331408382860ca481d804b00f2050c194903b00963e6c2748fcb0a8e020c7cb834715122c8c17d82af22da206c06c84550d221a4c34a804905b2382c33986bb0c82078405989f501de127c0f44083a11a0ca481d804b064204a40a185df0922028402b82af1f2e287c1328e090105015e24880a108a20ca41a383510d22382c7038f55220617fc7d5804901de15bc2868fcb1f36155402b82c10cc616fc8724143856e064c19482b506a21a447038e0b0032050c59b845120e642347fb91031f1e3eac050865b148d050e0c982b7065240ec02582b506a21a4470586950c821a4c35d8f9b09d202cc0778193068e0ad41a886970c3e3e6c27485331f96151c24683290d22382c7aa80490d2a1874094814300d2044c2e1856f08220efc7ad8da904aa038a0a1c2b506a21a4434a86410d2e18dc70386210176050c03e836d019a049c2da8f8f08d502ce0a48145085e109c1dd807d0166429c1b642b78ace05fe0c987b300960ca415a8203148600641a88a470d221a5c1908f9b1c16187c1d384e91eaa14bc05082050a1a075c2908605013e05fc00f84030461080e1a3877f056e113c02441938326080a132c45106520bf427b8733053a384472e8693013e1434339826518f5064e5968b1706520064599903b00960c841d38b35211a291419f8129002a3e6c7e5848d097e14144f984e505fa0a740c98768897f0c841d38e091669080e0508203148a12442b38b348407080c05044bb962e2c6451e832905fe0d1c1a786a90eba1a4c2138451009219ec6fd8b1b13da148418f80ed1cd217d40508b1109fa040c2768a7e89533e84050832500f212a42b38a471486006451e44a986620f3e7d080a1064a09141e4c91900322442198cfa10142091404c427381d60542025c3c9131a09cc4c88fa101420cc44c780eb13023e5c4b782410096257c7df898884e73c244c083cf0cae187c4c383370952028413983c9131a15bc2c98463131109ce198898f1f5e0f244c6898b057e13a42ea84c50a5a143428b827312bd12a61e786550d0a194c33d8331131e1bc42a383c9131a3e5c123896f054a08a43f7824b0ade0c0c4a785eb03d111ee07780f5021202821e7c3c9131a0cc44c7907322061f7c05080ef021226221e4c3c91322262c7c180a102a2227c8468f6b12bd0f26198898f01d6260415a85af06520f244b782fb22da206c34889890d023a3405082cb045203d43f78c230ade07f4741895e87930cc44c780eb13020ad425c8547130e108c294856f02b618121d8c2ad0a920ec42e143318bce262c19881c509ea026c283843119ad0cc61e789911316227c846895f0792260419d821f039639c43948015130a304c8a3896f0662029c0508f8313190f3e1e489811d0e14344c5889f130a159c2dc895e879303c41e48991079e0c94238ce8d01410f3e1e7895f07922644078889f056f3a3415b43cf879226440788fbf131a11bc4c343c9913e2e043c281dd13090ade12280a0834b3e841e789f481e30d1c0248329060240e2050cabb01422aac47882b713a606944bc80f1157e3ebc378848d156a141422485ab09c2139437e8a29013e008c7a542b781422aac0788abf01d62b0422881a512f223c455a801d05ea28a20d2c0a1029e2aaa078c0a1155603c40a7897881e30adc51488f101e2131c55a40f181422aac15b8a2901e22af456091890b1a46242b7833303490ade0508aab01e22af415b883113a50ade55d86cb11e103c68498ab68143028455f830101e22ad42548aba834b118c55b40f1957612ec00c8ab48143028407881a5157a23c40528079056d0b5e2ad85f2834b0d1c74c81a513a62aec18f85f50a8e39a427483510d2e187c297850d156e108c294856f0c0a02820d2c8f1034a25e404282d708e229ba16bc085063639a455b84e9088a37e416b84be834b0d1c74c83510d2619cc47881a50143028456041a59f3613a417e83210b2a28a47ce8089156903c62b38a2881432ad422887f706562aec47881a513a643bc17e84f701121a4434986971c22382c70386730cf61aec31b861f22061f7c7a4876503c20ee405d853301e211ec16c8031021604441e480a122fa1cb20d2c8f106562aec55a903b12f2006455f8321211a28a40d28513157a3e5c0f48e6914de149417d84f88a27005486b900315721a442e583bf071618ea0d2c8f1068e0cac55d8ab5207625e41908451028239a42fa84e91cba) (q (ReplayFast.packedGroup 6 0x12c594841d01ee166a051c00d0096192433e80a3014202bc05b814d016e0284006804b04ae151c2a586f1164102be05180a10fda192433e800d0096095c2a386f11f3e0c1415282290c8a1a04705864d01ea0cbc3f7907303fa09dc16d81450ade29240bc81c1013e17442e9833b03620842051c0af057e0ce411e800d0096035406d82bf0b261754006819b034244b418880b30136039c65b80a31971036e2c985d50ba6121c11b800d00ae002c2b540af847a3a3432280af001a039c0e180b701b6142c21d40db9f5e1bc424685690a76405a057c0b70c9e1cd432486c90c8a382c006804b1646246c72183f1166e10b418a9045004644b2051c11d18b9020e1218d6e80d73e0c035406d824610b485f863e801b053c006805715d101ae1b180a0801b015c0a78ae3001a13a42798f9b15d9003602b814f120200347cd8fcb0a8e12340358aef00da0cdc04180a11f0641cc07a80b70ca6195415b85550cf61a1457280d904520a94147815f049609dc024830302f2277c88581e88107015c0a78901001a01ac577806d067e020c7fb809f015e3b9c29280a2815f3e6c7e5848d067e060c8a885c88107053c02b8ae312020034035806d15de020c28680af013e45444ef808908d902be02b814f001a24047e5806b00da020c28686590e822bbc19b84511f3617fc2b7820b0392454479640838cb21d0402b814f00d63eac577406d80ae2bbc8468a3080d7015c036400d80ae053c4808ae315da0034518908d014a2bbc03587110c15003602b814f001a159c577400d829e015c576890115c6003403e808913be0c740a0808304ea0282041c057029e00540949073211e03d43298659009215b439587410a1a451c7a48a770ade0d64057838b0efa3c82006c14f00ae2b8c57680e101b602840419073211e03d409d8653009215b4660851f0d7614347608e6d001a0d5c1d58fc281b7015c57180db0276335c13a850681c3015c57680b715ca108c2a48de31d92379a06dc05715da04a406d80950fbe194c39591470bee29dc09f89de81b7015c576812901c22b9453b828301b2153c1d58d1b1a3a3a4c8174083888e015c05090730ca61aec39583b90bd22b941ef83e280db01ac284405780ae099478484a9016e0ad404180f1064e01b410180db0325020e041806d068e055c05b8f090a123f2c7cd83410a8e12342748e9906a21a5c34a861f0c3a14bc28686050ade170c0bf82251ade0b2c3f3828722ee005c8828e77213105fe27e81f7083a01220abc07904e503c6041806d03cd020e04c808300da015c598817f03b1036e23789128107036c198808281b701b4521408380ae2cc2036c56704ca015e0c680571702036c03687a903ba27b2036c18d00ae020c377806c80af015c07840db80ae036c078c083165d036e18081b9031a036c3ed8a7f08a21aa40ee40db860203c4393869101b6012c0948015031a38cc180832b0bb61144354815703ba28f206dc21701421a24225818d0d26191c06d42178372020c0958137857204da0dcc05701062cbc4168083163d0636041809880af020c04c81b905fe012c09482fb05fa177c041845100ae063405b866f014227c40958e33148506e6041832b00ae02dc48a8451031a1aa40508a43056a06e41a6420d841a37da068c69107b9020e10b824701062c6418080d101e3011c05040d18e4e1a44705832b01e211440688b810292164c3aa8a3c848f0cac1e4421780ae034605b818d0142034413f81e7919a020c51e40d19c1203420c6cf83016d0346228832b067e07240c180d1031a1a447058e07226a05247a482ef20e9034615082b1053a271a020c2a906560c0428d811f0082433c06880f308fa1b9a0c9c9190406291a0c6cfdb22960bf44e340b7922e02dc0c98aea816f2cb40a7804b016e2cd448b818d166611447d786f1091a2c5c22482f5148a0cec00e89f30a0a1bf427084e5013e008c10b418d816e2cd448b908d148a063410481e6831b245c4f986cb03cd02de05b818d009502de0a780b715d5063658b8917016e021c57580eb166642ac3258637049206320d2c0a50666410c0a2809501ea11c20c6c5671489036e19582ff025e063406d834e831b415c58c900d1621036e34986470096415c2f38dd101660c7c0c68b1b0b2a036c25d418d8d26191c0259057068e015c23c40b78326245a02bc2d5068e0adc15780568017012c7cb824701ce002c5728a8116221bc407583050892151c5918135054e0cdc32280a12396382c8c082e1043e0692005c04b001602dc0a8911b0c921b243228e0b088a3ebc37880eb09d2151c7e4818d05c229241b6c3c316350b860c6823f220611ec520418d81d6246c03b847b220502de7cb85af0bce29dc53f8a1f01d62a2422882f5016d002e7cb800b070229da005c04b088a446c32286491c161b240d28f7d09020c7c0f49161003a137c2a38aef054e3f247fb910301422b9c04f80ef0b2206340058df685af29fc88d8b1085ab012c1958347056e18bc157811f16210ade7cb85af0bce04ac53b80b7010629fa0e1c14f048d02de48c88e11f2e245a055cb2b016e02ac0258b2303862cdc15b80f115dd0ade05581e7829e012a0e1cf9715120d6c15b40ab816e2cac0558b371f2e2a241828b230832111485a866d0ea2192432385470142190434986f11efa) (ReplayFast.packedGroup 6 0x3a5c7748dcf051e36ec1e383c51d8a0c5c6e5428f88ae116c7688edb051d00a624482e1090e122c24483c7078a0b6c01481e71bca0f1c243848b091233c416a80511a9a199c32f862b1bcd0b6e63182db18f90c5e25380511e52338a181c2830912366c6b781b31912079c6d442f5880a46f20edc3b303b6005a179cd791afe06046c242ef823e052a171ccaf03ce3732170c1b905ad0b5663e8d5f03ce358215bc2d5056d0b6e6448cad195e325463c80510062125216ccc871b2e064c6ce41b985b206e40f38dba85b332740c08c9485ab0b54649818119350b5e6528dc30326375216ac1b903ce36e215bcdbf1ba6064c65042b19ace35a40c08d6a854f3bf477a8140853b0f146f2428f80b23fba141c1b1036a00f601e8d8484ff076413cc54b0d39005e00b89e084ef159c51b4273960a279c27b8af684d332ac6ed81931b91005e00b89fc84cb0fa40e284f708bd098e0ec811f125903062c980c084b301bc09241a383460962130cd791afe064c6414203841a080c0dc81c31bbd080e64e8dd702fe37520fdc20303f606340ee8d7a84af076c091424b823e092a126cca903ba3252125c0a3191909160518d12841b329465481a5193900f664181e71d0235e200bc8b920061a447058017140246fc4fc85671d1a26e412289d4802f27dc19588b9056a12dc2118ce1038a27fc09483210bbe093412589c920061a4434a8e0b1c0e19043b38125024e27e407780cd0282005c2288f830efe3fdc7a48fab13aa26e404f856f0a1a0cfc1178167041a0bcc770803d04c5093603788b884970bec30d424984d209246ce83f71b4d09261f9824c848f07543a44237918222ec2ba88c482cb114429f40b5814a02d41f08633084e168a0a1c1710a6504e609c813b02ca04e409d841704320c8418d8143113905961e88417074e10ac4774139827216bc74688ef012e22747cd8509091a0d0c26e80f50a42059429c86030b7e007c11284071a510596171860502ca0f04749413989723f2c2fa88df113a0c7c45a823700923a344778139120508de2fa831f116a3f2c44e84b911be133c04689028433151c2a6854911be12e4486421783b2047c5804211817a29945b789ab098e2db2105c4470db9080e6ba8d7d030236020fdcd73034a35c20fcc7471b6907de6d28d990302367a005c3a90015079e1ce800a83c70e7c00541dd8736002a0ecc4250015075620d800a83870e6400541b9872e002a0d2c3950015064e1c9800a831b0e440054181871e002a0bfc3a1001505c6265800a821b05c4086417989d20e920afc3292399029e16180a680a3014423a415ba38e0cd20abc15b097104fe2f1818082770124075809480f304ec03c800b04320bac3848fa103f6162c2c383cb027e0f1476084930b3a3a5424d413f84320b9c384858b0ba2105426c816482771fb40a841239a1237bc6c18d551b0e35dc25581f8823f1084005410f960a048c5b6810f06020aa407a832f04c20f943488693084e382c340872b028a17bc08f89ab027604ac12087ef20ba299209dc13b142213ec05e413b8252027c19783171276029453282790a6d047e08f8b58821f2c140918b6d0602043a091cb05027604fc18d8b050246026209fcb05025604fc5b785670482299209fc12b065e2c1424b9072827712445b741238b2a0914532410f808e2dba038c0d5065e03d4087842700e1043e15982a70dfe16cc14940b78b0a119a037c06f001502ce05b80b3098504360ea8a0081e311748a540e192460ad448140db8016102c72b849a816f130c419810f022631a2059c10d022a044463540af82560acc1578b048157126c00540a386de002a050c3830d1901ae1ff842d07f9012e21183b0805b1a546f8400d8a92422a005c00b001a0542005c04b005a002c006858280af0c240428fcd1f3a109c2d18670809700b4005800d0096070c85682d6805b002c006804b005a03ac02b891b1646035c8568b1a80af0cdc2288f97016e002c006804b00ae035c40885e501420dac00682230165015e005800d0096244c5888f8d13de007458f908d147d00b6006804b001600b4806891321562c42016c00b001a012c48c8b2101ae42b458c400b805a03ac00586451c0e382c02b806b15123fdc8818f491f5641cc04f80ef0ade143489480a080d71b8c02bc02d01d6002c3228e0b00ae2384544823f143d015e0168f97016e3ebc27480eb0c8e0034025806b14920db448d402d805a015c48986451c1606942b38a3e80af003402580a300ae3d3405b40a3801619147058a8712321b8c523823f034a2cda016c057016e002c323800d009600b4051909300d62a02051c057016e002c323806b150d00b6006804b005a2cda02bc6451c16028c1f78056814f088c0b491b88147002c32586bf0c8a382c00680950fda028c0509073065e3a2c07a8b3712362a240a2842f014a29240538b1b166205c41ab40a3857e164c2ea80a306d6066c40440a38fda002c3228e0b1512440c07781e28017191470580a3015e002c04a8057a03e1f7c0508fa10155002e057800d00ae002a057c0a30c9219f4320800d009602dc06d80af0de2151c07082570141038605186490c8202dc06d80af01d602ac3788547066e0ce42ed800d00960c1433e864501aa0acc12582d90801036e3278735001a390c02540af801a)))) (q (q (ReplayFast.packedGroup 6 0x1fc22780771d1a01e447989230d32247203fc0411206011c49380eb124a053c450807f1f42023c479407f8082240c0238927029e228407589250d72248a023c0a911c6011c4918f97124a01fc4798041120611440a788a1011f14fc48e407f8152238c0208903029e0a5445040478152238c0208903029e228448e8f8311e60dac1b186470ffa088c45c4041868e02a44718041124a3e5c07080470235010603f8451008e22843ad808f008223ca047c08f124601fc02388a105fe0ca4054836511c5023e1a385af01c202d203fc099124e01fc05488e3068206ec49280471142183c09b88b880ff249c02388a105fe23cc03f892305563f6c37a869280ff011c45080990152238c3ad8f9700f2249403b860f089e03ec45c808f0466057c46782a1019a41240ae404780fe248c02389271f4204cc47940478152238c03f89231f2e2494180804711e608bc15d80b11c0e3cd47d5833f119e145c04c40b18152238c03f89231f2e0344492407f8152238c09482b50162249c7c188f3016a24942ef807f0d223f6c17e88b91c6603ca03fc0a911c60ad40588927016a24942ef8f8311e608bc86b807708a20c640948e0b1c0e440c7fb8f8f1f5603bc04f856f0a1a04f409d812d0dbe062c0e9816700fe037c0819065033104ee0588927056a03ce4678777013102d61948148816302a447182b506320ca409988f3074e052449240a9923a02a4058813b1142240c2a6835b00ee03cc05a892681e704cc079413b8162240c054891d0a2a15940a6892700ee03ce74688f28163053c450814b124a03ac49380a901320cdc378854701aa16bc11e891d096a1ffc222911b003a16647ca40a9816223cc1148161124a02a43788547123a053c1529159114102c60b08925124602a448e80eb124e053c4508029223601dc3228779021102a64918161124a026448182fb027602c449384510152011c40d86b7119e23cc03b80ef1df20f1c07940b19206248c7d0807911e602c403b416182c2240c416891c82c3053c450814ba28a247209dc90301c20abc7cb88e2826704cc492830102960a6c09d414b82662494192834704ce01e449183710293338448e41339f96151c15480b100ee01e404c892306a21a5430e84b502e2171a058c44f0161046e4508133123903ce07a88f301de206c03b82af1712249c37385a901e503c619484cd0291031e76c8efc818b088c16181a2801b22ec4608083116a0314461919f001a01dc7a887350d360ad47a1856f018e0a1446240c79d1a182445983230aad031604188b5001a01dc46080c5038a22ec0b090b70c8e1a4c28188c51d1a03d445940c59182020c45a83211176108c06280c7118a16541128d84818f0ad47c188b301321ddc0e488ae818b3f2c7968f9a816b108c15a80f102e20312041c14f016a230c46080c70236020c04c80eb118a3e0c4598faf09d208bc79a81238e0a050a08dc1c51176035c8c688b0818f02d446188c101d623147c182bd116502d645d88c1029e424c0e24083867222cc19e8f83118900364608083116a22ec11b814f01d6071400688c28107230404183691185020e04188b111820c6c05a88b3074e3ed446240b58c2e2302041c2fb206a230202fc32f19b9014e063864480a32494455808d118500de6d58d9b031a368a009c0131c4a361402881b50562046c08a80371e4634940c08d26806f34140c08d02802704a46c281d9023e0754102803903f6017c20f8efd00e63bd41b380370282351c1728405077e141c0098459094a067412b814b0245014602f8e151dfa01cc77a81b50342050423282df05ba3b0420482968053106422280d707a2113407b87df0ca6195436386410da60f9c090819307f1009e242848b0506009c1f68485005231440288283004e122426c8457029e026c6d7805306a62e646678cd30302045466882f5197d014e2de8de280530144014848709160a0c0138485239e13640298223004605e414f845100cb01bc2db4053a39e46e47a9814f00ca026c02981d906a6020c6614053886a36a2028c48709160a0c0138485239e01440298f53029e026c5d782ef1bcd014e243848903660adc013848700a2088c0bc8023078e029467a4051890e0a0c24284571b5a371c6278c511bc2060408a8dd905ea3502014c487004e12148c2802900a2371c6ec81811bc101460148027090e122c141814f230a0cf42b38485091213648e782b703ee01a40d991b91ea60d74032809b02f2099417c8baf056627041a980b48053009c8c2848709160a0c2448485005237246ed81811bc500a68c291cf0052014416b8d4d0366090c8dc8f5300c901460dc803183660bca014cda31b36060416c81b30561009e181848b0912121424380271b9237b46a780310c56197470e802919e60f1c13481b31b1900a66c681b3033609a46b183c500a237aa013c3030916122424384d9004e05f413681db005235fc130865d00a6068470e8e971ab23abc1478d9483b709b426c8303090e1224245802702fa122c2448d4719da0984759862903b63322136c489004e35e20bec3c7078a05f40d08d791906079c6c2417d907a35e46ac82d51b1e129c028831702fa3b141368cf685ab199c32f80299a8e475c6c9402786060a0c2458489090e13640d9819b005232546e68d5f1a96009c315865d1c3a) (q (ReplayFast.packedGroup 6 0xf1413040cb8132010404884f3121a23ac15786ad019601f41d981f30356359a054c14f0151032e4a288eb00822434195862f1156000406588d8819f030c04886ad0132010427980270362087411188d90196144403c8fa100ce041c08283c5019d032e02084c50132251428b85310e0a1c1c70386bb1f1210bc21383b7014624ba064c027098a02640f98197043a055446c89450a2e0a2a061c0910d5a39cc129806103e606c4183405180a2030c1b080851335030e028836113fd00860108dd4816f1b6c05e40b581ce0c1a026c0f703d500ce0108dd5009a36ea010c0330042370a056c0f701ea2b4a054c0990016010427988aa808f250c454804712810246655809103ce378a048c0a9012237243098e811bba046468c40ab90820782054c09119223a046534091995605fc6f1407b9b1a36242958d8e80e712bc0624067820e1812026c1dd1bad00ce0c681811bbd00860d28dc4800300440c38183025200840008033009a16b43a18469027d013618e81290bc20a8c29b40338022060c00081050042061c01981e9030a053c18e804d0122019c0b6815d1de20f62033c4e30ace1d0c280404d8022061c01981e9043a0c740e5807a800300840088187006607a40c2821d08260c740e58067000201cc026807b9c8a07d478e404d882600440c280210066061c033800100e6161418e80a909c6034c1af8ee509b202aa000c187030a087418e80010bc613c4392848f009a0bc40658409015501ce18e8129087e15c414c80910281019e0c2841300e500860338011030a087420981cb025202b401083d7081e102c20282ed1cdd019e0338011030604140198e83030e061410e814f063a072c05a81f100f63bfa05ac06700663a0c00881870306068477f407b9cfa033a033c011063a06740c8819f09e242e47728067015500ce0088185043a060c209814f063a072c0948289059602dc05a843708720bdc107807b07ae00ca05ac011063a159c0c1814f082608740c280b5218a169c31380c3081a04041be82a701b5030e2b380110306169c0a782cb0826102426a80dc816b0b2c14480b5020a39b420584d5060d02de2b380110306053c1658289030e061418e81cb05ce0bc4064806301a2030c05680b681a3087418e8141012208e42d280b5881e00ce0688048802302d4019830704ea004401980b501bb421c24c811d08fd034e0948722806702d4019831d01a6050406e80e081c7038c074906f18ed03a608c811319fd038610e831d039607c405580df878a1c7206ec21d063a06ac129802721723c9410a83c705c1034e0a7821d016a00cc18e81cb1de207bc73981ab01561dac38e40b5843a004a054c16d0dc100ce0548275016a034c0198e9481a7034c20f83b50819034e0a782cb0512012410e80d1820a03dc69140a981a209d40a780b505960a2418e859501ba034c2fc8413043a06dc054831d1d6a05040f6884922561582054c0a901d202ca06ec049020a169c12440d3807e02aa068c3c7078a087410a40b583d202d410e84c0816b07a401f8f7d0bbe09d40a780b50156173c25784b1019e04141bc857121a20f32067c411070e01240ea8247032607e205ac05b03d202d429281e8805705c401540c5804e136a029c30d0bb20a9411480532239030603780ba816f104c0c28020816b087487b40b1a1b63fda054c3d70819029e00680fd0081023618f85f51cd216fc29c8466810302040468dc303c6377a046c17f03ce3712040c24d194901fe0138e5680b3026402084f3025e016403f80c50ab901fe04c81df0081016604c804109e6002c097800d0136141c0468cd6808f00a404c402b856609fa014c0a70081002e04c800b00821124023802911ea237418280dd026a0eb432288fd1c1603ac18a88ff0fbe440c03b80ef226223242d5849f03d222ca014c047025e157415f8fa101320104224802b0de2151c02c8077005224c421988e480531064014866d11d901660208099008e0afc097855d00563e8408480ef008e04bc2ae80410892016449888e50bba440a02cc04700b100ae7d08449015201fc040833700ee00ac2c988eb0ba6175489384870ad619143bc80b6815324c449780a7866e00aa040c02900fd011e04c8041061e0b147cb80471f4244fc0478077010224bc0148944811f0c3c89f83390182066c39f408186720c3c14a84f3061a08bc2248931201a193c39a85f10a8e3e1c12e81631fca079486188c4808f3e5c04c800b008223d412788fc80170264023800b00821124498832f005624bc8398f970ca6454c472407f91da0eb44a240478016011c7cb86e301020b14187812f0082026403f80a7044605a42af81730c45020646d816511b101fe03f85ab02ca230a03fc5ab1189011e005804108920164023811f01ea1c0a02cc12f01ce3fec02082550489011e475816511d9002e023807900ee0cbc00580410892472c472404780f201dc1978189001601e403b80eb233623aa005c07900ee46242b785fb068e01040058759065e118a005c099058a0c3c03c8077231215bc2d7830d0bb203e411e832f089e407c0c491cd0ca6195c32a80cd01a6033c323872b087a1ad434286d319be4384040854704be089c7bb82810a86045c1fd806b07a6016430c871303fe1c5c00540418082240c0a788a1008e249c0758925061a) (ReplayFast.packedGroup 6 0x23940478931065602d68b686910143382c881809d81de0012047c00d00063e5c04088e5055e0bec03c866b00ed000e0018081125900f602080a3037a00f2040c00d008206f401640458082028c01ec2631b8500b6051811f1b850036022800d125d004e03c8012801b00f40068081065600b2040c0031282016e02080a3023e00e46e1403d807a0116194802c807b000c4a08fa100f223f403b81050552106407c80091a6100364a2800d005b010400c8098801b0d1c02d40038082026401e800d056a02642d780410bce0114498832b010200342f3804512620ad404c8041005a000c451402d801a179c0228931005a23d42ef82b5013204a43bb88d100d738cc000400d80d600b404c85af0082179c02288f501da0e9c00683210dca228a035c099008200f601e806a805b0c9415a80990b5e01040168081801a0204804402d811e0c7c2f38045068e00b40248f83126216544688639048213fc27e88e502ae0f52047c09900820284035c045125d00b60168325013201ac04780450af203e41c2841d056a01043f8827d059e0564116817b04021a4434a81c70c3a12b42e284c90aa5023e15a809904160102035c0f90af20c9415a809900820e14105804501f215e420e8325056a0264047834b0d221a5434086cf0c3a1fc413e806b095a17141168edf099218f2047c325059e1fc4016c6850059011604c8041056a108c7848329011e0d4434b861f0146050c13d86ad11d601146e1408f884600fc020808b8146370a040c69709ee187c0a140218042080a02ac0f500a9012e156804a80f703fc000407585e20f6a030c5e700c1017619f805c80d308144d14061847a0e3202ec1830632096c15c822f025a05bc2a2405b866e0ca4487405581ae464a025c04b059a3d0a01ed01d0d1900d6004814f007a3b6401a8e6d000900f601a800522020c1a01ac03d006a023c0a780b4807b00d42c985d50366068401e403580aa016c01a814f00d1016e115805580aa1ce4183405596f2053c04e404f801200546c28ca5036600842ea84bd05e9010e578809713060c64020806f023e0014652805d054d00ee08280de8027041400980768073002474090010bad00d6009809480670124009c0f701bd002614180090026008601c803280270a0c101800980260a0c01082c1010213540049085000900861bb801380263b14002401380260a0c2e890010101004e14185d1078a0f1c1c582c7035e06a402a8efd1826004c7e285df0efa0012009c1f300f602f404c8013032a10a2005c3211f963e6c0058ee51d860502005cfcb1f36123409480050bbe1414202823100b60b82002c03b0016001401081af09de00d401bc4d50065008601d800b000a037c115803509aa00dc08a8020807700140da822b000a06cc01a84d505e6002e01c8005800a020400a80df01c63b0c021800b03aa047c0ec8113019232a41068b8d195e39cc391871f08ee31e465885d1081e02442f98153093a14d45ac8b5d053213ac11e8550801702046528ddf038601bc6ea80990e3e0244295829c800b00141bf80db05c1001606f800b000a044c64e40058016038400280df078e02a41e28e7d00f2038c06e811f022601840d5803b0b9a173c6318cad01ce31e46308cb105c6013c0a9848300ea128c29a808b036217f2045c0991262143c28b808a81cf3a0464a40e181c2002e6528dd5015201bc00540e18e320b8405480e101c603742e6840f058e0a62070c2e103aa02a406485cf01b9037e69e80df1a7e07740bf8d39007231da06fc6a318ee34f40f38e811a71036e03080e281a7029413b40d19136016447e40cf855a0acc57088ff14ea3ebc0a786e309d225fc51783c31595032e0188032819301243788094818700040a8407183b20962029c35505420b0c15e805300e2266c4b8834512f501c615e82c301862a4c0388ac881870b0c8498fd51515014e5a68ac713322a442ec830d0452447402980f50c8a07f452840b39e7a07ca055c311069101fe1118311227a0d7456382c3065e03d41498a9080e701fc0398604815312cc06240699f2e039a01ec3391c0644fa008c2e90df1002e0088f97007a002c0a788a30aba039c08f8d16807b135c0f488411f2e177c0348041007a08940d8819b0ace02a41e383c5077e02ac28284e504360b74175833f0bea400417a8547016603340618905126223942c088f48187047c0518d97022234da054c84100cf0c1c1bd82e0807b01a401e401180d2010404c802700ce3c9428380c30196033c064890d128a02a41959139033e0b1c46c801111d618bc45540a980d2019c06580cf004e3c9406185070a02073c183837b04c20f1c0548f331ebe0372067c00b029e22aa065c0c300d2135c01380cf0592032a067c041088e01a403380c3004e3c9427484d70bc60324065819f058e0b0406780e306f609841e380df107a056c46582d3118d033e60982f51d020982065cc130bc60c1c06e837b05ea0b82064c0791f42181408285cd01b9030e03480670a0e009c79284e90082131404c81b1043a088c05484471c260c1c06e854706f6174c76282e08153026446c80a9128a145c6f2811d1b6102a648680791f42012408280f711fa07541548d3080cf010404c809109e61ab403381a7019e01f40644067812202a406186ad004e05d4065851100ce))) (q (ReplayFast.packedGroup 6 0x284348801b21de284200dc0a1017a0d1c08784d106521a448b6812b057208bc05f8f6d1d8600b45ac40139e160036001800d017a006c01a8013135600a45b7801d14ca08fc32986470d4e2d6200ec003003600340098035135602f4014802b0de23ebc246831516de021c19d801d016e026c28286451736074c770913500c60012015c003001a006c01a8b6f017a004c4d58b6d042211cc1048a108053000c01a80eb0ace2db453290ab014a0ccc3228e0b1eaa017c355809480370544009c00d017a053c582801b160e00fc009401b817a053c0158b0901421ca42fb89e5063a02f40a78683002700b457f400d801a004c014801b0066001e00480150252001407784050ada00848bc850d09b2135c0178067075e001c1e640338006053c015823b14760294001806f017218cc705809d0289006e001814f00560124227801b00ca28ea00dc00301ee053c84687df0ca619543958641000628cc0ea806f0242033400d8a39037a022c51a401b888e13cc2fb91470bd226d400d8a1c805300340098045029e00f40148afb00573e840194029808600cc4f5802900562c3a021c1291f420cfc4f5802900862c3a01ec045007a07240a78051008e2be453c80a10e520182023c04700aa27a44e2914701421ca202ac00308a20cdc0448e5d08da143404f82c1030609ac8284051867e04a4021c3211f963e6c2aa855b031e084c0e68235001601d201ec14f008600f4015c00b005500f601e89e1155a2be453c830b0ec209bc578403d807a00a44e889c520e619448a3404386323e5c021803d0052278c025c683005900a600180890bee00a4398403d80062ac44f480890079011e27b8372808b053c03d8093000a3bc40048e95060d00ce03c802b820a00ca009c003001a053c57b802b0026279c13980890ace000c51b8045014a0ccc3524013800600340a7802b008e03b455780d300be195c31b8012808f000c006814f15ee00ac585806f0ace28dc05285b70b1202e4227850d0c6601243038e0b00be2aba022c00308c228da015c00d029e2bdc006814f008a13cc0158b0a808b000c006814f161a423451b8045002a01bc00280231d823a54048871f04962c02022c003001a053c4f38089018218d435d874f077100f600190730052195a015c14f007e085c0458b00801b000c0a8803500560034075801d008200f44d9908d12d101060018047169d00f60018faf09d200740758035007a29ac02090ad0c8a382c89e90731459010601a80d714b500f61e18002801b000c0158151006a00f40209117008a2d3c0068047a11a2942022c003007a01042259117006a0cf48c4856f00fd01060018035133201044d985671d0e1c544b44041800600d44cc908d12d20cec0e5821f1ce21ca48a3897705861a7a01ec035136200d45a68003010e00d401e8b730ace0cf41688a68807b000c0438035211a11b4534809f0676072c10f83bd1ce2143431986450ada02ec08590ac8057000c0a88035005601041d19117142e13dc01e4041806a26c40e284f5007b00d41a9809b0b6100ae001803501d600ac4d9908d12d20d4c04d8221199100ae00180eb006a00ac50c908d1382010401e83050dc62732020c03501d628642288faf0de2123432286471c163a2c1a9809b0a0a276c5cd83af06c63d6a01ec035216a2812015c0031f5e13a41848085005642d4098805701aa00d454c86e314b500ae001864b005318dc0604023825201aa009c06f01710036001803513322d341d18209169d000e0068003120a000c00680131216008c01e84528047000c0068013121602640b880451e2e3a048008613037a37a41438ea280270034001805b1209003600685fb029e00a401a80470046004c0ec809d0132003401a85fb008e3e0c47e80410892440c38587010ca6236447586470e561b640534029804600342288337006a010404c800501de440c38586530cb2191c3a08f8d0bfe020c00e913d0aed008e0098035013222ac4548faf09d2048c050800c802700d400685fb008202642f38029088e011c009802b1131004e04c800d006a17ec2f3804700523e0c44d8041088e13cc1b1872b0bd21524451400d809624c400980410096053c4568449004623b47ab86490d9200344a18051128a1bc42a380a32199008e009804b001a053c456804100aa02641b5913d004616ac04140558096004c02889450de2151c0068943008223fc067832f01ea053c45684491262108c06b806d09a5014602580131262053c006804b1286424c456404b8026012c2b3913d00264624025859f00ee053c075800d0082020c3568507013601442fb8cd70e520fd4705919680a3026c28386ad00a2335a025c0130ace0164075814f01a246242b7805501ea012a02ac2ad115624bc46c8423065a015202cc013001a03ac4a0814f1152010404c824f1259012e8c4856f029e03ac06880590096228a009c00d0006243c0098003121604e4482407380e6377a009c003121a242c009889d21262412009c013000601042838099121a13cc2b382251b19004e001890b0026012448284dd04323a340018041121a111c04c84f312160dc40b882908027000c09489050082000c4868447013213cc2f082191d3e0c4c2f488df11de1ca47198e0b232e232a006c003006a243c7d080128007000c0068f970102) (q (ReplayFast.packedGroup 5 0x5c27f86f1002a001c00640178446304a00ac009018a088c7e882c302d2039406381be801b088c0fd40098b5e0002003c3890bbe101404640018012003400a8001158e075c2488025169e159c5284001801a0d1c0a8800d065200840038019002a00240008add0a32285c0eb84911be2027c0128b730d2229a474185270d0207443864001801a0ca4010801500120c8400089db03ae12440128a190b2a2702000c001002e006c7e58559051a39aa00bc0150012005a00dc321002a002400d804b15a1006e004800d0922008a000c00d0012001c00a8347051200041a8825100561a5c024861f003629ac56f82411551006e7e58f9b076a3f442749029003d005e026803a802b0034194801b000e006400b8009068e054418c801500962d7200dc00d0652005c004834700362d3418091b10d22382c33b91bf00923fc40a8831901422d3c5c486071dba294428681c1004a081a00dc0170012001c18d83a70035005e0068347002e030c0068007001200bc54882fb23621a4c3958017008203b45a68e5f167900be0068329002e00240038033003200c455389b1000200bc5344031801a0d1c0a8801701da0024006800100562aa4535802f855e009401e802e805700341948009000e00ac05a8a24802f002400683470062005c006832921de1a447058009068e46fc05080491d1a2d3a018c00d065200240038033003200840e289cd142e0bec1a7869101420fac50c4021800e003487784f7003a1a4c34b86bb0c6e187c1dc800b03c614ca00ac00d068e00540248321074e177c02e80090042008e0258b5e8043001c004802b0096296a00ac321074e177c07b8015004200348df86530d8e03dc22780f1001200c45af8023143100c600691bf0ca61b1c00380f7089e03c400481c90056270452d80238882051a010c009000e006e5a781c9008100560048007001a206c2278aa901e200ac4e680231449002601c800d004204a41a38015001200c400d8405000900c601882e08013002400240319c4a00c2010cf090019002600480211d8a1752001c071000500fe0588002807b01bc00140358b6e000a019d03b000500be3108002805742340014029810a000a012c0a50005007604480028027021c001400b8176000a003c00d068e05440068013000e011400e8129000a005400584050a0e45e4010827109b218c200dc00300de0014024873903aa3292003c00300de00140948347009e006c0ea811f0092001c5ad401d86520d1c02486c10049006e03c8fa1020a02b406f4013801a004c4d5801b16de0d1c08784d1068214245b6830106520d3c3488e0b237e3a34024401b8652) (ReplayFast.packedGroup 4 0x800303b2001401383750002076400480a901960b5a002c00102e2377a001c001000e000c0a88005135e00f47c184d11ed6259c012913d038a02f400e803e800b000400585671d1a259c0ec8005004a1bb4678400b80020544034841d01ee435c4d785672312259c2b7833321762682001c0010016003415a84a10d2a190404e8002801b0024000814f00162bfc2218423001e1cbc32086c9001a0c6409580af01b205dc13c81e3024d00360068afe801f0004005814f15fe3d4417c800d809602f2005c14f000200f40ec800d056a002c3ea81268017000401e81d9001a0ad419480cd001604ac8b686950c820274092400b80020a1c03e803d001a0ad41a886970c6e002a006cb07037a2bfc01680bc800f001c000812f0136025c01e800d001e0434009802908a23e0c4ea80351ed626e2007c00103b23352006c00103b204bc04d8001001a05c400b80bc801b00240394007812e088c0038001001a00f40ec8c80801b0c44097800f0446003400a801102d600da008c009000204bc007822303b20c440f7801100a6005e0098cd4802b39cc059400d844606b405540078002025c01e81d91f5e13fc0038feb1949001e0008097007a07640978007194a1ce400240079f5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23962 : (runProg 6 (evenMask 217) (s23962,get4 s23962 0) p23962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [12, 60] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h103 h104 h106 h112 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u112 (R u104 (R u103 Z2058 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2061 103) 104) 112)
  have u120 := (R u112 (R u104 (R u103 Z2064 103) 104) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u110 := (R u112 (R u104 (R u80 Z2476 80) 104) 112)
  have u108 := (R u112 (R u104 (R u80 Z2479 80) 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s23962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4487 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),(R Z5480 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2215,(R Z6452 u24 24),Z2215,Z2215⟩,(R Z3235 u64 64)⟩,⟨⟨Z256,(R Z4714 u120 120),Z256,Z256⟩,⟨Z1386,(R (R Z5610 u100 100) u106 106),Z1386,Z1386⟩,⟨(R u49 Z2531 49),(R (R Z6822 u24 24) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3572⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4849 u72 72) u100 100),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),(R Z5735 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z7227 u24 24),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3823⟩,⟨⟨(R Z960 u20 20),(R Z5138 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1786 u39 39),Z5996,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z3025,(R (R Z7667 u24 24) u108 108),Z3025,Z3025⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4538 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1232 84),Z5515,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u12 Z2257 12),(R (R Z6530 u64 64) u128 128),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3337⟩,⟨⟨(R u15 Z302 15),(R (R Z4759 u72 72) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1413,(R Z5647 u120 120),Z1413,Z1413⟩,⟨(R u49 Z2579 49),(R Z6866 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R (R Z4872 u72 72) u102 102) u120 120),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5772 u100 100) u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u103 Z2830 103),Z7323,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3862⟩,⟨⟨(R u84 Z1025 84),(R (R Z5174 u106 106) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1838,(R (R Z6166 u64 64) u128 128),Z1838,Z1838⟩,⟨Z3045,Z7703,Z3045,Z3045⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4576 u100 100) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1321,(R Z5545 u100 100),Z1321,Z1321⟩,⟨(R u45 Z2334 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3434⟩,⟨⟨(R u65 Z434 65),(R Z4810 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1448 84),(R Z5671 u100 100),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u113 Z2617 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3677⟩,⟨⟨(R Z722 u110 110),(R Z4901 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1592 93),(R Z5804 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2934 113),Z7389,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3885⟩,⟨⟨Z1042,Z5428,Z1042,Z1042⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6228,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z3073 u64 64),(R Z7752 u108 108),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4659 u106 106) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,Z5575,Z1357,Z1357⟩,⟨(R u113 Z2511 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨Z502,(R (R Z4828 u72 72) u100 100),Z502,Z502⟩,⟨(R u93 Z1486 93),Z5707,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2708 113),(R Z7061 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5857 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2990,(R (R (R Z7617 u64 64) u108 108) u128 128),Z2990,Z2990⟩,(R (R Z4022 u72 72) u106 106)⟩,⟨⟨(R Z1119 u24 24),(R Z5455 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2151,(R (R Z6291 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7824 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4434 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4502,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1173 u24 24),(R Z5495 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2235,(R Z6472 u24 24),Z2235,Z2235⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z263,Z4722,Z263,Z263⟩,⟨Z1393,(R Z5616 u100 100),Z1393,Z1393⟩,⟨(R u113 Z2551 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4855 u72 72) u120 120),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1508 29),(R Z5749 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2785 u102 102),(R Z7233 u24 24),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3829⟩,⟨⟨(R u84 Z971 84),(R Z5151 u100 100),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1808 103),Z6016,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z3030,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3030,Z3030⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z5522 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2298 45),(R Z6544 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3359⟩,⟨⟨(R u15 Z317 15),(R Z4765 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u12 Z1419 12),Z5651,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2589 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3644⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4883 u72 72) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5777 u100 100),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2835 u120 120),(R (R Z7336 u24 24) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3873⟩,⟨⟨(R u84 Z1029 84),Z5182,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1844 u40 40),Z6172,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3049,(R (R (R Z7717 u64 64) u108 108) u128 128),Z3049,Z3049⟩,(R Z4329 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4586 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1328,(R Z5550 u100 100),Z1328,Z1328⟩,⟨(R u45 Z2338 45),(R (R (R Z6650 u64 64) u108 108) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454⟩,⟨⟨(R u65 Z452 65),(R Z4814 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1457 84),(R Z5678 u102 102),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2639,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2639,Z2639⟩,Z3710⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5089,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5812 u102 102) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2958,(R (R Z7521 u64 64) u128 128),Z2958,Z2958⟩,(R Z3990 u72 72)⟩,⟨⟨Z1065,(R Z5434 u102 102),Z1065,Z1065⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6248 u24 24),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z3080,(R (R Z7762 u64 64) u128 128),Z3080,Z3080⟩,Z4397⟩⟩,⟨⟨⟨Z141,(R Z4667 u106 106),Z141,Z141⟩,⟨Z1362,Z5584,Z1362,Z1362⟩,⟨(R u113 Z2515 113),Z6753,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3503⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4834 u72 72) u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),(R (R Z5713 u100 100) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2734,(R Z7115 u24 24),Z2734,Z2734⟩,Z3767⟩,⟨⟨(R u84 Z920 84),Z5112,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5861,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2996 u106 106),(R Z7634 u24 24),(R Z2996 u106 106),(R Z2996 u106 106)⟩,(R (R Z4034 u72 72) u120 120)⟩,⟨⟨Z1134,Z5462,Z1134,Z1134⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,⟨(R Z3179 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4453 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4514 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1195,(R Z5503 u120 120),Z1195,Z1195⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6488 u24 24),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3319⟩,⟨⟨Z281,Z4730,Z281,Z281⟩,⟨Z1405,(R Z5622 u102 102),Z1405,Z1405⟩,⟨(R u113 Z2555 113),Z6843,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1528 93),(R (R (R Z5754 u100 100) u102 102) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2791,(R Z7250 u108 108),Z2791,Z2791⟩,Z3847⟩,⟨⟨(R u84 Z1017 84),(R Z5156 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1821,Z6034,Z1821,Z1821⟩,⟨Z3034,(R Z7685 u24 24),Z3034,Z3034⟩,Z4165⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4556 u100 100) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),(R Z5532 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2304 45),Z6560,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3390⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4800 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1426,Z5661,Z1426,Z1426⟩,⟨(R u113 Z2603 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3653⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4888 u72 72) u106 106),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5785 u100 100) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7346 u108 108),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,Z3877⟩,⟨⟨(R u84 Z1033 84),Z5190,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6184,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z3054,(R (R Z7729 u64 64) u128 128),Z3054,Z3054⟩,(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4595 u102 102) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1341,(R Z5556 u102 102),Z1341,Z1341⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6686 u64 64) u128 128),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3460⟩,⟨⟨Z465,(R (R Z4819 u72 72) u106 106),Z465,Z465⟩,⟨(R u29 Z1470 29),(R Z5690 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2652 u20 20),Z7004,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3718⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z5093 u102 102),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5816 u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2970,(R (R Z7565 u64 64) u128 128),Z2970,Z2970⟩,(R Z4002 u72 72)⟩,⟨⟨(R u93 Z1082 93),Z5443,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),Z6260,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7776 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4414⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4678 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1374,(R Z5594 u120 120),Z1374,Z1374⟩,⟨(R u113 Z2521 113),Z6768,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3527⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4839 u72 72) u100 100),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1495 93),(R (R Z5718 u102 102) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2746,(R (R (R Z7157 u64 64) u108 108) u128 128),Z2746,Z2746⟩,Z3774⟩,⟨⟨(R u84 Z924 84),(R Z5118 u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1735,(R Z5871 u120 120),Z1735,Z1735⟩,⟨Z3000,(R Z7643 u24 24),Z3000,Z3000⟩,(R Z4043 u72 72)⟩,⟨⟨Z1143,(R (R Z5469 u100 100) u120 120),Z1143,Z1143⟩,⟨Z2197,Z6412,Z2197,Z2197⟩,Z3183,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4519 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1199,Z5507,Z1199,Z1199⟩,⟨(R u12 Z2246 12),Z6500,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3327⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4755 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1409,(R Z5635 u106 106),Z1409,Z1409⟩,⟨Z2575,Z6850,Z2575,Z2575⟩,Z3618⟩,⟨⟨(R u12 Z580 12),(R (R Z4866 u72 72) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1532 93),(R (R Z5759 u100 100) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2810 u39 39),Z7278,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3855⟩,⟨⟨(R u84 Z1021 84),(R Z5162 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1828,Z6084,Z1828,Z1828⟩,⟨Z3041,Z7694,Z3041,Z3041⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4565 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1299 93),Z5540,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2323 109),(R Z6576 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3397⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4804 u72 72) u102 102),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u84 Z1441 84),(R Z5666 u100 100),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2613 113),(R Z6910 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3671⟩,⟨⟨(R Z696 u13 13),(R Z4893 u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1580 93),(R (R Z5796 u102 102) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2921 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3881⟩,⟨⟨(R u84 Z1037 84),(R Z5422 u102 102),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1947 u40 40),Z6196,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z3066,Z7738,Z3066,Z3066⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4610 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,(R (R Z5568 u106 106) u120 120),Z1353,Z1353⟩,⟨(R u113 Z2507 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R u12 Z475 12),(R Z4824 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1477 29),Z5697,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u84 Z2669 84),(R Z7056 u24 24),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5099,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1646 80),(R (R Z5847 u106 106) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2979,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2979,Z2979⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z1102,(R Z5450 u120 120),Z1102,Z1102⟩,⟨(R u109 Z2128 109),Z6280,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7788,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4687,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z5599 u102 102),Z1382,Z1382⟩,⟨(R u49 Z2525 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3540⟩,⟨⟨(R u12 Z522 12),(R (R Z4845 u72 72) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1500,(R Z5723 u102 102),Z1500,Z1500⟩,⟨Z2751,(R Z7176 u24 24),Z2751,Z2751⟩,Z3799⟩,⟨⟨Z936,(R Z5128 u100 100),Z936,Z936⟩,⟨(R (R Z1761 u100 100) u102 102),Z5980,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z3009,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3009,Z3009⟩,Z4134⟩,⟨⟨Z1147,(R Z5475 u102 102),Z1147,Z1147⟩,⟨Z2211,Z6440,Z2211,Z2211⟩,(R Z3209 u110 110),(R Z4474 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4490,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1170 u24 24),(R (R Z5490 u106 106) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2229,(R Z6456 u24 24),Z2229,Z2229⟩,Z3255⟩,⟨⟨Z260,(R Z4715 u120 120),Z260,Z260⟩,⟨Z1388,(R Z5611 u100 100),Z1388,Z1388⟩,⟨(R u49 Z2532 49),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3574⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4850 u72 72) u102 102),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),Z5741,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2782 u120 120),(R Z7228 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3825⟩,⟨⟨(R u84 Z967 84),(R Z5139 u102 102),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1788 u39 39),(R Z6004 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z3026,(R (R Z7668 u24 24) u108 108),Z3026,Z3026⟩,Z4147⟩⟩,⟨⟨⟨Z35,Z4542,Z35,Z35⟩,⟨(R u84 Z1238 84),(R Z5517 u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u12 Z2258 12),(R (R Z6531 u64 64) u128 128),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3339⟩,⟨⟨(R u15 Z305 15),(R (R Z4761 u72 72) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1414,(R Z5648 u120 120),Z1414,Z1414⟩,⟨(R u49 Z2586 49),(R Z6867 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4873 u72 72) u102 102),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1553,(R (R Z5773 u100 100) u106 106),Z1553,Z1553⟩,⟨Z2831,(R Z7332 u24 24),Z2831,Z2831⟩,Z3864⟩,⟨⟨(R u84 Z1026 84),(R Z5179 u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1839 u40 40),(R (R Z6168 u64 64) u128 128),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z3046,(R (R Z7704 u64 64) u128 128),Z3046,Z3046⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4579 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,(R (R Z5547 u100 100) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2335 45),(R Z6632 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3437⟩,⟨⟨(R u65 Z440 65),(R Z4811 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1450 84),(R Z5674 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2626,(R (R Z6958 u64 64) u128 128),Z2626,Z2626⟩,Z3679⟩,⟨⟨(R u15 Z742 15),(R Z4902 u72 72),(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u93 Z1594 93),(R Z5805 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2939 113),Z7490,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3886⟩,⟨⟨(R u29 Z1044 29),Z5429,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z6232 u64 64) u128 128),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z3075 u64 64),(R (R (R Z7753 u64 64) u108 108) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4386 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4662 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z5576,Z1358,Z1358⟩,⟨(R u113 Z2512 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨(R Z506 u76 76),(R (R Z4829 u72 72) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5708 u100 100) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2713 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩,⟨⟨Z883,(R Z5108 u106 106),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5858 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2993 u106 106),(R (R Z7626 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩,(R (R Z4023 u72 72) u106 106)⟩,⟨⟨(R Z1121 u24 24),(R Z5457 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2156,(R (R Z6292 u64 64) u128 128),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7826 u64 64) u108 108) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4442 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1175,Z5496,Z1175,Z1175⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6476 u24 24),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z265,Z4723,Z265,Z265⟩,⟨Z1395,(R (R Z5618 u102 102) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2552 113),Z6839,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩,⟨⟨(R u12 Z567 12),(R Z4856 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),Z5750,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R (R Z7237 u24 24) u64 64) u128 128),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3830⟩,⟨⟨Z979,(R (R Z5153 u100 100) u120 120),Z979,Z979⟩,⟨(R u103 Z1809 103),Z6024,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z3031,(R Z7678 u24 24),Z3031,Z3031⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4551,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1261 29),Z5526,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2299 45),Z6548,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3372⟩,⟨⟨(R Z323 u39 39),(R Z4766 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1420,(R Z5653 u100 100),Z1420,Z1420⟩,⟨(R u49 Z2590 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4885 u72 72) u106 106) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5778 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2841,(R Z7341 u24 24),Z2841,Z2841⟩,Z3874⟩,⟨⟨(R u84 Z1030 84),(R Z5187 u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨Z3050,(R (R Z7722 u64 64) u128 128),Z3050,Z3050⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4587 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,(R (R Z5552 u102 102) u106 106),Z1330,Z1330⟩,⟨(R u45 Z2339 45),(R (R (R Z6652 u64 64) u108 108) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3455⟩,⟨⟨Z455,(R Z4815 u72 72),Z455,Z455⟩,⟨(R Z1462 u76 76),(R Z5679 u102 102),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2645,(R Z6985 u108 108),Z2645,Z2645⟩,Z3713⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5090,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5813 u102 102) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2959,(R (R Z7530 u64 64) u128 128),Z2959,Z2959⟩,(R Z3993 u72 72)⟩,⟨⟨(R u93 Z1070 93),(R Z5439 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),Z6251,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3082,(R (R Z7765 u64 64) u128 128),Z3082,Z3082⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4670 u106 106),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1368,Z5585,Z1368,Z1368⟩,⟨(R u113 Z2516 113),(R Z6757 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3505⟩,⟨⟨(R Z510 u106 106),(R Z4836 u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1491 93),(R Z5714 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2736,(R Z7116 u24 24),Z2736,Z2736⟩,Z3769⟩,⟨⟨(R u84 Z921 84),Z5113,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5862,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2997 u106 106),(R (R Z7636 u24 24) u108 108),(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R (R Z4035 u72 72) u120 120)⟩,⟨⟨Z1137,Z5463,Z1137,Z1137⟩,⟨Z2160,(R (R Z6398 u64 64) u128 128),Z2160,Z2160⟩,⟨(R Z3180 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4454 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4515 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1196,(R Z5504 u120 120),Z1196,Z1196⟩,⟨(R Z2241 u111 111),(R (R (R Z6490 u24 24) u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3320⟩,⟨⟨Z290,Z4731,Z290,Z290⟩,⟨Z1406,(R Z5623 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2556 113),Z6845,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩,⟨⟨(R u12 Z574 12),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1529 93),(R (R Z5755 u100 100) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2792,(R (R Z7256 u64 64) u128 128),Z2792,Z2792⟩,Z3849⟩,⟨⟨(R u84 Z1018 84),(R (R Z5158 u102 102) u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨Z3035,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3035,Z3035⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4562 u100 100) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),(R Z5533 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),Z6564,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3392⟩,⟨⟨Z354,(R Z4801 u72 72),Z354,Z354⟩,⟨(R u12 Z1429 12),Z5662,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u113 Z2604 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3654⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4890 u72 72) u120 120),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5786 u100 100),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z7351,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,Z3878⟩,⟨⟨(R u84 Z1034 84),Z5191,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1943,(R Z6188 u24 24),Z1943,Z1943⟩,⟨Z3055,(R (R Z7731 u64 64) u128 128),Z3055,Z3055⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4598 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1345,(R Z5557 u102 102),Z1345,Z1345⟩,⟨(R u49 Z2490 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨(R u12 Z470 12),(R Z4820 u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1472 29),(R Z5694 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2653 u20 20),(R Z7017 u108 108),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5839 u106 106) u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2971,(R Z7567 u24 24),Z2971,Z2971⟩,(R Z4006 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R Z5444 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2095 45),(R Z6268 u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7779 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4415⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4682,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1376,Z5595,Z1376,Z1376⟩,⟨Z2522,Z6770,Z2522,Z2522⟩,Z3528⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4840 u72 72) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1497 93),(R Z5719 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2748,(R (R Z7166 u64 64) u128 128),Z2748,Z2748⟩,Z3793⟩,⟨⟨(R u84 Z925 84),Z5121,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1736,Z5872,Z1736,Z1736⟩,⟨Z3004,(R (R Z7645 u24 24) u108 108),Z3004,Z3004⟩,(R Z4046 u72 72)⟩,⟨⟨Z1144,(R Z5470 u100 100),Z1144,Z1144⟩,⟨Z2198,Z6416,Z2198,Z2198⟩,(R (R Z3205 u110 110) u128 128),Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4526 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1200,Z5508,Z1200,Z1200⟩,⟨(R u12 Z2251 12),(R Z6508 u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3328⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4756 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1410,(R Z5639 u120 120),Z1410,Z1410⟩,⟨(R u49 Z2576 49),Z6853,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩,⟨⟨(R u12 Z581 12),(R (R Z4867 u72 72) u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1533 93),(R (R Z5760 u100 100) u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u103 Z2827 103),(R (R Z7286 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3858⟩,⟨⟨(R u84 Z1022 84),(R Z5163 u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1832,(R (R Z6098 u64 64) u128 128),Z1832,Z1832⟩,⟨Z3042,(R (R Z7696 u64 64) u128 128),Z3042,Z3042⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4567 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1304,Z5541,Z1304,Z1304⟩,⟨(R u109 Z2324 109),Z6580,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3399⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4806 u72 72) u106 106),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1443,(R (R Z5668 u100 100) u120 120),Z1443,Z1443⟩,⟨(R u113 Z2614 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩,⟨⟨(R u80 Z708 80),(R (R Z4898 u72 72) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5798 u102 102) u106 106) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2927 113),(R Z7363 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3882⟩,⟨⟨(R u84 Z1038 84),(R Z5424 u106 106),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1948 u40 40),(R Z6206 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3067,(R (R Z7740 u64 64) u128 128),Z3067,Z3067⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4615 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1354,(R Z5569 u106 106),Z1354,Z1354⟩,⟨(R u113 Z2508 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨Z476,(R Z4825 u72 72),Z476,Z476⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5702 u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2675 u100 100) u120 120),Z7057,(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5100,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1649 80),(R (R Z5849 u106 106) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2983,Z7583,Z2983,Z2983⟩,(R (R Z4013 u72 72) u102 102)⟩,⟨⟨Z1114,Z5451,Z1114,Z1114⟩,⟨(R Z2133 u106 106),Z6284,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7790 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4429 u100 100)⟩⟩,⟨⟨⟨Z244,Z4691,Z244,Z244⟩,⟨Z1383,(R Z5604 u120 120),Z1383,Z1383⟩,⟨(R u49 Z2526 49),Z6809,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3564⟩,⟨⟨(R u15 Z531 15),(R Z4846 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1501 29),(R Z5724 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2754,Z7177,Z2754,Z2754⟩,Z3800⟩,⟨⟨Z954,(R Z5129 u102 102),Z954,Z954⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5984 u24 24),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z3017,(R (R Z7653 u24 24) u108 108),Z3017,Z3017⟩,Z4135⟩,⟨⟨Z1148,(R (R Z5477 u102 102) u120 120),Z1148,Z1148⟩,⟨Z2212,Z6444,Z2212,Z2212⟩,Z3211,(R Z4475 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4498 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1171 u24 24),(R Z5491 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2230,(R Z6460 u24 24),Z2230,Z2230⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z261,(R Z4718 u120 120),Z261,Z261⟩,⟨Z1391,(R (R Z5613 u100 100) u120 120),Z1391,Z1391⟩,⟨(R u113 Z2549 113),Z6830,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4852 u72 72) u106 106),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),(R Z5747 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7229 u24 24),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3826⟩,⟨⟨(R u84 Z968 84),(R (R Z5148 u100 100) u102 102),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1789,Z6008,Z1789,Z1789⟩,⟨Z3028,(R (R (R (R Z7672 u24 24) u64 64) u108 108) u128 128),Z3028,Z3028⟩,(R Z4149 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5518,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u12 Z2262 12),(R (R Z6532 u64 64) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3341⟩,⟨⟨(R u15 Z308 15),(R Z4762 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u12 Z1416 12),(R Z5649 u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2587 49),(R (R (R Z6868 u64 64) u108 108) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4874 u72 72) u102 102),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5775 u100 100) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u103 Z2832 103),(R Z7333 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3866⟩,⟨⟨(R u84 Z1027 84),Z5180,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1840 u40 40),Z6170,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z3047,(R Z7715 u108 108),Z3047,Z3047⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4583 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1323,(R Z5548 u100 100),Z1323,Z1323⟩,⟨(R u45 Z2336 45),(R Z6644 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩,⟨⟨(R u65 Z441 65),(R Z4812 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R (R Z5676 u102 102) u120 120),Z1452,Z1452⟩,⟨Z2628,(R (R Z6975 u24 24) u108 108),Z2628,Z2628⟩,Z3707⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4903 u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1604 u79 79),(R Z5806 u102 102),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2942,(R Z7509 u24 24),Z2942,Z2942⟩,(R Z3978 u72 72)⟩,⟨⟨(R u29 Z1050 29),Z5432,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6238,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z3077 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R Z4394 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4663 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R Z5581 u120 120),Z1359,Z1359⟩,⟨(R u113 Z2513 113),Z6748,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4831 u72 72) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1488 93),(R (R Z5710 u100 100) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2714 113),(R Z7095 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩,⟨⟨(R Z906 u20 20),Z5109,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5859 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2994,(R (R Z7631 u64 64) u128 128),Z2994,Z2994⟩,(R Z4025 u72 72)⟩,⟨⟨Z1122,(R Z5460 u120 120),Z1122,Z1122⟩,⟨Z2157,Z6350,Z2157,Z2157⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7829 u64 64) u108 108) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4443 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4507,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1179,Z5497,Z1179,Z1179⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6480 u24 24),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3317⟩,⟨⟨Z267,Z4726,Z267,Z267⟩,⟨Z1396,(R Z5619 u102 102),Z1396,Z1396⟩,⟨(R u113 Z2553 113),(R Z6841 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3596⟩,⟨⟨(R u12 Z568 12),(R Z4857 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1510 29),Z5751,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2787,(R Z7241 u108 108),Z2787,Z2787⟩,Z3832⟩,⟨⟨Z980,(R Z5154 u100 100),Z980,Z980⟩,⟨(R Z1815 u100 100),(R (R Z6026 u64 64) u128 128),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3032,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3032,Z3032⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4554 u100 100) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1267 29),Z5529,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2302 45),Z6552,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3384⟩,⟨⟨(R u103 Z342 103),(R Z4767 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u12 Z1423 12),(R Z5654 u102 102),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u49 Z2591 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4886 u72 72) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5783 u100 100) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2863 u24 24) u40 40),(R (R (R Z7342 u24 24) u64 64) u128 128),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩,Z3875⟩,⟨⟨(R u84 Z1031 84),(R Z5188 u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1879 45),Z6180,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z3051,Z7724,Z3051,Z3051⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4588 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1333,(R Z5553 u102 102),Z1333,Z1333⟩,⟨(R u45 Z2394 45),(R (R Z6672 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3456⟩,⟨⟨Z459,(R (R Z4816 u72 72) u100 100),Z459,Z459⟩,⟨(R u29 Z1468 29),(R Z5687 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2650 u20 20),(R (R Z6991 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3715⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5091,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5814 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2962,(R (R (R Z7551 u64 64) u108 108) u128 128),Z2962,Z2962⟩,(R Z3994 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5440,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6252,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z3087,(R (R Z7767 u64 64) u128 128),Z3087,Z3087⟩,(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4671 u106 106),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨(R u113 Z2517 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4837 u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1492 93),(R Z5715 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2737,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2737,Z2737⟩,Z3771⟩,⟨⟨(R u84 Z922 84),Z5114,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5869 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2998 u106 106),(R Z7641 u24 24),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R Z4038 u72 72)⟩,⟨⟨Z1140,(R (R Z5464 u100 100) u102 102),Z1140,Z1140⟩,⟨Z2162,(R (R Z6400 u64 64) u128 128),Z2162,Z2162⟩,⟨(R Z3181 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4516 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1197,(R Z5505 u120 120),Z1197,Z1197⟩,⟨Z2244,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2244,Z2244⟩,Z3321⟩,⟨⟨(R Z294 u72 72),(R Z4753 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1407,(R Z5632 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2557 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4864 u72 72) u100 100) u120 120),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1530 93),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2794,(R Z7275 u108 108),Z2794,Z2794⟩,Z3852⟩,⟨⟨(R u84 Z1019 84),(R Z5159 u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,(R Z6055 u24 24),Z1826,Z1826⟩,⟨Z3037,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3037,Z3037⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4563 u100 100) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),(R Z5535 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6566 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3393⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4802 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u12 Z1432 12),(R (R Z5663 u100 100) u102 102),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u113 Z2605 113),(R Z6905 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4891 u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),(R Z5787 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2895 49),(R (R Z7352 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3879⟩,⟨⟨(R u84 Z1035 84),Z5420,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1945 u40 40),Z6190,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3060,(R Z7734 u108 108),Z3060,Z3060⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4599 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1349,(R Z5558 u102 102),Z1349,Z1349⟩,⟨(R u49 Z2505 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨(R u12 Z471 12),(R (R Z4822 u72 72) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),Z5695,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2654 u20 20),(R (R (R Z7021 u64 64) u108 108) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5096,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1638 80),(R Z5841 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2973,(R Z7573 u24 24),Z2973,Z2973⟩,(R Z4007 u72 72)⟩,⟨⟨Z1095,(R Z5445 u102 102),Z1095,Z1095⟩,⟨(R u109 Z2121 109),Z6272,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R (R Z7781 u64 64) u108 108) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4418⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4685,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,Z5597,Z1380,Z1380⟩,⟨(R u49 Z2523 49),(R Z6772 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3531⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4842 u72 72) u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1498 93),(R (R Z5721 u102 102) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2749,(R (R Z7171 u64 64) u128 128),Z2749,Z2749⟩,Z3794⟩,⟨⟨Z927,(R Z5123 u120 120),Z927,Z927⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5887,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z3005,(R Z7646 u24 24),Z3005,Z3005⟩,(R Z4047 u72 72)⟩,⟨⟨Z1145,(R Z5472 u100 100),Z1145,Z1145⟩,⟨Z2199,(R Z6424 u108 108),Z2199,Z2199⟩,(R (R Z3207 u110 110) u128 128),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4527 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1228 84),Z5510,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u12 Z2252 12),Z6524,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3333⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4757 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1411,Z5640,Z1411,Z1411⟩,⟨(R u49 Z2577 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩,⟨⟨(R u12 Z585 12),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1534 93),(R (R Z5768 u100 100) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2828,(R (R Z7291 u64 64) u128 128),Z2828,Z2828⟩,Z3860⟩,⟨⟨(R u84 Z1023 84),(R Z5164 u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1833,(R (R Z6100 u64 64) u128 128),Z1833,Z1833⟩,⟨Z3043,(R Z7698 u108 108),Z3043,Z3043⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4568 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R (R Z5542 u100 100) u102 102),Z1307,Z1307⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩,⟨⟨(R u1 Z408 1),(R Z4807 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1444 84),(R Z5669 u100 100),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2615 113),(R Z6920 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3674⟩,⟨⟨(R u80 Z709 80),(R (R Z4899 u72 72) u120 120),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1583 93),(R (R Z5799 u102 102) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2928 113),(R (R (R Z7382 u64 64) u108 108) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3883⟩,⟨⟨(R u84 Z1040 84),Z5425,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1950 u40 40),(R Z6208 u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3068,(R Z7748 u108 108),Z3068,Z3068⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4618 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R Z5573 u120 120),Z1355,Z1355⟩,⟨(R u113 Z2509 113),Z6714,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨Z478,(R Z4826 u72 72),Z478,Z478⟩,⟨(R u93 Z1484 93),Z5705,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2682 49),Z7058,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5101,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u128 128),(R Z5850 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2985,(R (R Z7587 u64 64) u128 128),Z2985,Z2985⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R Z1117 u24 24),Z5452,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2147,Z6288,Z2147,Z2147⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7818 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,(R Z4430 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4710 u120 120),Z247,Z247⟩,⟨Z1384,Z5605,Z1384,Z1384⟩,⟨(R u49 Z2527 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3566⟩,⟨⟨Z554,(R Z4847 u72 72),Z554,Z554⟩,⟨(R u29 Z1502 29),(R Z5732 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2769,(R Z7181 u108 108),Z2769,Z2769⟩,Z3801⟩,⟨⟨(R Z958 u20 20),Z5132,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5988,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z3018,(R Z7654 u24 24),Z3018,Z3018⟩,Z4138⟩,⟨⟨Z1160,(R Z5478 u102 102),Z1160,Z1160⟩,⟨Z2213,(R (R Z6446 u64 64) u128 128),Z2213,Z2213⟩,(R Z3233 u64 64),(R Z4476 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4499 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1172 u24 24),(R Z5492 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2231,(R (R Z6468 u24 24) u108 108),Z2231,Z2231⟩,(R Z3259 u128 128)⟩,⟨⟨Z262,(R Z4719 u120 120),Z262,Z262⟩,⟨Z1392,(R Z5615 u100 100),Z1392,Z1392⟩,⟨(R u113 Z2550 113),(R Z6832 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨(R Z562 u76 76),(R Z4853 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5748 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z7231 u24 24) u108 108),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3827⟩,⟨⟨(R u84 Z969 84),(R (R Z5150 u100 100) u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1791 u39 39),Z6012,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z3029,(R Z7673 u24 24),Z3029,Z3029⟩,(R Z4151 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z5521,Z1254,Z1254⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351⟩,⟨⟨(R u15 Z314 15),(R (R Z4764 u72 72) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1417,Z5650,Z1417,Z1417⟩,⟨(R u49 Z2588 49),Z6869,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4875 u72 72) u102 102),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5776 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u103 Z2833 103),(R Z7334 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3868⟩,⟨⟨(R u84 Z1028 84),Z5181,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1843 u40 40),Z6171,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3048,(R Z7716 u108 108),Z3048,Z3048⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4584 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,(R Z5549 u100 100),Z1327,Z1327⟩,⟨(R u45 Z2337 45),(R Z6648 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),(R Z4813 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1454 84),(R Z5677 u102 102),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2633,(R Z6979 u24 24),Z2633,Z2633⟩,Z3708⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5088,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1606,(R (R Z5811 u102 102) u120 120),Z1606,Z1606⟩,⟨Z2946,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2946,Z2946⟩,(R Z3979 u72 72)⟩,⟨⟨(R u29 Z1057 29),(R Z5433 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6244,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z3078 u64 64),Z7760,(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4395 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4666 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z5582 u120 120),Z1360,Z1360⟩,⟨(R u113 Z2514 113),(R Z6752 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4832 u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),(R Z5711 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2731,(R Z7107 u24 24),Z2731,Z2731⟩,Z3765⟩,⟨⟨(R Z907 u20 20),(R Z5111 u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5860,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2995 u106 106),(R Z7633 u24 24),(R Z2995 u106 106),(R Z2995 u106 106)⟩,(R Z4027 u72 72)⟩,⟨⟨Z1132,Z5461,Z1132,Z1132⟩,⟨Z2158,Z6360,Z2158,Z2158⟩,⟨Z3158,(R (R (R Z7831 u64 64) u108 108) u128 128),Z3158,Z3158⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4510,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1191,Z5498,Z1191,Z1191⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6484 u24 24),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3318⟩,⟨⟨Z270,Z4727,Z270,Z270⟩,⟨Z1400,(R (R Z5621 u102 102) u120 120),Z1400,Z1400⟩,⟨(R u113 Z2554 113),Z6842,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩,⟨⟨(R u12 Z569 12),(R Z4858 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1527 93),Z5752,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2789,(R (R Z7247 u64 64) u128 128),Z2789,Z2789⟩,Z3842⟩,⟨⟨(R u84 Z1016 84),(R Z5155 u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1820,(R (R Z6028 u64 64) u128 128),Z1820,Z1820⟩,⟨Z3033,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3033,Z3033⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4555 u100 100) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),Z5531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2303 45),Z6556,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3385⟩,⟨⟨(R u103 Z345 103),(R Z4799 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1425 12),Z5660,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2602 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3652⟩,⟨⟨Z671,(R (R Z4887 u72 72) u106 106),Z671,Z671⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5784 u100 100) u120 120),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7344,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,Z3876⟩,⟨⟨(R u84 Z1032 84),(R Z5189 u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6182,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z3052,(R (R Z7726 u64 64) u128 128),Z3052,Z3052⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4594 u102 102) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1336,(R (R Z5555 u102 102) u120 120),Z1336,Z1336⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6680,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3458⟩,⟨⟨(R u12 Z460 12),(R (R Z4817 u72 72) u102 102),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1469 29),(R (R Z5689 u106 106) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2651 u20 20),Z6996,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3716⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z5092 u100 100),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5815 u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2965,(R (R Z7560 u64 64) u128 128),Z2965,Z2965⟩,(R Z3998 u72 72)⟩,⟨⟨(R u93 Z1077 93),Z5441,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,Z6256,Z2083,Z2083⟩,⟨Z3093,(R (R Z7768 u64 64) u128 128),Z3093,Z3093⟩,Z4410⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4677 u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1370,(R Z5588 u100 100),Z1370,Z1370⟩,⟨(R u113 Z2519 113),Z6766,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3519⟩,⟨⟨Z512,(R Z4838 u72 72),Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z5716 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2742,(R (R Z7127 u64 64) u128 128),Z2742,Z2742⟩,Z3773⟩,⟨⟨(R u84 Z923 84),(R Z5117 u100 100),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,(R Z5870 u120 120),Z1723,Z1723⟩,⟨Z2999,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2999,Z2999⟩,(R Z4042 u72 72)⟩,⟨⟨Z1142,(R (R Z5466 u100 100) u106 106),Z1142,Z1142⟩,⟨Z2189,(R Z6404 u24 24),Z2189,Z2189⟩,⟨(R Z3182 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4518 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1198,Z5506,Z1198,Z1198⟩,⟨Z2245,Z6496,Z2245,Z2245⟩,Z3325⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4754 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1408,(R (R Z5634 u106 106) u120 120),Z1408,Z1408⟩,⟨(R u113 Z2558 113),(R Z6849 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩,⟨⟨(R u12 Z579 12),(R (R Z4865 u72 72) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1531 93),(R (R Z5758 u100 100) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2796,(R (R (R Z7277 u64 64) u108 108) u128 128),Z2796,Z2796⟩,Z3854⟩,⟨⟨(R u84 Z1020 84),(R (R Z5161 u102 102) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1827,Z6068,Z1827,Z1827⟩,⟨Z3038,(R Z7690 u108 108),Z3038,Z3038⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4564 u100 100) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),Z5539,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3395⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4803 u72 72) u100 100),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1440,(R (R Z5665 u100 100) u106 106),Z1440,Z1440⟩,⟨(R u113 Z2612 113),Z6906,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3660⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4892 u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5788 u100 100),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2908 49),(R Z7355 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3880⟩,⟨⟨(R u84 Z1036 84),(R Z5421 u100 100),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1946 u40 40),Z6192,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3061,Z7735,Z3061,Z3061⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4606 u102 102) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1350,(R Z5566 u106 106),Z1350,Z1350⟩,⟨(R u113 Z2506 113),Z6704,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R u12 Z472 12),(R Z4823 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1474 29),Z5696,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u84 Z2663 84),(R (R Z7030 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3724⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5098 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1640 80),(R Z5842 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2976,(R Z7576 u24 24),Z2976,Z2976⟩,(R (R Z4010 u72 72) u100 100)⟩,⟨⟨Z1101,Z5448,Z1101,Z1101⟩,⟨(R u109 Z2122 109),Z6276,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7786 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4686,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1381,(R Z5598 u100 100),Z1381,Z1381⟩,⟨(R u49 Z2524 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4843 u72 72),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1499 93),(R Z5722 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2750,(R (R Z7172 u64 64) u128 128),Z2750,Z2750⟩,Z3797⟩,⟨⟨Z929,Z5124,Z929,Z929⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5968,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z3006,(R Z7647 u24 24),Z3006,Z3006⟩,Z4130⟩,⟨⟨Z1146,(R (R Z5474 u102 102) u106 106),Z1146,Z1146⟩,⟨Z2209,Z6436,Z2209,Z2209⟩,(R (R Z3208 u110 110) u128 128),(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1229,(R Z5511 u100 100),Z1229,Z1229⟩,⟨Z2256,Z6528,Z2256,Z2256⟩,Z3335⟩,⟨⟨Z300,(R (R Z4758 u72 72) u100 100),Z300,Z300⟩,⟨Z1412,Z5642,Z1412,Z1412⟩,⟨(R u49 Z2578 49),(R Z6863 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3632⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4870 u72 72) u102 102),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5770 u100 100) u106 106) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u103 Z2829 103),(R Z7320 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3861⟩,⟨⟨(R u84 Z1024 84),(R Z5172 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1834,(R Z6123 u24 24),Z1834,Z1834⟩,⟨Z3044,Z7702,Z3044,Z3044⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4575 u100 100) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1309,(R (R Z5544 u100 100) u106 106),Z1309,Z1309⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R Z6598 u64 64) u128 128),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3433⟩,⟨⟨(R u1 Z421 1),(R (R Z4809 u72 72) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1446,(R Z5670 u100 100),Z1446,Z1446⟩,⟨(R u113 Z2616 113),Z6927,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩,⟨⟨(R u80 Z711 80),(R (R Z4900 u72 72) u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1590 93),(R (R Z5803 u102 102) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2933 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3884⟩,⟨⟨(R u84 Z1041 84),(R Z5427 u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6224,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3072,(R Z7751 u108 108),Z3072,Z3072⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4651 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,Z5574,Z1356,Z1356⟩,⟨(R u113 Z2510 113),(R Z6719 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨Z491,(R Z4827 u72 72),Z491,Z491⟩,⟨(R u93 Z1485 93),Z5706,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2705,Z7059,Z2705,Z2705⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5105 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5851 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2987,(R (R Z7596 u64 64) u128 128),Z2987,Z2987⟩,(R (R Z4015 u72 72) u102 102)⟩,⟨⟨(R Z1118 u24 24),(R Z5454 u100 100),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2150,(R (R Z6290 u64 64) u128 128),Z2150,Z2150⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7822 u64 64) u108 108) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4432 u100 100)⟩⟩,⟨⟨⟨Z251,(R Z4711 u120 120),Z251,Z251⟩,⟨Z1385,(R (R Z5608 u100 100) u102 102),Z1385,Z1385⟩,⟨(R u49 Z2530 49),(R Z6819 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3570⟩,⟨⟨Z558,(R Z4848 u72 72),Z558,Z558⟩,⟨(R u29 Z1503 29),(R (R Z5734 u106 106) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2778,(R (R Z7187 u64 64) u128 128),Z2778,Z2778⟩,Z3821⟩,⟨⟨(R Z959 u20 20),Z5137,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,Z5992,Z1765,Z1765⟩,⟨Z3023,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3023,Z3023⟩,Z4142⟩,⟨⟨Z1167,(R Z5479 u102 102),Z1167,Z1167⟩,⟨Z2214,(R (R Z6448 u64 64) u128 128),Z2214,Z2214⟩,(R Z3234 u64 64),(R Z4486 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23962 ok23962)
