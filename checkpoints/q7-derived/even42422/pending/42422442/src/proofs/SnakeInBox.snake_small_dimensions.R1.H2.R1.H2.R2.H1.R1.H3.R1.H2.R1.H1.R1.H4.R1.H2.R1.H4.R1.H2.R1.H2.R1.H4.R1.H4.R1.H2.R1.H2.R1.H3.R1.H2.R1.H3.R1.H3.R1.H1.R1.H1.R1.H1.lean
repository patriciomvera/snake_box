import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 116558836432926) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 864785694911365164) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 15838961772) (lf 1908841) (lf 1908841))) (node (node (lf 1188972292462395396) (lf 3375485) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 532525) (lf 112163071557696) (lf 532525) (lf 532525)) (node (lf 44535523106831) (lf 936833943771676680) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657385143260479568) (lf 7674584201973245181964) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 29139004465157) (lf 900827138327379996) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524279136309) (lf 774704906270769180) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 891797948303196180) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393833) (lf 8560118002699601379364) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 1116999921649516590) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 900815587817930792) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 140748629696550) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3449251) (lf 127556503011396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3375437) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 15033172008) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 9298023799943902789678) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1130538761970434152) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 10940022812) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 123158993305676) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465225) (lf 1130484879725854732) (lf 5436465225) (lf 5436465225)) (node (lf 112434676557187077582258228) (lf 114358739402766) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 99516339626117) (lf 1134996726899245086) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 85770363322396) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 10403102742) (lf 1810587) (lf 1810587)) (node (lf 141303956185273) (lf 1153051257985663012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15101075615) (lf 1135017070347386952) (lf 15101075615) (lf 15101075615)) (node (lf 12953559225) (lf 1116992771199516712) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 1130538758749208632) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 134154378182736) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 98967723868206) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 1135007170112225334) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 8560027915313891016712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 12214255651) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 138552827412566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 1062934733606715404) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 1153035863748902932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546503) (lf 123158389325864) (lf 10671546503) (lf 10671546503)) (node (lf 1564827) (lf 7822203200455068467230) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 11007123492) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675347516) (lf 127554489745446) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414894044227608610) (lf 1117010368419266646) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412128261) (lf 1117004865827602472) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 140750642962500) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 17181802604) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 131404458746023) (lf 116560312827956) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 85221547401228) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 8707691939896383438856) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105863866925062) (lf 15033172003) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505339063) (lf 711654511487467548) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 891797947900542990) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971786519593046) (lf 108861718052886) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1515657) (lf 963877534184423468) (lf 1515657) (lf 1515657)) (node (lf 8389107757) (lf 9298122870339612098590) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 882796796832153638) (lf 15101321431) (lf 15101321431)) (node (lf 141304224751841) (lf 129754720993336) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 100617059360903) (lf 10469621788) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 7084333445201925619756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 13959299099) (lf 7449927751) (lf 7449927751)) (lf 3162411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 138549069316126) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 918828890439909420) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 16375832692) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1188989886728839174) (lf 3473789) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556239) (lf 9127813128) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 1116999920441557020) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 7527091322972686172188) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 1044920335634071572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264583224) (lf 108862657576996) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10551960982613777399822) (lf 1135014320561684532) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 819754091852234792) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 891813891691561016) (lf 843843) (lf 843843)) (node (lf 3383707) (lf 17181474884) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 1135002772065714222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 1130537662727225452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 14227767374) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 747682759690207244) (lf 6510223437) (lf 6510223437)) (node (lf 136905641320629) (lf 135249460641806) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7822230220957683957892) (lf 95668450738216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1116998273120780468) (lf 819741997224230942) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826971) (lf 1071941933532561430) (lf 1826971) (lf 1826971)) (node (lf 1153058410315186360) (lf 7674674288259443916838) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1843393) (lf 963882483530252364) (lf 1843393) (lf 1843393)) (node (lf 1597507) (lf 1116998268757737512) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1130517868833275972) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 1153049061915164752) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 112161863598126) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 8265042170506912530496) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 6789149491433807593480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774704907278172292) (lf 12886237248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 15033417824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 1130537656284774412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618382004) (lf 134150351650836) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429642887) (lf 10939777064) (lf 14429642887) (lf 14429642887)) (node (lf 2056371) (lf 783713205037154334) (lf 2056371) (lf 2056371)) (node (lf 9298167940976408625308) (lf 1062939682415673380) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719037) (lf 1153049059096592422) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413499013) (lf 1135043458626453624) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 8456355880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 13288824902) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 17181884534) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 138550545711156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323533) (lf 17181925403) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935598) (lf 114358336749576) (lf 16040935598) (lf 16040935598))) (node (node (lf 86871016292486) (lf 16644595832) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968418983) (lf 864776894657396764) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 1044920335231418382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775440087) (lf 129752439291926) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 253979) (lf 1135001675037114412) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 819749693805658152) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 936839992360697894) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 17181376568) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1035927981531652258) (lf 136349911810076) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1044949473161969744) (lf 6912794663) (lf 6912794663)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 3825541129) (lf 12080021544) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874249) (lf 7084369475098456277038) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093924) (lf 2097307) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388627) (lf 112163608428616) (lf 12282388627) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 1062934733338279944) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16309182643) (lf 17181016076) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408787) (lf 107212987236382) (lf 14295408787) (lf 14295408787)) (node (lf 11511308765289750364200) (lf 7379562406379015110684) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778315) (lf 738675561106538518) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 127554355527716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12819095695) (lf 1135014320695902262) (lf 12819095695) (lf 12819095695)) (node (lf 12953575599) (lf 954862082686615592) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 12349300792) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 1153035867104346182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 112161729380396) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249747592) (lf 1116991671688085556) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389500973) (lf 1130538762373087342) (lf 8389500973) (lf 8389500973))) (node (node (lf 24740957888517) (lf 11543085091) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702322573461) (lf 16912449614) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 882790748511567884) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028069) (lf 82473304375316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 30238650327047) (lf 100059182333987) (lf 30238650327047) (lf 30238650327047)) (node (lf 94905178124558540946620442) (lf 86869874638878) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 9076626837863919976486) (lf 1040507) (lf 1040507))) (node (node (lf 352291) (lf 117660831105102) (lf 352291) (lf 352291)) (node (lf 680003) (lf 954873077803057192) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1130531062973005892) (lf 7315726437) (lf 7315726437)) (node (lf 3293463) (lf 129757942218856) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154436111) (lf 123156980039726) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 9298113881832055013440) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 13690830883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 711654505716105244) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 698140415144149006) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 7231862349700968775702) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 9150404802561591132190) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 1098968477287219236) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131196) (lf 1153029269094957112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1026915284114751620) (lf 86871887822876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377215173) (lf 1117010363385823272) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 1062958374113345606) (lf 15906676901) (lf 15906676901)) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 3154485289) (lf 12214452278) (lf 3154485289) (lf 3154485289)) (node (lf 8117504253868195217548) (lf 1130493675550572552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 129751499767816) (lf 909421) (lf 909421))) (node (node (lf 783713206178758790) (lf 1032259) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 963856087935942684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1130534357884059662) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805189939383) (lf 17181098006) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269899) (lf 900815587817930787) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 954857684640038952) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818512) (lf 1130531060959739942) (lf 193520556818512) (lf 193520556818512)) (node (lf 141303889002688) (lf 8781713129760258621496) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2751782949) (lf 94568603549726) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044231) (lf 9297969755648862617644) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 1071971070926241872) (lf 15638257831) (lf 15638257831)) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 13690830888) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 7822239238048180518958) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080077512) (lf 1071984265065775208) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579221) (lf 13422805064) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1130537656016338952) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 8781388847497343172622) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295474325) (lf 900827138461597726) (lf 14295474325) (lf 14295474325)) (node (lf 136901614297269) (lf 864776898818342940) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827037) (lf 882790749182656534) (lf 1827037) (lf 1827037)) (node (lf 136905775456441) (lf 17181212708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12953313437) (lf 918844280247222307) (lf 12953313437) (lf 12953313437)) (node (lf 864796144030826654) (lf 900819985864507432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925351) (lf 1130533261190987832) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 17181491270) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 123156845821996) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 9150449851752004452406) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639725) (lf 81372987424776) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121271134789642) (lf 11678277678) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134702591025317) (lf 138552693194836) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 10403020812) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641205941) (lf 101165002326036) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10256777044238822162438) (lf 112163272884264) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 774706005782396958) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1130504672546062372) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 1153030367398641702) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 13087260750) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1135017065582231592) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1130534361507938372) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 17181769832) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 100067638165556) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 1135012667670364224) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 7231952413996934955016) (lf 8523735119) (lf 8523735119))) (node (node (lf 43432789794827) (lf 1597518) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855654) (lf 7526983236581629083676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 1130494775464869902) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 6789149499130388987926) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1515671) (lf 918828892922937388) (lf 1515671) (lf 1515671)) (node (lf 8389140541) (lf 864777998329970718) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 140748495478820) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529118) (lf 8707800052675719594040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88858040197222780681601030) (lf 98966515908636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 1135043453861691432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1098987171132375110) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 385065) (lf 136351656640566) (lf 385065) (lf 385065)) (node (lf 8707854109071898083468) (lf 1130504670667014152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 17180983304) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7527046286976412385308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 1130493676355878932) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9150697582724241866934) (lf 8707610890496253411364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1279055281468424204) (lf 918841538044854318) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 9298023808193998979228) (lf 94566456066088) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821471) (lf 1098969578946330662) (lf 17248821471) (lf 17248821471)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))) (node (node (lf 3825541159) (lf 105563719991326) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 9150404810258172526636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 140751447654427) (lf 16577781959) (lf 16577781959)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 117658348077086) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 7527172396562072010796) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 16846258284) (lf 8121032777) (lf 8121032777))) (node (node (lf 1188989884648439812) (lf 3391869) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 532521) (lf 12885540928) (lf 532521) (lf 532521)) (node (lf 61028331806735) (lf 1130517864806744072) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986913395) (lf 8707601870102859120652) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509573) (lf 107212853329948) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558569) (lf 6715398554930970476572) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 936833944576983060) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 8707691955289546227748) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551816850382935736334) (lf 918841538447507508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 95662746484776) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 140754334040102) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 129755526299716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 16643981352) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 963865983540903982) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 140754334580840) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 136353133035596) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223439) (lf 698140415009931276) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187076642734132) (lf 127552879132686) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 117108525670533) (lf 107212987940894) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184565) (lf 1116978477951549468) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827027) (lf 16845553686) (lf 1827027) (lf 1827027)) (node (lf 1153058410315284712) (lf 1153052357497307172) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1581213) (lf 109964250038344) (lf 1581213) (lf 1581213)) (node (lf 17248559293) (lf 100064014286888) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 891820488761327684) (lf 1925315) (lf 1925315)) (node (lf 3293455) (lf 135253889826896) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 100067235512366) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1053954476615417994) (lf 7527172407557188288576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 8707601867903835865096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 12215148598) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 14362329174) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 1130533258238197772) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 127553281785876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 136352529055784) (lf 12282224791) (lf 12282224791)) (node (lf 2056383) (lf 7895990176750040891422) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 16845668388) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756220) (lf 129753513033766) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 1135019264605519912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 140754334285892) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 17181818990) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 117659824472116) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 90170356359204) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040935654) (lf 1153022668803866632) (lf 16040935654) (lf 16040935654))) (node (node (lf 96217938911371) (lf 15033172035) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 774704900767809564) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 1130512367651176462) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113038991888536552793096246) (lf 114359276273686) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 101165137297544) (lf 1008900885470511148) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389107741) (lf 1134993975972691998) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 1130511269750145062) (lf 15101321375) (lf 15101321375)) (node (lf 141304224751809) (lf 130854232637496) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 127005875364007) (lf 116558702215196) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 7379481350381815316524) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 13959913552) (lf 7449927719) (lf 7449927719)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 10604232734) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 9298113870836938735660) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 16846323828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1188989886728839172) (lf 3506557) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12282405043) (lf 136352327729216) (lf 12282405043) (lf 12282405043)) (node (lf 52232104501263) (lf 16845438984) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443662515) (lf 114358605185036) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156100) (lf 1135014318951071772) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524816023605) (lf 7822239228152575868956) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 1071941933398343700) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693419988264484920) (lf 8560181053094384680996) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 86441664369572064459407374) (lf 900827140072210486) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 864790088797028392) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 1130512370469748792) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 1153051260133146692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 3020251173) (lf 98967589650476) (lf 3020251173) (lf 3020251173)) (node (lf 936859236700815496) (lf 7379562419573154644020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 140754334613612) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 1335336) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 14362001486) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223433) (lf 1130494775330652172) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 17181032462) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 107214061027368) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 864777994169024542) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130534358420930582) (lf 1728715) (lf 1728715)) (node (lf 1153058410180968632) (lf 101166210285606) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 123158188507292) (lf 1135019269370642508) (lf 123158188507292) (lf 123158188507292)) (node (lf 565315) (lf 1135012667535654952) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 13154607172) (lf 1597603) (lf 1597603)) (node (lf 3162391) (lf 1153051260938453072) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 11677581358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 9298059838636526469184) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 7231871349203642138632) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918820095354028164) (lf 12885450816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424645268) (lf 138555109113976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 140747891376140) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 17181081620) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429905047) (lf 13087260712) (lf 14429905047) (lf 14429905047)) (node (lf 1400987) (lf 9150395795362336374814) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 1130533259848810532) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1153052357631524902) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229502117) (lf 136352529105016) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 1117009263874179112) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 16845946950) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 8781713156148537688168) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 12080627764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629957) (lf 698134917183275016) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040902830) (lf 8560226073697495678984) (lf 16040902830) (lf 16040902830))) (node (node (lf 95667109314694) (lf 16912449571) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505322663) (lf 900805692213231644) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 1130531059349127182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775440055) (lf 130851950936086) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1286299) (lf 1135014320024813612) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 864785690750451752) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818512) (lf 11141341222) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304157634752) (lf 8707908139066776682552) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1035923583015338118) (lf 138548935098396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 7379508371979579588652) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1130531063778312272) (lf 16040927463) (lf 16040927463)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 12214255656) (lf 7046897705) (lf 7046897705)) (node (lf 12101532530700077006856) (lf 7379517380278345973806) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108541542600) (lf 2097403) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 13422411848) (lf 16308953267) (lf 16308953267)) (node (lf 100949364581849158054887438) (lf 1130533257969762312) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9224480056519836713138) (lf 82472901722126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283283) (lf 774708756708950046) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511308769138242388008) (lf 7822284264148849655836) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 680011) (lf 747682760361295894) (lf 680011) (lf 680011)) (node (lf 136905775554745) (lf 129753378816036) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14966579343) (lf 107214598553654) (lf 14966579343) (lf 14966579343)) (node (lf 12819292335) (lf 1116991671687872552) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 16845832248) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 11543363628) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249731208) (lf 1135006070600597556) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315497005) (lf 140754334629998) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143932933) (lf 11544059948) (lf 42333143932933) (lf 42333143932933)) (node (lf 103916265447589) (lf 1032270) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027423944) (lf 891797947766325260) (lf 14027423944) (lf 14027423944)) (node (lf 139104933028053) (lf 90169885884436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47830836371463) (lf 100066497314856) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564861) (lf 6420241643651337650206) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 1007731) (lf 1153022670817132582) (lf 1007731) (lf 1007731))) (node (node (lf 417827) (lf 123158389325902) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 963880277192015912) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1062957274601717828) (lf 7852597349) (lf 7852597349)) (node (lf 3326231) (lf 130857453863016) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 136351119769646) (lf 7449468967) (lf 7449468967)) (node (lf 12249124497688531386436) (lf 9150548936441364922432) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735147) (lf 8707610875103090622472) (lf 8523735147) (lf 8523735147))) (node (node (lf 918828892453707908) (lf 13691805772) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508503) (lf 6346391615862070296604) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 1130485979371716622) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511283) (lf 90170020102166) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7896026205551422750854) (lf 878300894926897196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 9297978755151535980574) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1130537657895387172) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 108863999754296) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026919682161262724) (lf 10469310492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 1135024762163740712) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 1130533262130511942) (lf 16443547845) (lf 16443547845)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3211639) (lf 11208351879) (lf 11208351879)) (node (lf 4362461229) (lf 116560447045686) (lf 4362461229) (lf 4362461229)) (node (lf 8707800064226900869260) (lf 747682759421771784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944145) (lf 130851011411976) (lf 7449944145) (lf 7449944145))) (node (node (lf 1543675923) (lf 1597566) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1134992876326158364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1130538755930636302) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117028513516142806) (lf 6789149506826970382372) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1286173) (lf 900815593925050414) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 963864884028997672) (lf 12684992669) (lf 12684992669)) (node (lf 23623114832) (lf 1062940781927301158) (lf 23623114832) (lf 23623114832)) (node (lf 3162371) (lf 1153051259327840312) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 95668115193886) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 810742499382820908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 1130534362313244752) (lf 16577847527) (lf 16577847527)) (lf 3277113)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 639016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 7896026214343152943150) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1130534363923857512) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033287691) (lf 3539327) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 13690847308) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412365) (lf 140747891343368) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867061) (lf 1153012773601722382) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147925125) (lf 107212987547678) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 7527172387765978988572) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 141303956283625) (lf 8707908128071660404772) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15100797085) (lf 918844288233209928) (lf 15100797085) (lf 15100797085)) (node (lf 1581121) (lf 918834384642424872) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1071957876786708536) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 127557308317776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 864791192469504054) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900154029) (lf 82472499068936) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293049483) (lf 13087653934) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915996881045) (lf 14228111444) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 16845471756) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 107762072190996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671546515) (lf 116561319460904) (lf 10671546515) (lf 10671546515)) (node (lf 2056381) (lf 6715398556030482104350) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 882795697320525860) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 114360350015526) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 109959619084328) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1098986071620747332) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 130857722298476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 105565196386356) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 109959619133512) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 7674674271766769500168) (lf 8523735087) (lf 8523735087))) (node (node (lf 43432789794823) (lf 14228676692) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407855638) (lf 7822131141761518780444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 828747553117241358) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 1153012774138593302) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12416376969) (lf 918841537910636588) (lf 12416376969) (lf 12416376969)) (node (lf 4094074909) (lf 9150485867354883948574) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 140754334023716) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902398014) (lf 8781587028970692018232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 136347898544168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1107994370387132486) (lf 7047274567) (lf 7047274567)) (lf 3260711))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 532527) (lf 138550679928886) (lf 532527) (lf 532527)) (node (lf 44535523139655) (lf 882790748243132424) (lf 44535523139655) (lf 44535523139655)) (node (lf 893033) (lf 1153049057083326472) (lf 893033) (lf 893033))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 774704903049543708) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 747682760227078164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117028512710705334) (lf 9002758795676143108132) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312397) (lf 95668451000366) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 810743593928343592) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 1130537658029604902) (lf 15101305041) (lf 15101305041)) (node (lf 3227907) (lf 114362363281476) (lf 3227907) (lf 3227907))) (node (node (lf 2751782921) (lf 109961766567966) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 819749698637578284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 140751448006736) (lf 16577781927) (lf 16577781927)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 123155906297886) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 7822338316140471222316) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032745) (lf 15973179502) (lf 8121032745) (lf 8121032745))) (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369129474180087848) (lf 116561118134336) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 61028197556295) (lf 9127026696) (lf 61028197556295) (lf 61028197556295)) (node (lf 111830139851395719213236274) (lf 1153011673955860492) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 783712102304301084) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 10403086356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295481) (lf 1153022670682914852) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960965571011592206) (lf 963877534721294388) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 954858784151683112) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 882806692436803640) (lf 942181) (lf 942181)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 16912449576) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 1116988373153202222) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1071986464089030764) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 138552156323916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 738675560435449868) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028083) (lf 129751902421006) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117110136348821) (lf 94568939094056) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 1134992876461064220) (lf 16711622837) (lf 16711622837)) (node (lf 1827019) (lf 1044920335768289302) (lf 1827019) (lf 1827019)) (node (lf 1153058410315284664) (lf 7231952430489609371686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1843357) (lf 112163272900684) (lf 1843357) (lf 1843357)) (node (lf 17248559289) (lf 900825483422728232) (lf 17248559289) (lf 17248559289)) (node (lf 1925283) (lf 1130512371275055172) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 17181573200) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 105564793733166) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 900825483825446976) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 9002749773083725561864) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835717) (lf 13087719478) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 136354475212896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 1071941932861472780) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618513108) (lf 129752305074196) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429708439) (lf 138549404860456) (lf 14429708439) (lf 14429708439)) (node (lf 1466539) (lf 9150368773764572102686) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1044925283906158628) (lf 14832738461) (lf 14832738461)) (node (lf 1711436586065690684) (lf 130853024677926) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88255274414891845003001860) (lf 117660831432790) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 112158642372648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 936857584546742342) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 135256305746036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 123157382692916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 2056219) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 107761266884616) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 783712100156768284) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 936833944174329870) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 1153035863883120662) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269787) (lf 1116987276527599660) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 783720896249823272) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 891803996086911014) (lf 14967038111) (lf 14967038111)) (node (lf 141304224555201) (lf 134152767569976) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005338427527) (lf 117658213859356) (lf 127005338427527) (lf 127005338427527)) (node (lf 47834058006599) (lf 783720898397323308) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 13959651408) (lf 7986798663) (lf 7986798663)) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 11543085096) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 9150548925446248644652) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 16510050422) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490004103) (lf 3539325) (lf 13490004103) (lf 13490004103)) (node (lf 12148170899) (lf 138551351017536) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 1044920334828765192) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1153035863212032012) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 89620667678748) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 9297978754052024352796) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553853078) (lf 1130537656821645332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1693419988130267192) (lf 8781541981979301953572) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10671546511) (lf 963877534855512118) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 900818886352863272) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 936849887965347896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 114362497499206) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 3020251149) (lf 100067101294636) (lf 3020251149) (lf 3020251149)) (node (lf 8560226109437932765320) (lf 9298023803242437673012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501035) (lf 1099009161364930670) (lf 8389501035) (lf 8389501035))) (node (node (lf 24740957888523) (lf 548904) (lf 24740957888523) (lf 24740957888523)) (node (lf 99517816152213) (lf 15033172046) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 828747552983023628) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 1153052356020912142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 98966985670696) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 900806791724859422) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 8560118003799113007142) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 112163273293900) (lf 303139) (lf 303139)) (node (lf 581699) (lf 918844280247222312) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 16845930564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211543) (lf 1153052360450097232) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 116559910174766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 900825487046672448) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 7674593206973476683784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 13087801408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 16644030584) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 140754333827084) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 6125057705276382412822) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 7084369466302363254814) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1071946881670430756) (lf 6510338135) (lf 6510338135)) (node (lf 141304224653501) (lf 1153056755678101542) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229436549) (lf 138549404876924) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 1135023662652096552) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 1044943975603830854) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 1153055660864077932) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 105565330604086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 1153035862943596552) (lf 7449976937) (lf 7449976937))) (node (node (lf 95668115988618) (lf 16912769148) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968320663) (lf 918820090991149084) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1062934733740933134) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775308983) (lf 134150485868566) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302683) (lf 819750793317302307) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 900814488306286632) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818512) (lf 16845684774) (lf 193520556818512) (lf 193520556818512)) (node (lf 1157563659344150720) (lf 8781695115361749106744) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1035927981061849222) (lf 10470015004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 7527082324569524437036) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1062963871671484496) (lf 16577798375) (lf 16577798375)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 7046766601) (lf 12885426216) (lf 7046766601) (lf 7046766601)) (node (lf 114912455614661) (lf 7527091332868290822190) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 1062977065811017832) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 123158724870216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 1071941932593037320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157))) (node (node (lf 10537312389) (lf 878296495940796446) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 9150449837458353291292) (lf 106115288719541) (lf 106115288719541)) (node (lf 614427) (lf 1130494776001740822) (lf 614427) (lf 614427)) (node (lf 141303956300009) (lf 130852890460196) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8191210140077751713934) (lf 900825483422728227) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 1135006070465789992) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1044936279022436408) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 130855172161606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 4094009357) (lf 116559775957036) (lf 4094009357) (lf 4094009357)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1130538762775740532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 11543273516) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859493557) (lf 123159530176596) (lf 134702859493557) (lf 134702859493557)) (node (lf 15034097868) (lf 1130512367516958732) (lf 15034097868) (lf 15034097868)) (node (lf 139104933028021) (lf 8707601874500905631764) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447049751) (lf 105564055535656) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 6715389548831227346974) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130494776941264932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007723) (lf 107763280150566) (lf 1007723) (lf 1007723))) (node (node (lf 1351843) (lf 136352529055822) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1008916274136809512) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 134155988795496) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 138550143057966) (lf 7449468943) (lf 7449468943)) (node (lf 12248998395249496195084) (lf 963875881829974080) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449960527) (lf 9002758780282980319240) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171471) (lf 639011) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 6420178592157042720796) (lf 65424633258007) (lf 65424633258007)) (node (lf 1531287650685304900) (lf 738675560569667598) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 69827109511255) (lf 8560027923010472411158) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237141) (lf 819749701120606252) (lf 1237141) (lf 1237141)) (node (lf 4362575917) (lf 819742002056183838) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 1107975678689460260) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513899808129212) (lf 114361557975096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113556504708) (lf 94568469331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 117656200593448) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1071965573368102982) (lf 16443547813) (lf 16443547813)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 385069) (lf 117659958689846) (lf 385069) (lf 385069)) (node (lf 8707854109071898132620) (lf 1130494775062216712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909417) (lf 134149546344456) (lf 909417) (lf 909417))) (node (node (lf 3422740499) (lf 734173611149213724) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 85770363011100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 140754333843470) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117028513516142774) (lf 91270471270436) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1279038238836817932) (lf 900815587818102830) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16980091053) (lf 1116987273641295912) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490641) (lf 1071947981182058534) (lf 141302345490641) (lf 141302345490641)) (node (lf 3187075) (lf 1153052358839484472) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 7084369473998944649260) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 1130537660848177232) (lf 16040911047) (lf 16040911047)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 14227767336) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 9297978763947629002798) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1130537662458789992) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 13086867491) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 116561923440716) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465229) (lf 698136016963354636) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 101164599672846) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408773) (lf 963877533244899358) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 9150503880653881835548) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 141303956283577) (lf 8781695104366632828964) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1581215) (lf 109964249645128) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 100060793061416) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1130534360702631992) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 129756331606096) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 138550008840236) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 9298113876334496874550) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 6789140484234552836104) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479093899) (lf 12080930868) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702859460757) (lf 123159664394326) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1044920335097200652) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 108861583835156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 117660831105064) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 7527055295275178770462) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 891802896575283236) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 8560226090190170095654) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 954875276826345512) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1107993270875504708) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 134156257230956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 112162266251316) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 117656200593486) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 101164197019656) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863667727) (lf 14362001443) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957927) (lf 9150296715071022415900) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1130504671069667342) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975162423) (lf 101165136543766) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1220745) (lf 94568939372588) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 86869874950174) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 828753601303609382) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544365527102) (lf 1153035866164822072) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 105563585773596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 138546921832488) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1130538759688732742) (lf 7047274535) (lf 7047274535)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362444841) (lf 12214845494) (lf 4362444841) (lf 4362444841)) (node (lf 44535523139599) (lf 891797947497889800) (lf 44535523139599) (lf 44535523139599)) (node (lf 893009) (lf 81373255860236) (lf 893009) (lf 893009))) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 9150359765465805717532) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 1130504671472320532) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 1153012775078117412) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 107214061289518) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 819750793317302312) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 1107976778201088038) (lf 17248821469) (lf 17248821469)) (node (lf 3260675) (lf 8560226106682844512324) (lf 3260675) (lf 3260675))) (node (node (lf 7046766631) (lf 112160789856286) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 7379562415175108132908) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 15570526312) (lf 15503777959) (lf 15503777959)) (lf 3375425))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 2751766537) (lf 136350046027806) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 9298077842039919706156) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 16846274670) (lf 7047028777) (lf 7047028777))) (node (node (lf 9740205152082650513412) (lf 3441021) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 10402988040) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645553156114) (lf 1008913529384468508) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 66524279136297) (lf 783712105525526556) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 16845537300) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 107763145932836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 1008913530995081268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 95665967710248) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 1130511270958104632) (lf 827427) (lf 827427)) (node (lf 3547567) (lf 135253084520516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1032232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 1116988373556199470) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 1130534364192292972) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 10603749406) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 13691240524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 1130493675819008012) (lf 5436448841) (lf 5436448841)) (node (lf 136905641320661) (lf 130851414065166) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117110136283269) (lf 107213926793256) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688377) (lf 774706000279437342) (lf 16711688377) (lf 16711688377)) (node (lf 2056415) (lf 1130531059885998102) (lf 2056415) (lf 2056415)) (node (lf 1121531563521933496) (lf 7305739406784581795878) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15101075613) (lf 954875284275494988) (lf 15101075613) (lf 15101075613)) (node (lf 1153027620231151800) (lf 954868679756480552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 936856485035114564) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 8781695128555888640080) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 109962840309806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 7822320312737077985344) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 1153011673687425032) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552966797) (lf 12885426211) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1098963530625744908) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 130851816718356) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159239) (lf 138551552344104) (lf 12282159239) (lf 12282159239)) (node (lf 1466523) (lf 9297942726354516951070) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 1130531060825522212) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 17181229094) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 123158389571680) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 138546787237928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1130517868967493702) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 17181868148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 136351522422836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 130852286586990) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 108860778528776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 16643981347) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 819740897712603164) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 10403037198) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 127553416003606) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 237595) (lf 1116999921515298860) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 810742494416699432) (lf 12953559213) (lf 12953559213)) (node (lf 123160269340830) (lf 1130512369261789222) (lf 123160269340830) (lf 123160269340830)) (node (lf 141303956119745) (lf 135252279214136) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 783720901618548780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 16846028880) (lf 7986798631) (lf 7986798631)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 11677319208) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 963864886713696300) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 16846340214) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 12885934144) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465414) (lf 1130531058946473992) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 129751768203276) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925139) (lf 107212853723164) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023593) (lf 819740902544556060) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 1130538756333289492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956300021) (lf 114360215797796) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14966579351) (lf 1116999922186387510) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 918833285130780712) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130517868027969592) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 8560226107782356140102) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 105564659515436) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044945627757707400) (lf 7527172400960118521908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389501005) (lf 1108016360619688046) (lf 8389501005) (lf 8389501005))) (node (node (lf 42333143932939) (lf 1597480) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322573477) (lf 16643981390) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 1130504670935449612) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 1153055654555844622) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371475) (lf 107214463729704) (lf 47830836371475) (lf 47830836371475)) (node (lf 516147) (lf 963857187447570462) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1107970730551590934) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 8707691956389057855526) (lf 1024123) (lf 1024123))) (node (node (lf 319523) (lf 116561319460942) (lf 319523) (lf 319523)) (node (lf 614467) (lf 109956397858856) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1044942876092203076) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 1153056758496673872) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 9150539929242110165056) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 91268592222216) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828892453707914) (lf 13423370312) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772698647) (lf 16912466044) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 698139315632504846) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040562678857908) (lf 6789140491931134230550) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118209782210711) (lf 878297596391964716) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 7527091324072197799966) (lf 2056347) (lf 2056347)) (node (lf 6510338127) (lf 1098968479434702884) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513900345131228) (lf 107764488110136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1026919682631049378) (lf 138551552360572) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342661) (lf 116556688949288) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1130531063107223622) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 1153055660998295662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 112162400469046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 738675560167014408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976913) (lf 127552476479496) (lf 7449976913) (lf 7449976913))) (node (node (lf 95668115988614) (lf 16913031292) (lf 95668115988614) (lf 95668115988614)) (node (lf 7010591510958326464662) (lf 954848888546983964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 135249997512726) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269907) (lf 864786796906020910) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 918828887084204072) (lf 12685058205) (lf 12685058205)) (node (lf 23623114846) (lf 1044926383417786406) (lf 23623114846) (lf 23623114846)) (node (lf 141304157438144) (lf 1153049060304551992) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8486322024707295297670) (lf 10603528222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 7822230229749414133804) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 1130533262801600592) (lf 15638257863) (lf 15638257863)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 13422362664) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 819750794927980590) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 1130533264412213352) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 1130534357481406472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329415221) (lf 90169483231246) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12147990677) (lf 878301993499017246) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 9298023790048298139676) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844098957338) (lf 1130504671606538262) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 141303956299961) (lf 135250937036836) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302685) (lf 900825483422752832) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 864791188308672552) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 1130531062167699512) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 134153707094086) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 117659287601196) (lf 7315234829) (lf 7315234829)) (node (lf 5302231115) (lf 7896071254737473241142) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 140754334679156) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270128132100) (lf 13087637548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 136353669906516) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034097864) (lf 936833944040112140) (lf 15034097864) (lf 15034097864)) (node (lf 136905641205973) (lf 91269397528596) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256777031044682629126) (lf 112155286634531) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548459) (lf 774706002561171486) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 828752501791981604) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 108862791794726) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 138551552344142) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1117002666804314152) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1071964473856475204) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 135255500439656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 11677974574) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124497688531386380) (lf 1116998269160849472) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 1153012773199069192) (lf 8523735143) (lf 8523735143))) (node (node (lf 25840603750411) (lf 639043) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 6715326497336932417564) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531287650685304852) (lf 747682759824424974) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 69827109511223) (lf 9076536757075279380502) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1237129) (lf 864785697394393132) (lf 1237129) (lf 1237129)) (node (lf 4362575901) (lf 864777995108745246) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 1130538757407031332) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 8560226100085774745656) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 95667980976156) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1135030259721961512) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1130534361642156102) (lf 15369543845) (lf 15369543845)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3342711) (lf 11208417415) (lf 11208417415)) (node (lf 4362461225) (lf 123157516910646) (lf 4362461225) (lf 4362461225)) (node (lf 8707854107422429315212) (lf 828747552714588168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909393) (lf 135249057988616) (lf 909393) (lf 909393))) (node (node (lf 12013707411) (lf 107212853018652) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 6715389547731715719196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 738675560972320788) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1117028513516011702) (lf 8560036937906308562980) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1279055281468424212) (lf 918829992434565166) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 16980091037) (lf 1135001672419213352) (lf 16980091037) (lf 16980091037)) (node (lf 15101321425) (lf 1130534359494672422) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 1153055657374416952) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 100066161770526) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 7896026213243641315372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 1130538760359821392) (lf 16040911015) (lf 16040911015)) (lf 3391803)))) (node (node (node (node (lf 1335435) (lf 3293515) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 14362001448) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 7527136368864564609070) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 1108013062084804712) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 13087260707) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 117661435084876) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412361) (lf 698139315498287116) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329169461) (lf 108861181181966) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670933) (lf 1116999920575774750) (lf 14295670933) (lf 14295670933)) (node (lf 16711622839) (lf 918820094346887196) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 936833944711200790) (lf 2056413) (lf 2056413)) (node (lf 136905641238713) (lf 1153049058962374692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1843359) (lf 1117002671837872200) (lf 1843359) (lf 1843359)) (node (lf 17248559295) (lf 963870381587218472) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 1130537659237564472) (lf 1892515) (lf 1892515)) (node (lf 3211535) (lf 130855843250256) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 11543756844) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 954863185017077814) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 90169080578056) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 13087703092) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322458773) (lf 136353804124246) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1130531059214909452) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 114359142055956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642899) (lf 123156241842216) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 783713201815928862) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1130512369127571492) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065756268) (lf 1153035864956862502) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 29140078370853) (lf 116561319805012) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 963882476215304232) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 135255768875116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 12080234548) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 1135023662786642004) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 8560117987306438590472) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9961448981879698046982) (lf 14362894422) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669491) (lf 9297870667660967264284) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 882790748645785614) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975031351) (lf 107762206408726) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1515669) (lf 107213927071788) (lf 1515669) (lf 1515669)) (node (lf 4094009373) (lf 9298113863140357341214) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 1130504672680280102) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 127555697705016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120685952352403462) (lf 112160655638556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 6715398563727063498796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 140754334302278) (lf 7986864231) (lf 7986864231)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 368681) (lf 109964048269376) (lf 368681) (lf 368681)) (node (lf 61028331806791) (lf 1130512367248523272) (lf 61028331806791) (lf 61028331806791)) (node (lf 860241) (lf 82472767504396) (lf 860241) (lf 860241))) (node (node (lf 46731190509587) (lf 878301993364799516) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772813353) (lf 9297933718055750565916) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 882790749048438804) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 101166076067876) (lf 2039929) (lf 2039929))) (node (node (lf 8117414155484147122316) (lf 963877534318641198) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 864786790262095912) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 1130538757541249062) (lf 17248821457) (lf 17248821457)) (node (lf 3416479) (lf 1153035866970128452) (lf 3416479) (lf 3416479))) (node (node (lf 31338833174537) (lf 10603839518) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 864785691690139692) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 16846225512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p31657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac33351218b8a1842885d10b0c89447e1128350a15f42bc405511d82fa04a288dc1af0bce0b5c0ee5119835e17a40ee51178be20b8a88ac25103b5444e12780f0a1e301340b147d7859e1c1c15087d721e1444642387dca21f1494237510d84a6076a885c5a10d8942965578659159914361da84192149142e28585230a19412603d9048a21312fc28451078d0e174c2d65101a20204e2335c3b30cd54416022817b219d440e16b90f09d0300b40148e80a2031ebc40b50ff8bca13d41f450fda1d2016c87dc863010e1e4e423879285ef17e403783f885eb0bd419e82f6a1f3171c38f86148fdf06b43f750f78d8a0a3c32750f1835e43c287ac24f01dd1e8643a87a0a1e742dc04350f18bba018c0ee43f3876a0fca877c1af01e60b3c0ee90ed82721f6e3ed87af90ce1eba165c07507ed0b1e1658335058d40be03d902e985b05142b2850897d304642a084e68dc31634370885910fe21ca367c4210b92183a364c6c9185a0d845f446c986b20d4c1aa8bf08c9f1b3c2c986c88c97193c2c8864aa1d712b429c8478a1d3176c30444db89b614d2873c09d0191439634386c6a1c71a1c2e986c685bf0b8416f8350a1c30e4c17750df8b5200927acd0db1f3519b67ab8f5b0cda3d6286ecf9f1f3619b47ce48658ff621920e1c1ad006608e40e150db9f421c1c7aa50d98d0e4342066c09d01991bee29383508def1bdc2cd86faa08b0e4482250d781d6087c04e824aa1ab226c3fcc331100e1fe2869c2db112a1fb643d87eca1a317cc37a42ed8dea1bcc176850685cf0b9c28350cf813a032a866c17102d6032a865c09d01d143260dc821f004942ae02d90aaa18f0b440ee50c5803216b2861c5e907cf0eb41f34fc59f8a1c1c7b350c1875a019c1f448718fa6219c43850bf85160d4285ec7031ebd42ee19c834b048542e60db85f70b5942de334878aa16b0ce429a50b3a16629a434c8a60a1671a6c34e8ab8a16302143e7c7cf215f21fc3c647e790ea1f9a856c66910bd42ae1d683e7010a2046408887d0f15223e4478891105941c600b9070a153087413250a78946286a686cd9f053a3432443c4d51063221c43d8830a14b010c1ef48838bd618423bfc8830efe212c2b7487986ae0e723c0c78110f10f161d583c4a14721f440850a18a4214cc238509f835a070a3a0c72f0e81427613286668d131ce4344509b875616d420583c48d131a2429a47ef853a16dc01b81c48faf0c443eb887d0fdd426610e80a301cd425e360875288ab10dc22a40d3828a15940ca40cf819e003406950958a7a0f2c238509382d20e2406e81888d7b1af435585aca1231cc436a8758a11f0d8431a8744a11b21444298802a1171cdc29f86b30ead422627d908796321f123aac5430ea9421639b87530eaa1a1c2e685aca10706d402085d50572074a3bcc04d07b51dde00487790eed42062b8875d20ff3f7c424507d8b920f6283dc5cb0c250b8e0db82e303d941e62db81c2a0ef136426e8534a0eb15a40d550738be207b2838c01d01d141be1498350a0db14f423a506b85160bc2834cf551f361c147d147f1a0ae1fc2828c16b20a1419e43387f2a0cb0ecc0da804f0049418e25f8534a0c3105c829505fa0b618223d3c87f0f4d41761b281aa99e333c46778534a0b7415c43050598bae013c1ee480f908e203a82bc87f0f9d415620d90538bde413a054c1710151414629a833b02fd0fd61da83f4a09f0ed41fb504b8bea17f41335049876a412a3e0d0490f813fc6328826a8f8f1e0c3e347898f121f0239fc72f0e7d20ae7f8882aa09b1874331504b8bfa0fda824c8911091411e088811d0049411610e826aa08714f427243fb876a0fea820d02b0ae140fe1da85fd07f507be0db85fd03dd40f629c84ad08e140ee406879b90ea1e6a414c89110511ea643387a8a0731a1c36250378a7211c281ac53b06e240ce39b8754a06321fc405502f8bfa07b241ac891106940b63db884a8f071e0c41547898f1221242b8502b9fd6212a41cc85310712c663c0883695c32c645ac81a315c12c660ce8b18a053203c42387d4a04f150c23b47eb86ce401a3dcc7eb10f61ee258cc197163140960b6817101d11d0e34d835d0e85408e3f5887b110d408610e8266a03f17b430746198b1e1bd230bc6170b1e186280ec59b0b42198a80dc58f0b22198a80cc7851115405e055862b200d4056447889110d1404e09383d709d921ae3c1886a9fef0d7c7fb50119fbe2202807c7310ab619643ac4fff86b63ffa806c2f920170d141375009837206ec1a85007843a0922802c73706ea190c3ab50038e5e1d0a800c069012200340744fff8e5e1a6c3a14ffd900a0e723f0c7ff0f6f22143db47758eea1f8410d47e9910a1fa27fdc3b7077214d27fcc0fd0d2a139a7fbc6310e893fd61458ff3843a0db41a8417782ce05da402cfeb0ffd19ae2e983de8cd321f43eb40ef8cd2166433540ed81da005407747878f0e201242bc77510ae16327f8c86d112d3fbe1c8876a9fdb12fc2734feb910a220a7f4c06901d13f8e3988fe29fcf1ff47f2c8910f813f8e2ae81690cb20e343ae81891fc322643e4c8530f913f7e448888e9fbb02ac1244fdb86da09123dec88f11221ff23c2c7850f793f6651d80b515453f5e251854f0ae13f560b3835702ed3f4e0b485530702061a7e8c43d08dd) (ReplayFast.packedGroup 6 0x3c2e33f8f109daf13d478b4ed5984604d460b4ed180da0242767c5ed0e2245a2766ca5f155e0c2c5414baf836e17dc0f68025052203ea448c583078921663d0877a85ef3a5c787885911220bdc89d8f0909022a4a17bcf0f10b222445d78f0f10b222440ab806f05ee3fdc0b08ecd00ba3c1c7888f171dea3c2c77f4ecd9daa3b3c7688ed71d9a16d402f808a9e1716d40454891a0f201bc4488f0708163c4242cc8591d2d2e7618f82f490b33c2c89d8b9d1e1e2a4c78685eb10b146561ee83db0ba6139a785d189173a3c3c5d7cbaf09023c2a5d7c161175e43fc77f5193812a1dda848d0911dfd46461008ef49e1b120c2408f0ca31f1384335518980de0fd25cecb9d1d2d44ee0378890973b4624036806f173a44ea8c6c15d09cd462e50d849f1441462689d91890be221628c4d13b11222e760ab8161173945fe2f58612973b3c3c8bf85c9173a461e2f68612973b3b4c17a8b9ca2ff3bfc0fc8ef4973b3c242408f171dea0b5c5ce47f581e61fd289dcf0f227601bc85e515d887e02a269fcd3d1a7e14d2806c393201944ee78783f5217944562e28612a223017c12885dd03b53c7633f86771e39426e226909aa20f173c1ee50ff84263c4284bd1850bd2094484b50ada03a42b287ec5eb20993a66240847f1d3142f678484051e21425e40d87df03b5424610981f91ded423e2fb81eaa0f33c241ff8f069e1719fc78550138f5200227fbc5fd07f122462f783f881f33fec07c42ed8bf60bb2442c40921f9022e2ee808a8feb019c3fa487f876645fa43ec055227521d602c911490df0ecc883486d80ce444242ec3ad21fd216e033915c90a71c0485e4851835a41e2423c72f211d211639b90969087155c84844558936115241fc53d2025060e0b48182831305a40c441c1835a07020e3c1ad038d07160d681c482f3059c0bc417582ce05d21e1c3ab07850f261d583c8831705a40c5418782d2061a0c2c1690309077e0d781de83b306bc0ec43e9875a0fa20edc1af03b51d7e398875e8eb71cc43ad47598e621d62403c72f1fed1d0e39787428e8b1cbc3a2475d8e621d723e5c8070f951efe40387be8fcb214c3f2483d90a62142413c853104d10ee423843a8f63211c3d847a3908e1e8a412c86d10492076436881c8fc722143f14331910a0cc2411c88510451a1644886848fef22443fb477d90ea1df23ccc87f0f311dce43e87728d0b21bc342458d90ba163240fc85b0b19145e42185168fef20f428b47e5908a145a3f1c83f0a2d10ee40f843a86631fdc198421b8fca086a3bec7e3043500263be80088ef71dec00447738ee600228c2c5e900ce12041f351838bea0fca8b0c06122c14466033911885ef0ed417b42cb876a0b2a0e1c5bd0385430e03390c281a705b406947558e6e1d52849c55d21251fbe10687ee8ef30ecc3bc507d876641f283dc5f120f503ee0b780fa8d271ce434942278372089a0f5c1b703d507a60db81e888870edc221417f82d605fa0eac1b503a9074e0da81d2839f06d40e741d1836a07420f3c1b703cd0f6e1d983da87c30ecc1f046298e7618a23a9c7370ea51d4639b87508e9f1cdc3a743f9876a0fe214ac1bb052913261dc84c8832b05b40ca47578e6e1d5a8c0c36320050f761d983dc87b30ecc1ec45038bf2140a88bc077222d07be03d81eea0b30ecc82c50058a86401274ac06100ce3a528bfc46707b945f61a2833f05e145ee25f8504a2f304ec01251778ee21acc3b7424d8f4e0422123c247066e09328bac419209d45ce037904ea2e301bc8b7c5f5209d44f630e86449feb173c89e47fb87263fd23efc7fb0fbd451e1009146a2db10fc23a50ad8be61bca3ebc2010fad20de28b883709f5022e1008705011642b43045129836e0b942fd81e8905f06dc89444d589aa212c442882ea2d700bc04344df830206aa07cc6890a6a03e426444db89be136a1e3c3ab078d07760d781dca28f06bc2ee9146a21b0dc41a8487b8056021a420c1af221920de41b887b108144ee2ee9114a25317ec89450ef8c3e14d2432c07b207d1e564328794a1db42dc04050818a0244ea1fbc5ef076a0fda281c3b500f2140c1fc487780c643ba439c53d09cd219e5f481aa87ef0ff41fb46e38aa242022efc5df0dc521662e486128f3b21f43ce47f585ae13d487691188fe722443fa83308f67219c3f946e38c361b8c439887710fe1fec42c87b30b1a001c09c486790ce1e4288ac1af03f644528b4c6870de5459e0fd8086a2cb171404451638542134c08451618bc212341f3515f8b42199a8aec2cf2231456e03185e721dd45661da85ef083e0fda817c1b7205d44c637191310fbd41ce37682f489db06dc83944e989d2146c27651578dda142a1efc3b307bd45561f3915381c245463d08814a29f17b4308514d868a09928a5c5930de5452609c88090f5721f43d55147859e077289ec3b3009244f2045c1af011545160798138a28716742cf8024a2230eb416b90ff2232206688888189017202c43f91418f1a021a89fc3b50b8a012420b913d88da0f7289dc4fd0a6944e60c980e8a26f17c430851358d160d42899c4170c2544c63fd8876a25f21fc42c858c83db06dc0f6512d8f1a020a895d0af0105431e00e80d08117179c86340898c3a1922000c0890002022a894c2e503d9449e1d5802f078d449630e8666a247)) (q (ReplayFast.packedGroup 6 0x81c309842719214c4e118892699970824493496b8a4214cc1d98477262a08cc4ad93192626148429983b308ee08cc4ad93190b2a0ce4317896b19954c66119859507660ce429084510cf636bc3178dc112d725ac91f8756a62b16541d99315046e256c22881d11a754c5e33d8daea62b074465253138cf632f24a7c16f02e2253c4a68024a62308cc65248458a7e0dc4422530f8bfa01ec91841cf8572073a986c0b502f14c2e1dc83b50a0d4c262e785cd09c54c1e7fe8744a60b1594376814f0a114c0e39d86230a694c062a8873102ce1f8a97fc4bf09c9075615f81d4a5fb088c13552fb87660edc23752f98d5a1afc2d652f78aa2499c97ad07f0add4bce2cd858f0d954bc6219842b0bde0fea933c38724cd4bbe8168570a5db0fac21452eb8ba6463c1ef92e9818605fa973c52b0a4a1422972c18925c71f042b74f8f896e11ca7becf7d1cd6100c7c752e186ee1d4a969c54725a543de87b82c084db045c16341d58baa0752134c26d067e09a2937c11909c945f68be82668e131d6c937830b0e1113ee36a84faa5ab14ec96a52df8bf607a296ec4c701f54b6e28d8508a5b3196c96bc38d0abe1d72945c0fd25154b563b29032a1ab1cc436b828921aa1d6a07bc68f01ed3fc606a8ff0a4cf154493352d386ee40ca968cfdf2531408e34f9022a59f10dc22b44fb897a13ea966c76125971ad43a952c983c24382963c64f1f8d4b161c192978aae4a5a961c3830eb54a662ad9298a5830d7434f9002911f12f436a84d7111e1d6a95fc55d071a4a6295ec65b0eb94aee14582c4a5731acc95752b78b9e0f7a95ac7e511154ace368812b05e94ac62af9268a55f0dd43b092ad8a761d4a930d26108a54aae21b8452a553047c2735015a02a1a02953c1d705b1408e1ae902320054a961c28559026a1b640c582db25471fb43e252a18ba60f7294fc07304d54a767ef875ca537130c07d48338f7e20ca94cc6590eb94a5e36a875aa52b090c949c5d103a54a461b1862b0e894a3e08b82c4a51b12fc28347098d3a1c22945c6950589125621b8494a51301cc0125287907a15aa8d5c5f323554a161c6875b25073f840c452818bf20fca415c82b091d49ee2ad843724f549fe330875ca047408c153527d91263fac3a1527b8eba20ac24a5279868a091293bc4bf09c549d634c9002a4e7156c93452718d324602937c7811129209e4138898a4db1f9444c526b8dbe1d6a934c38724cf1b5c3ad5265a03645fa3ddc8250f7520e641c8898a4c717e48b95261904e222a92fc5d5039d49762218534a4b722244128456a4b3138c92bc04d220d49562e686c724a71684322525182561b44179524f8b96073a926c07907e9492e2e191eaa493172c923c04103a144ee20f913aa267172489947f1a40e0a7c3f852458b8e48fa90ec055010147a690e91e8a48717a40ed510d8d961b14145910c81ef03dc14a5241805a42c4915521da43a1f5291fc5eb0e36184291ec07522dd4676269919c9daf01cc76b523b812a076491cc0df246f04b43bb487d8f1619a443e515f8b36457a91ac04703a1488e2eb9222a467081c2e082a301021f3c0e252178096485a88ec045223948c62eb804f23a148be0f587fb03d90b8e03b82e2a45b012c2ea82bf03a548ae2db91eaa453175c02783e08c4b08c450642278c4a089a913c5a10b221b2a912c02900aa0212911c04f07bd4886043878d20ae47aa3d4c7a90389487e20a887ea43b1e4c000521b8b92108443f518f809a463a43fc04910fd145e1e383c5097a115c4128516a43317248fb48418bc62102873c17b21cd485e2e59215856e074a909c5e310e9481e14f9206a423171c38d860ea41f1e4c040520d80f2414a905c4452413170c1e251f98bde47e2903c5c1038948162f0802908fe42aa901c11f0589480621e8628a3ff17bc30951fd85160bca3f8c7f106211ea63d48108a3f7021485b81daa3f3106c16551f7882e0f728fac5fd03d547ce1f388119022020a8f8c77323df1e5c05b51ed87fe017a8f5c0330462427a8f4c039053a07128f3c5d503a5416e01d8401038a416c87451e585160e4c17951e38a3214228f0c58f209d477e1b69006a3bb047c7f651db827e03ea8ecc04100da474a8ebc5cb03a147563f88312a3a717c42e591d183da07ac0e987fb03a1473e2eb81d2a39b0cfc124477b8f361dea8e5c043084602428e4c5d703a145660379158a38f01bc82951c580de107c04847a98f521f4a8dec043084a024278bc2fb05ea0b3c5cf44798bba080c0ed447388e6147423c4ed784c6423a74bced71da50bde17b8e969e2b21242b742f7a37a055c17b8f0f09023c547698aab09ea3c5c33e8f131e321c548d64f159e1e19dc78a51c3871e0e9a8e0c56f237f1f8c42551bda37a3c428a9c06122c209548a951bd8cfe3c3a8ddc28b058146e62fd81ea844b08942d651b789c20f828dac255149546ce2cc8644a3630c2453351af83f2216a81dc5bb012a00d411b80b720760f12785d01b11050bde17b8f0f1e16107c78451ad8bd644828d5d01d0df946a629d874ea34f1edc7ea51a58bea0fea8a3c063228d425e29b84e480bf017c84b51a38a7211ba8d0c11301f5467e2d987070c11426e01a909aa33b16fc1e3519b84a2076a8ccc33305f1216642c80e0a32f010c83cc5c907b93c362f687190c29) (ReplayFast.packedGroup 6 0x169401280270d9e321c92583fd198e3502925c0050b8a19242cc8612998f106c99980010f1a415c9038dbb2496331a5bfc17102da03a45bf5333a66232b46c48d851a6e016c2e19220a663081c1088d3696ff00142e286490b32321c98d834b068209ac5bf81fb042207ac308871f1ab92dfe1a5931b068209ac002864b0e8e17143248599067207ac308919b0e3e2d941d3828116fd33ee02a88750fba1e4c82a8c8101091b3e2e285210a5e1194210925707b21924325859919f61b3a997c26b03d5493e19c8347249e257c02582c4a65b00b40148ca4a657081c92541d58096075298dcc7d263637f2993c5eb0cc54c6e2f5904d000948ae6438c819b56100c6e44c7d800a0d2c0b7833902e24c6c9938c8118fa41941218e2e98fb0ff48b78c7d1d03103c6d54c7d98fa100463d4c81990e05c40b7931b1902419499383fd042a10442048cb71d023c3c6e2922b247a1f54672879324393206640840f0822369a640cc81081631ea994c6751b6d4c6e98d93278cea3812992c6751ba94c6e002931b0c3a3724990c5f50cc54c6e98d817102de41946d58c8726424c6c65c82150052016c042878d20620f8c0b8816f20ca18042da83c5088a10bc708857f095d4c6e98d8cb8a64732c4717c5cf1c5d4c6e643931b1a814c8633f8de2a63f093c889531d8cea37c298dc215248219d402c80551c0a35ac9888ce68c9b16843265153812a12348a953198be6413298bc06122a94c56104922aa6270f3c012523f8bea4132717c465011135f671785f70be635f2717ce2f0bf635d2907c05b07d147ae30e90b8a287173c7fb50df82de05c42d390de9fef11941ee4e258416021a6bcc1ff010d35ce0b781712285353e1688b8899f71acc2734cc18be21852489c44d146100160028e008fcf0b3418886ff0c211f4602b8080800b244c19c834b049214cc2908cb9046e001402184770fce33043e88427262d330611b845114611f9e29080430a6611dc3f38cb892b3058416047e7808608dc25987d192b228c22dec095016d0016643800519710a1602d817102da03c41318ca903f617a44b540059ae6244c0138005050a16f402d87d10cf633a4889824f04c635bc0fd85e903b625ac3ec840320ae36bc0e1804f1a891f4602d80270cf61f446d7804f1a8a081c0e1920f0fa91f462018e248b7b16f433d8dcc8b7b17d482783fd082a16f4812867b19d116f67129316850b001433e867b1bd100166b98913004e0a142de820723d61f543c98cfb1982081c2de91eb0faa1e4c3e8879b046e009c6a783fd0102001402a80b7089e1f9a6a7c2070b7a47ac3ea87930fa21e6c11b9221244a001405b844f12b233946e28417247933ee142891320aa081c2de91eb0faa1e4c0138dc91983016c0404c919b92101c6f147e799ca48f46e24285850a08dc03f8339069609243f38dd114191f9e11b8d7312260ce41a582490a6605bc290852f02e2419402585cb249e11dc3f38c91039e1d5c2758cc103f6358467d8d7908a2134c6024cc196de18bc5bb4c91846e35746c281fb19211f9e11b8339068e0bec10887e6850b08dc6b9891306720d2c124853302de14841a381711fee0bec108828520ca012c2e5924f08ee1f9e1628b6f247e11446e042858bd607ac12781ed1dae084417d823706720d1c66a8cc11ab202543c792451a9e1f9c1618b75050a0c2c5b3531182e205b481dc26301e1353e37f8211046e009c1668cc10f1a1e443cc9067016e114469d804d19ee0c441508d590e36353a7fbcd730bd60ce41a5824902de05c476b81ed1a8241942e5924f0c2241ec18c83fd19b63614712c451207535ce3388e049a93154c9724cc18002009c29985290a4214bc1fe808100b6015c69f8d1102963fda648c45116dd253e0788cf0922b17c40f5491386720d2c124895f12260ce41a5824902de0d040b88c91122a099c0db8025198222da48accc102de05c44a789151c4a094c6b981b7004a16740f54915929e05c40b680f102de05c48cd81b7004a0ecc48a4cc19a924c446604c9192260ce41a582490a6605bc1a0852102e211dc1d98025036e099c889919b129e35246488cc09a9308c411b8d48a337466c12a82511ae9466e29985290a4214bc66b825319e1444e0b8816d01e138566b0825119bd32466548c9d194a0944119894e92bf05bc0b8895e9227324419c834b049205bc0b88913046608dc4af8ca499db0d2c1a0909c92d705c40b680f1049e47ea4afc1d1036a1654012491386720d2c124896b192233b4290853308ee4094489495b87020e724acc959089e112c6584959996e11446d34913869605bc1a0817102da09944a78915004a25744898e1512b124560b6895f12b6245470ac0dd19be114464e4ded9b6610946e8cdd103e2081c6394dd19a6607ec6374db39b6608240fe8d329b6735140f88d6e99db0ce41a5824912d605c40b783b3004a16942cf834b0682199c665d02504c9324619c834b049225ac0b78171198235cc6488025036a352411881f11249324619c834b049225ac6b98cc102e205b41d983b51b66374401a85e900ce332c6a482310b8607c484f8c910f99332e2ca81d0992319a48cd81db222633b24b5c53302de14840b881b7004a0ecc2ca847712d6330464881d11a9132461d98db30b2a17dc118895b089a37b46658e152626))) (q (q (ReplayFast.packedGroup 6 0x9444be41d5876a32cc6d1844d11a5073e0b78171124a249c01241bda04a35a465b80f1069605bc19c834102e209946728251117622e4012804104863c3c1188a2881e31b3c6f181bd039e075424e80f083ab05bc0b8932d20ca2452078c1cf0ef603c46598407000a07542ec85e1209a33120eac05b23e503c663e86cf0ef603c40de844d03aa001433b90fd1b6d07560e780290d9e06f42228c7d0ef603c4002834b02de0ce40b890650486459433b84a71a9a3754103805b2156160c91041cf837a111463e86cf0ef603c4002834b02de0ce40b88c6b089a31ec832824322ca32520decc870d9e1dec64886cf18fa1dec078816f02e2073c65981bd03f6081c6548aed194906f602d816f02e206f46529065122a32c4042878d20620f1433b8583198a42ac2408285193906f602d80050b8a0d2c19c81bd005a090c042878d0f1640c48519209196219dc662861d22ca191c1e18ca9230a17a44b58c9c839f1b3c0e781d5040e0ce41a581bd048605bc0b8892516de249c5b693132141075601486cf18fa1dec07880050a660d2c19c85290a4214bc0ea82431a7e016c2c3821110222b922c3c05b0052171490280851a9a1e2c30e91652146191c85083c30b0d07563678c7d0ef603c4299816f0a4205c48328471112205c40b79065133605c40b7906503f607546b248918052016c40886cf18fa1dec078800500b605c40b790650052266458d894f21860f9c4488d60929f11fc24090fd0a660d2c29483410a4214bc0b8816d04ce253a58dc17102de2bb683281d49333016c89541d5885641ea0e7c0290d9e001463e877b01e21714299816f0a4205c4114823113321e343c5903121460754572906508e245940b8816f20ca19dc6db88b51b3646740e78e2c95cb14cc29485210a5e34fc69b805b0b0e445c4178d1110ba35522c3c05b1ba2161a0eac9990f16428c3c68231045200a4367800518fa1dec07885c504222b94576920503aa353430e91650c8e42841e185879a6646142f4896b19a90f0e1d985eb02de0ce429083470a5e05c40db90b9004a0f3c6ca860e83ab48141d69031045200a4299816f02d614840b8906508e245946db83c50b0e16fc71681d50786342a576d031046208a4299816f02d614840b88d3d20ca11c46d183ab078a161c2df8dd903aa34041e1caed015a0f0a572c2110d9e1dec299816f0a4205c402d8d3d20ca11c44cdc42b175926663678c7d0ef603c44cc805b00b2015c6b28d1b222e36241088000933300a404148b59a9a366c90b8d0a81e314cc0b7816b0a4205c465e8c8d1bd237340148407075a016c45a80f1046235140da906508e210b46d78b1b1332266c05680250096342489683c3a0621ddc07f83c281e332f46468de91b9a22d402d8407005214cc0b7816b0a4205c40788d45036a4194238842d1b5e2c6c601899b004a012c0e48d09185e041404190af078503c645a805b080e00a40b8816d040e481404292211c321e342c187990b7a33a44b580f104c635ba45ac05b080e00a40b78171089a36bc8328d45040e48842c1849d21551dee3678c7d226637a43bd86771c311dee3678c7d226632346f48cbd0a6614843bd84711b5e1034226843315211dee002861d18fa44cc65e817102de0ed457281b7004a0d2c19c85cf20ca090c6a281ad046219240268d09191a32f4013816b088a0f3c1eb923d19d228d44ea88b500aa02542de80ff0ef544ce57286cf000a4c6c2e283b50c3a42e42fe85330a420d1c297902f226646b437384710d261a943225333836e1c7a98fcdab081a378a98dc6cf1bc619dc70252138296058a876c4710c91325633b8c9495cb2b94643471f8b8a0d1c297861d235a16b438f87190d252b9657281fb1ad52b965728cb8970b021485b884095cb2b941fb8b84a0c319dc6d34cfb80b243b44204b858d9e2b942f780050b8a0ed4299834b067214841a3852f170a11c467d861d0c92191412181b50b5a46b46cac6a50d261c543a94cfb805235ac02c80850f1619a44208e04999f35a46b08d33089a08c46014b85a0c22b925bdc5ef22652b963678c7d069605bc19c8171197a32346f48d6f03f62b946d79065048618946a24ae580b207ec014844d081a02143c6878b206219a41e2858310ea076c98f8ce8925708446ca46cf98fa37f46439333204a0d2c98d834104d605c40b783390d9e090c83289150a6614a4290852f125617642f885ef23364cdc0fd8cfb170e2e0c32c8cf092574ccc812834b26360d04135817102de0ce4367824320ca24540da80050b8a05ac290852f266a07ac8cd892b004a072402584e5266e07ec02c8ae516f602145c2878b020a19a46859213199d4cde6548d751aca454c66b492ba33624ac4be81fb1aea35942468cd6a66b106c309533382e205bc19c834b0d9e090c83280050b8a0ff48ff8c8096ff099c8894915805200bc65846cfa6360d2c1a086cf204a09aa367d31b000a1b3c6438b7f2666444c48a919b148e414c6405333800a1b3c299903d204a4cca925d24b04f609d4517524ba49628a2999c34b068209ac999891523354cce0b68a51198f27cc5258fd710923f7c95f8a5696ff00142e283390a421924325859916fe1d4c663924f8e421842925c2811489331e5bf8c87198e493c9984cc796fe493c0028b7f02e205bc2e286490b46) (ReplayFast.packedGroup 6 0x33a43cf8083105e09ac70c850f1c3e0954611479f9b9a12343bd8e188f3308541038d448f1f249c64340838c3a03c41a3852f12fa17dc49582e3042a081c6e68ce91a4a35141d6805b0ba2326c0028cbd0036002c01480952172074c0e882b7057208a4684869301e644a412780e10f3e1e843cc8777102a1e3c2de858b199e020c2228daf07fa4162495c215125503c64ac85ed209a249c64380f112f208446cd4979924e31bc64d8c8701e200144bc807b1d323a540398d59091a2dfa74cc2111b113a561fe907a9ab3084466d4b7f8bc2249c6378c9b190e03c45bf8029000a014c8f94b7f842232b2078c9590b8a03c24acc959124e31bc64d8c87000a01dc0ac897892b325642f88d5918de171464d80050016074c4938c8712f20ae490b852f0bde475c29084e716fe185c1d287710ed64014914857f08552dfe4938c8712b217c45bf4d59924e321c2f889790e422dfa4accc6f1936001400585c503a6249c6438d591d322564308831916fe37461a5834100e609ac0f44d598b8a31bc64d80050016074c00d8927190e06d41a58341068e14bc179912112f201cc0f4826b0c3a16b4354869292f307ec4bc4c9b808e3a52637c9271ba217c46ac8c6f040a31dc74c8c9a9ab3249c6e88207266217c46ac8e998b8a493a417c34b068244a494f882e98e73a646398c8c9d333a646b781f51a893a66101820f1a6531ce63981f718dd3a562e8824103a1249e0b08d911d2a01b40028205124e350274ac1f91ad538b6005803d0009385621480909bdb11a48664de984b2123476a8b3e924f09044934db382de05c42d185a50049308e27a8c229b2b17cc33347a9849e3652245c05b005e0214855878d0f16122c24390312146145c90745c18b820a8c3d44d958cd2076a0ecc1fb04a20b3c90e90b703b135763cd878e9aab28ac05a8a5c9a6f012423390cc9a5f0d2c19c816b02e2032c06780470489333e20183e6996300f40484c9f82de05c40db807b004932562e1803b2162427a63ec53302d614840b880cf019201242374c7b89ea26c2635c075086116263c582510b1130be15b84e68b1306bc3ce866903b6076406f8589025a1dca601c25114912f9e2af818897cb37c44208d6897c70d8c3a24b7f83f636025bec1350dbe34ba5b8cfe707392c6e4cd848309023752576c07b23e92b967ec89e8933714cc29485210a5e3394678847f19c126660b5816d035525f60fd82151add25ee0b689ef0a660d2c29483410a4214bc1358a1b141e03746728cf1233611fc03d8ce092f308446ae4977880e48124afc5ed0e2a18424acc019003617ac38f494f85de07e41678b7c929b404c08449138906292a448c5f52249203e2328248837b00ac0af8c9e81e31c648a7403f8bd221da002c00501e206f4312803e8fab36ac6fe84011b9118962e7804308463fda01fc7d5007e06d40db8db3115500fe4078339069603c444880410486244c01f894d0c4a327a4a6c52f0a4200fc2728041129a08c465c494d867205ac1a38b7115c604144ac8b66922701046a0480f81e22244020880f042608240b08d369123203c078816f02e20094457821302c23642407cdfd0fab06f4078800506960ce41a085c5084e184c2f585f11ae6099c02091130486466c3ea8b8717062d9432c8cc5046235323eac34b0682099c13f8be717ca19646a681f11ae90a165c0827f17c506f600281bd050a1dee2fb904c8d9f19d466242858ef60a146f886751bd10a1607881bd06960d040b8816d050a01046b986ce850b03c40de877b050a14cc29081b7112211c41a583390486203c48990611b6d0a1611489270faa0a12493c04112bd203e33f8cbc8fab1f5465e867319891f5611886771a991dee0de834b068205c40b685f10d9f07ac074826a850b32dc1188f0e83ab0c7c0a586ed05e506f681281bc839f14cc29485210a5e32cc1188d3e837b0ce41a581d5048606f40788005068209943bd828523361b3c6d98811046223ec98a87d5101e073c84d8e14839f010c0e748fb99d209446b748119a66094466a46cf8c3a448a142c77b06820d2c13282850672075412180f102d61b3c2cf894d11f608c405a8d3d12ee45d485046cf837a1dec1a0834b04ca0a1419c81d5048603c444886cf07fa20446d98b65046234ec2058d44902314cc29485210a5e283c8298810912305bc0b883b300860092367c77b06960a1419c81d5048603c4299816b0a52148429784710d9e36cc448841f102320446b248919b6614cc29485210a5e414c667881183e234fa3bdc341069609940ea8ca9193a32940f88251141d0a160ea81bd06960d048128265050a32a464e8ca503e212041288b82850b0d041a5902504ca14cc142833903aa090c0de80f10a42204444884710ef6249c1188912924f34cc74a8cd50bd2120404a825122a922461a0834b04ca20440b78171008635cc01285a51122199c8cd489192e637b4494481182de05c41ff877b008635cc01285a50cce466c4a6897b04623a623bdcd3b19be3584118848104a22f92367c9d3143202d450643c386960d045bf42858b460ce41a581d5048600142ca85330a420ecc87641d5837a03c40028533069605bc1a0852102e206d4832804108e235cc01281d5204a099414283c30b0f44948cd43c392f225f4226848119bd0a166548c9d0902)) (q (ReplayFast.packedGroup 6 0x1e2c33490a310822f948c28dd48003002c002807f1c0200041fb80590bde011c0228049004e004400580131c021714041931f02ca145c67b8085192a1e343c58229206219a49048841088a4594685451780924c7c02c8047004e020c700887b0f1a1e2c81886691082145c1e28d411c0a111464a822922c9145e02380831c02160c2e181db1a9a093c89244798c8a03143234165a63e01640418e0119fe34ec43d8cfb24661e2c6db8dbb0cd218742d686871b7a179c43a896b19bd000603f800b20aa01fc0058005008e05946b580490106000423c8dab1a8236442e191e888f314bc00585ef002638042948478800305940004479a22e4ccc4178509207d00060058005008e011467b804919fe170c681802700fe020c70080010f1a40c482b9209213e111411491650016001402286771a150fde2f7841b2229059600583f700ff380403f816507fa3fd47408dfc839f06d4023802482cb37f403f8e0102d605c40b2867f039e009c017802d0f32145c068878f0f51073e33f816500fe38043bd81cf08f2249c0e78e010f320ed40418c9f26220124022804719be33fc69d8055010a1e34919905710a236ea23cc07f02ca1dec1da8479193e0124994447980fe059433f877b039e020c70084790f1e4c7223ccd6110da016423c80848f1f173c90f4479a33611e20e7ce010106002c029807b00ea073c4ac80851ac221f466f477b8cfe059403f80831c020d2c0b5834102e21e3c3bd800b00a601d413281cf08d2224406882290482021464a881108f1073e0e78d688ef71e3c0b28e010ef6249e1a58341199622420e7c1cf19c91dee3c7808310da466c3bd8055010a11e63c5866908f2249a3c7c07f02ca0ed464f80451a0a020c0b283b5193e01fc023867f1c0200043c6903120ae1e3c8ce8979010638046a08e0910a321442e68229011125e603d834b068221b41358aec90db03543bdc6750a6614a4290852f204a33c239ac16d2195145e64d8d3a82cb01fc3bd8165004e00bc016867f1c0205ac0b8879901a209046a041658cfe05940418e010a2e016c042878d20621cd43c7c44512621e6239ac08300b602143c690571c0205ac0b880d1045209044288d408a2f38046f68dc482cb380430e80830016059428b84450e6a40c4498867f0f3105960238049001602ac04185330a52148429782290e6a40c482b88511a7e059469d4735a28205c40b6805b00b201546b2903b19c1145e0238045009202ac04185170f1a000228bc0831c02415c28b8cff1a7616dc0e28649054617346dd4517a06238040b28d01233a37642e6864882cb16d41d5808302ca016c2ed808521561e2c85183e90a2e1ccc39a8c63035a215a3bdc07f0f1e4c9405580831c0205940b5817100b6176c85580850f1a1e2c818905721460fa433a8c6710da145c6db877b08da214411480d08a2f15542da867f0a2e0f12436cc670aaa02ac0b28049008e36dc6a685b5241219fc28bc4370a2d1ea61208f0e8f3311a42368da68f1f3804013802f005a19d43bdc16b02e236dc6a6846d0d9f090406841cf90fa021203fc00500fe01cc0e789270106001403f8073039e38043c7877b0f321ea401486ce8f5300140298083010a1e2c334847904a638123ccc00500a632f46b78e1900522e120e7c78f1c02073c3bdcc6f18461e646e641cf80fe380430e800500e201cc3c780530106073c3bd8cb31aca346c01480850f1619a423c9103049e36546ed477b81060014029878f00fe01cc0388e010c3a073c65c808302da00a4042878b0cd2428c3bd8d1308f2093c076477b9c02187442e877b08f2093c6ca8e0c8ef719447008d7d2099073e6e68cbd1ade349401485e910da021470f878b0f52365203fc78f039e01fc6e68ce1010632cc7008799244a1e2c33491111aca1dec9924799882237141fe840f0f32368a03fc00500a6020c03f84090bb625e465c8029010a42ac3c590a319d2318433a8cee98c301dc668865118c133a600280771c021234630877b1a5132962fb866298c3014c0eb8e0110ba35f48268e0492f325e40148cb892f3339c204800500a6020c042878b0cd2020c8888d6a926316d41e2407f800a014c0418cbd19d200a461180850f1619a403f8d2500ee35bc2f4887480ff33a465e80050f1e01fc095807d1846454c70c85f70917413470041cf8f1e001402980831c020d2c1a0816d21764cb463780850f1a1e2c82b90a3039e0eb44bc824f04ca078413580770916351465e8ce91a4a06b49108231012a1ddc2c18b27025e0fa2245c3ad000a014c041932d010a1e2c3ce90a32176176c1f4848b19aa3294688809501be04bc09a89310ee5122e00280530b6e020c2ed8e0102ca490433f8c61193a122c9918cb6839f37340e788511a7931be85d8c231b9a10442078dc51b4638bc9924c23881237f25bfccd522c235324bec48d215525e604190bb141e09d45064959882a450a493cd6f0cea35d22c4c4150f3106f66728d1f196e35a40de8029012a16220dec085244a06f23c7c005068201d41a5807b04ca020c3c78815a336283a3d0d0410e891e7e25e84f68f33119482c478f8682001403a834b00f609944488e0081e335a41288ce481073804078878f12fa1e6464d800500f603c43c7879919360014495897d00e601dc1a58529068214bc10a8dcd1a4a) (q (ReplayFast.packedGroup 6 0x1e462a8856e8f1f1aec273478d8a9a15ba3bdccbb197214d239ad089030d1c7e19982448d9f0254018894c8ccf154c39885710dc621243288fe5208a03540c445878ade160e83f875a8a2f146429186bb255111ae35a87508837099c135809d25110f9e1b6927905850f0e1ac92748757190c3aa41e988be11ac29a417d808a05f4863911c83b701348db41d98bf607b20e7c5f10c2506f603685fb246103c60b78171039d03462e6910a810b002c827407f8d661d4a029c4650c8900060008053190d017e6e48dab07fe378a029ce2d010605bc0b880f100a606dc457802480a703c4002816d219603c40028e2d1c0203440b8834b02de0d041328053102222e445d802480a7020c02983fd1c0238b407880051bda4334222846d02e205ac064822900be01fc20f80851b5d03c604680538106014c002834100da0d2c0348265141e06f40378e0111f6285c3ea862501e210146e441bd80a6020c70090fd000a01a41a0806d0696099440a40539c5a3804294852f1bda03447fa81bd1ae601bc036806900d6141c17b805f0faa17ac029405f82e205ac0648229219a1114041807f00bd06f67008e2d1fea06f4048407f8b8601fa0dece2d219a38040b8816b019218ec6f6806f00da01a4676805282cb055c28440d182d605c412080c880bf368c6d38d6100be337a042c67f1b4d01fe01d81da80a7020c02985330a5214842978d751b6e37c46ea91ed19e1014e8cd834b0682099c06840278076170c84f40019c020004042805300fe32040138c9081a305b40768a4b1636266c2468dc480a7000403f80831c020d2c1a083b5193e0344002807504ca0eac4bd83b50002327c6b5808300fe02141da8001193e0344002807900ea38041a0834b04ca0eac0f485c50bde0ff4307816500a614a429781bd0e3214241f941bd9a4207646c8416599ae33ec67740d1810a0ff47008ff5263e38040008dec810b0004700807f0b8a020c1a5816f068205c406881e902ca0ed42f78c9f083647e4132860f1122466c4b9802500a601e46f68341069609948cd897112ea0d1c042878d0f1619a43ce81bd108232a466b8d131b020f9c39082ef182506f629985290a4214bc6628d7519e248ec69441658a52059429085330a5e380403f800101a2009c6d181bd196607a4041800500a602143c69057265634fc3c890670f1619a42e290fd1baa21046b285f103a637443088297059a0c6437f83111b1106f66f68e0081a3059406883c31b8903460de85170e6a0ed40008c9f01a2016402a8cd681a30d041da8001193e0d2c132817102de145c01281b51b6606f403f8e01227e17bc041866701a1145e0de807f1c0244fc1da8001193e020c1a5834100a601d413283ab193603421d5c5ef2249034606886771b4e2f9401790f281a305ac0b88d4d1b6e00b464a808504521e340689031241506f61d580830002059400281bd00a6380403f8cb3005202143c586690a2e01cc6b2884121fa375228bc34b0682338487e8dd5163609ac8da43ab810600040b28005037a145c029801b1c0201fc2e2834b068217bc64f807900ea47dc1328915010a1e3438f83ab1952328c64e81d919590eae1a3834105de05b42c18d611a26335c1d5844d012a23444fe923714dd160e36785831a32161c668471f800a006400d80831c021c7c4bd46cf9b0a336c2c3c44d1805160e1a0834705f60b3c0ec82ef19be113453741bd80a6006c6e28cb7193e01e403a80291ad2347c0de8ce503b2363228bc00500360004700807f06960d0428b85830bde327c03a82650b0e291a2c1c165078701fc1e18e008a2f42840b2807f1c02105c1e1d0fd0cee37520b2c165005232e4700800102ca00b401783c31a7611b486643c3993638020f4c02d005e05ac0b88027122a34ec23486ce82cb000470081e91bda145c0f4805b07c600040418e0102ca326c2c180850f16428c5bf83c313362c6c8b08df08787016c04180850f1a40c4700816b02e242ac1e185e104520344222846d241236da2c1c16d07ef01cc865416586960d040b6826701da0fdc1f190ab13362c6c0b28d688a2f07a4700807f0b8a020c30e85eb0a2e1914323844508d211b411482410b06380423684690bd6187402d80830cce093c3bd8263192a369c66f848114351dee700846d0106016c0428c950f16358433492428b07016c7878d3b010a1e343c590310cd20f142c190ab0902199c66a824f04c6490c69945179c0200040f4816b02e2032c32180c88917006c86241e99c0201fc87e81e887cf025491c41e980b6020c042879120ce1e2c85186690f1a00141d680011c0201fc2e28533069614a41a085210a5e122c13583e70be201dc28b85830b1617846628cf11a52488404a8b7f0eee074c07981e9052e1f9c45a4517a15638142468ce68917016c042878b0cd200140398e05108235aa1fbc5e10bd235d21f3c3e3266e466c92141db878a40a484f40278842450a000c00b00fe0d2c1a080010be2009c0ed932e87871e343c5905721460f9c2c185e1213e35320edc00b2049009e03f80010be2122a000c1db0002380403f808321fa002c00280491ac2359420180271aea0f0c2f0897d19ad076e000800b000a012403f80831c02075c02c8c8121fa0f0c8cd83f70f1619a442081db0bd237521fbc027010d059602c81d7010a) (ReplayFast.packedGroup 6 0x1adc2d64ff186c63fc44bd52398492091402391e6a46b424491a92378412081c72f5235840a4242919c52508e148c61dc83b309c5489635a85431a014476023804505811a8e32c855b0daa3f7c3ac46a1a23a1ff22c2c6a30b0a1a82910c383253134061b88d010ead487e162804b058548760c98ffb1a15482e0bd912ca413157c1c68186a40b0dc4360853f0ead47e61c68798a3ef05748f94be7871a2f9a093c3d7024e410a8fac53d08ee14ac27549b3938e19644d951f3a2f2010416051ed87fa25e28f4c3eb086147262e585c7058d46e632880d504d146de25f91b58796410a0e6c5cd0c8d048609081cd058d1be62fd86f8a33b36543ae519b837206dc133519786de3354092912ca30b4b5c1c6855f25050fde13583f704cd45e6160818f03a1459603490caa2c3406c0e851558ba2191a8a9c6df0ebd1aa614586b90d5231ba88fc73b223d450e25f853d0796138a844cfdf21121cc41c281691fca3f7c5f382d501aa1fcc10c826aa283418c03b826485ab0e1c2af87e705aa061a672c73919c944fe0228047058d418e13582650bee07b2113c53d20c5028e05182269a6715141b78d328c331a1c30c86c4907320e427b5133898e14d26e8c3951ba144a635d8541225144b60c79235058144ae44087449b0b157c1c68fe51fbe36120c7c2c10baa0b1207cc18f01f132b61458caca25304947f651258c5e1d02680c2c30ba23402891c8990ebd44767ef87e6a22715940ca5111900a4602885c565029e0652881c5f90de943ce2fd86f482131e940844ff18f7e3fc2876c51909c9431e296851f09c943163f0839c8e6b1b6425e85590e6942ee1ab8178a16f01a40368264a16b051c96450b1868a0abc12250ab86da0afc120817ea1430f8491480490485427e2ce85a30cc538b61b681c91c590766285806d03b1426e108821503f63cb2725c1f91c95422632892d6a0cb1b544cd506186c605da681c4c50dca1aa46814d898e361da26bac36d1ae932361c6855f1b124b5a63bce7b0412391a495c92b191a084c63b505b8a5e14a4283503f870e4b426ecc38d1bb140ee72b81fd1cf5404e14582ee9fef0ef47bd4d7986c635e27f8c88d0e813f9e7ef87a89f8b31e41098c8e9f1f1b141614dcd9b9a395a7b2c5ed0de93b5626485349d3315641c687a9026a362274ac38b252d3a0615683509c5f3ccc72b820b1df938b601e82429bb30874132902101aa19446ec8be69c3317c41334e0980da46e2702c26b04ca17dc6f6c06d03d9376e3db81749bb33f8496b4dd5872e3fca6e8c6ed029e0bca66ac54119a907be227874483cf4b7c0f781e700ee142a6e6ce4703ee39ea6dec28b1ade1fec39c8dbc9b8b0d648014dbd85161fec1c9873b18dd36ee35d8db7823e0b1a6d7cffb2109368e3a382c69b37156c93f4d95998a226a6c6d0490a15042e0a483ed0a15041e0858003020d36267f081869b0b1f9c92881869b03146c29584768277047c146813a9ad70e0c6b54d7da5ae3fc45f34d798e8a40644bd4d75822e33c26b9c73b04420d426b7c36d03961ae41614d6b910222346b4c799198935960a091789ac31a541634d5980d20242678c0c719e135360e586b9058d04ee09d929a9a8b12fc5f44d41815641b269fc16f051a3fca694c3631a5205da685c0e51a1534f60e4811b058d34ee79f8ee5059e3d72699c12125d134a680c91809a4b1b141624cd78a7a335a68fc2c7124e13a268dc12b02c534661b68345055a090a689c345066e0d2c1124d11868a0cdc1614d0b81c60092684c4311a0b11942174d03851e1a4a680c2c3058a012c0e84cff851a009267dc36d1fe6402414785ac99ef14f41e58c9f09c533c62a2817e99df1a541644ced84ce339c1354c7d8a4214cc63e8474844b4024112835099d3249c2174ce780e607b2672c28f06a1060e09a818299c3164c2c786f898cf319c1644c6ba1ae31ac03490d699bf01241f0468d8d1a16b266dc433085201bc1fd4cd7879611ba154c2a906a13356092817e99a313042714ccf84424802665c37d1ff933163c3839c997b460407e869509d132ee2ac8188996f151465b4cb986e6031c1244cb786e6031c0af817e99670dcc0639006995b0e541a84ca9826a328e2ac8186993f14ac2374c9d8c5e1d1264ac11f09d13246145814305e5320610e8fda98df16b463181e305e1319e1a2824a98c71b9c37585ac8dc71cc437148918a8622420e7c427039d31860fd8cfa98470d649834c1380b235e2601c5c320b51e762e9879c97cb0e2c95e4b8580b6333a5bfc4bf24dd2c6e24d92ce9337157c942473386de4a3a342c7330d09086e0d8821a8eeb06c43ba477d83621df221dc3af087525f61af930c8fcf157c3f347a9870e1ea2235c37108d525ee1b1817892f300ec904497580ce490a4b9c039233925c62e581d290bb019442e496b9f8a1c043828f6483b7174c0ed494d876a327a493c04f239124561b592d491f7151c97048b5884a465a448c73708ca116485a903290f70e347f28fdf10f521f695f907f1fad21ee2af87e7030e1b44095850890eb463c7c7486d895215c2428d0591fea090a091c12302fd20be1ac9003102b157c4408fe51fbe0624408c25525ad1f9e1c6875a8fab0d8c3db8feb02ee4a2c8c047a98aae49aa3cec3d90a8a4baa3ccc55f1fca3f7c0c382d30eb5))))) (q (q (q (ReplayFast.packedGroup 6 0x426c42588551fd61e1c6e287030739504614583172405503e35a93e6a81b0a044ee53518ec64d42a05c28113a9502614189d2a80f17bc1f954058ae6423498e5403871a4a5a98dc353263550061ad817683170e340c5526f8a8249ba9b0c37526c1060e1c28182a1b31c3c86c4d9b8716366a1a5c34b000218ac19c82488ccf0e34333441ba336106a447c557111d3c5e0958f16905f0e2c417470987061c22261c3d3098600929ffc38718213c961ab8f24a7fb08240f88f3c902b212c3c6437f86fe205294ec551253a15ba9fdd3cf27464fe6732840b1cdd4fde1b09002a7eb0d7c0bc51db8296455a862c5510aa62cc26ddc3251b753c9686281789cb3043c8ed4e4b9c963c940fd8e589c97084472553f38aa2154c50553f1a032211a7eec7d512f60d147ee4879870221e22c3c553071a161a9d6d3ad13e54fbe00a800b01911f063e08570a7db17f42d64cdf88da337a9f5c20f03ea3cf2024c04907b54f469e78e6527a239ba9e0d3c11cde07f472753e986be05da9f3c3710ead4a1e9438898a7cb160c2b8529da53a21229f1c55125854f8613e8a3ea7bf0cf419982c2a7ab06d49ea53dd8a8e1d5a138c8b304e222e293cc3830dc544fe89f90ce99db0d141458cec99ab0dbc66a51a18196072493c911c8987130c8d053db8986054a9ecc40f1ef532b60b68caca7af09041364fc59f8a084410a8d96a79f4f3c7c084031f254f560dc8244a7a74f3c73293d18802399a9e7c409081e3de29d5d3ab13dd033689f80cca79b18ac00051db898e476a9e5c2331e1d4f260a59012a78f41641ec87790ba60b1a9e2d3c50422084c73753c59cba08547af53c38b8e172c16153c183f608547a053bf8b920f7a629c6d70dbe314a9decedd1ece0b5c79553bb8db23bba024c04f009142c61b690b0a7730dc497c8756a13715442c34e5fa136397c0fe82131c91397e84d8e5103f2397a9dbc54308dd4ed614693b48c9b164c32653b586920a3c76a53b3a766393c0f88e3ea767081c0fd8ef4a763151423747898e0e22120c2c5530f1206128d0c28d23414ebe2e89246a3b70a348ed52e38aa64b8c0c253ad948632a452753ab93e209f44fc53a9858e0b141b681d0a74f1edc0bc53a58f6e25f29d1cf8d1f36102473453a18b9e0f6266fc5cf19bd4e7e19e833305914e760178c6080a3046c0284aff86ae0d541ac8afea73704d49ca539980de4e5e02080908f831f040c353958aa64b8c0c342b380823562154c2b305514e4e0c68162a7234e449c981f7041e393a9c9ce3f04063bd29c8cf111cde07d47a04c678ba61b12024c36d00920134633538f86da072c2e3824507ce0d140af82c8a71b0584163538b828a141a038c07100e6404a9c4cca914d933fe8048cff06a14e1e1838f5ea70b166c2c786c49f1f06d40dd8f8ea70701c40348162a70327cc4fc827713dd3e3e2d485971f1d4dfe1e183591ff94df62a9838126f715c49bcc7c103114dde0fe8974a5cb154c1c092e4a6eb0b143438d25831e34929b9c83d0ae535f61aa835914791ade7ef8fe5043a0e4c6be4129802e002c09446a78d4e1ada96fc53f25bd497e92f8f76854f1a74153537197ca404464e536fa0221d129b6c14703c20bd29b5d0cb02fd0b761a882dd04c94da608c817ea6cf17543634b7f8a822dfa075c00d01d54d96006800b01d11a367fd868d0a694d8e14a8350a6c318fc3588750a6bf10bc25b535d86360e9a347c68f05290b6e1c282daa6b714fc27153598d76480a678c37319e14d5e3ed81de824715041b980c102454d560fb8e6aa2a70e1c8a952a987264aa2994c36b071e4ca29a9c289054d4d461b5807ea69f0d643a240fb898e03ec1a4853487570dd41d5534d86ea1a943a9534b86ea0d42944d28902ed4d262e88644854f0d6c15353478ba64432153c2a725094d1687184e6a6871a2c3635341818a090a99fc327074d48e61ba864324724012951c39106ce4a8a8cec38323394cf67d686751f514cee2cf85a50cc54ce600e800f01954cde7f28fdf1af94cd626084e6a6670d4c98e51538aae454a998c6b3200949060bb918101fa4902997d28520324b02996c3631126226c662c25f19894cae3768728a6531d8c18e83a680ff14fc03f42a7820a0a9a992c03d01954c8e14882f2a63f22043da835b02ee0a6c8c0531d87064c6e185839ca62b1ff47ef9296a1ab1b5c86a53138aca4422953cfe51fbe2f9c96b80d5254d4c4611787f2a61b0ff425b52e98a864ba2983c6b30e494a9e328826ea1ab0e1c180828902d2157c3f3899b21aa225406a82190fda4a9c13245ff8dee17fa975c6870de94ba631e86b10e9d4b862f785aca5bf1acc3a740eb801603aa885c3952215490634a8fec84bf0d8c92040a384be028a96ac1e104c94b4680d81d2a57b08748038245008e25c2958c15d08654aa67f28fdf1b0a0d146be52a3843a405c44987c31af94a7e376814b20e62bb42855095a36a14ac84a528f8082058a945c1771e0a4a261519180a50b0d6c0828176a0470414811528386fa0e7280bc3630f6e3fac80b4d7d871a35f2654c3851951405e4bd90170e8949f693e92b0a4ff0e1c94c526b8bda1bf2928c7b702ed493e1078f6ea487013c8e752418f6e3fac0bb82a123010b6e09a855905b64a8c0c3523b8b8e1b1a3dcc391074d0a9e3dc82a68d6f) (ReplayFast.packedGroup 6 0x431c3624cd991de18bc4694c5b8c5e380a4a7c94f0b9645fc17c834d068641ec1338c1b84de291a5c0cbbb0cb62e024a7c5cb22fe05d417c907b1aee07ec50b426f8cba196c62d4175991601044b8842705660244035852707c6172c8bf82f9069a0d0c296861702ea41ec13783250a1e306a17cc2f91ac60ff44a792231f9930be298851f08e2326c237494f985e253c025811f12e1334e6698dca985f253c1fe8c2f0c2d334e64584071bcd30be17c8d63185e490c7e64c2f8a3e14b43c7494f929e0be46b190291b9d253e17c8d63191610246e542f99ac6010417c89712486253c7c58dce929f0be4921804112e2358c4a78f8b1b61253e2008dfe85f30d0c8ea806900d601b400d8d630e760d3439c8349036a253c6718d671a3a30bc6e785cb0b5a09942f6825105f2377416b8a42985f47540358d631a3a01b46b38343069230bc17d8201059e0bbc509494fa3aa0d0c035806d0692253c61782fb05de35b41008d23059e284a617cd6307fa147c2968f8b1b26488c8418c2e929f47541a180690a4e01ac0368d63069a14b413291e1129e17b42f5850f02c2306e1a1834905f2149c0ca8c1b1a2a34ac68b8cd304a212340fc8b829837306c66c8cdd19d633ca60dcd271abe35fc6bb84f505a6095460d4d279bd236747188ceb83f213d478b494f86860d341328ceb1ae209440b08d271ae20d0c1a4894f1b2d47868ea801b0e761ce40da85ad0b9637fa8eac041238f0ff404846259b9637fc2028624a1cb36b46e583ff1bcd3dce0e985d10491358e8e391bf1ac636c42c4d1bf0b12249a6b1d1c707fa358c8f08f749ac743946b1807b22de3dca872c1d721c9471e8e391d5036a1ce439d83b50b5a47862fa8fbca3ab471c20783fd23c201bc64551c79bfe46fe0da85cb1109419e02b9066a30f1cec39c83b527d945ae33f8c8ea2cf1ce4891c5fb0de5440e39c9102a13b10044b94c838e721cdc84e40538e761cdc33f867b1906014c64950e599423dca84ec2b926cd328639d834d068617d491e909c8b133dd42fa8e1b0b1232fc12086711c2d16267ba85f51c360d3419d80ab0492162433b8dea9317267c36b898a910b1cec39c83b525c1202e40591268b6316c4442402b805200ac65050c18e764c82833c40f22d540a66ff840919153f3e16882d71a2d263e4c9898d0daa263a698c6df1b4235fc1678d309f9b322c6e584031b593ef633a8e069f17372c2008dac9eef1c146c94f758e761ce40da83b30bae16b27b9c6751b713d4633a8e269e5f19d46eb46259c0618946f34f23a44612b49144f2180da4e5a789c5d3282d3be6254862f0f413ad6319863115493a0e2da840121d118262ee86089cc31c448724e2f8f92448a630c791211a4a0a626c3832825312e32d86e2988f0d8431887a0988b154c9bd4c4386ce405a0bac61702ea461a615c3710a764b325fec803107a15ba588c30525051f4e3e98f988f9f1f3c9034997868e0d0417749958a024a024bcc3fd02fa461a4bace2f03fe07cc72347518ea23e623e9ce7908063e223a8cf8907fe3e9232bc02918c1161602c9166862717a4860417d87ce05f418987151f310c4e37f87150bda1c4438c85cb0b9216141f38f890cae1f3433487d320ce3f1c7b48f19053e00ec3f88313059a09ec6f689751e8d195e38a87110e32172c2e285c90b0a3e2432b8f131ec23ef401d92068caf3c64119802687cf172438a8f890e2a39e438a87190c1a05d47b485850b961c4401784030dfe3c647e387f1059a39820bec60d238d05d60ba85c50b961834388871507ce195c6258ba525a611ac96f93610ea24ba45888c2b188e2ff46218105037e02d43198eb502fa3a0a32bc3e70b8a183438a828317724d849748b6d175a18cc7e043e78c1a1c542f687110e32172c2e285c902ea0f9c32b86978506285a32bcc2b0b2216bc32b8c4d188a406c32c8f23053e3f3a32bcc4d132e26547a88f771ee63c1434b862f0c5a25e440488570cae198c7ba43e79df23f0431883e717f93be6140828307ce2db2730cf990a0640bc77882cf1e8d36566ca92c29ca7154494392c29c8714dc2714de583e639326f0c4b71f49376e2b0928c97af148c2c04bd3a7de32c25e3cbc71c8639840f98e52978f2f1c10581ff1df12f1e78181f51e5d2e3e1c38b6f8aa24f92548c4ab152121c603681ea838b3da40e28f1882eb05d42c2c7150b961c647b482051e3107161058e7882eb1c5438887190b9617142e481750b0a16bc37f84451f123f1c4388f890d3e3da478c839b007647540e248719e323f1c7b4803b240e40a41e445858b0a18bc1cd86ff1f9a3dcc7908f8b053e00ec8ea92068b0b3f0478c8fc71ed218c414f8b6f07ce2e3a2b6c62f1f8105d638885c50e2a17242e5860d0e3205d40d4941917862ee437f84af094e3c3c7ce8fa11ef63d54319829f077a009c438858482eb183438885c50e2a50645dc85c903522f5c255856d179a14f427484e301fa14ac25f847717a602ac2a6817b15e64bbc0ba456da83237842a28af317ae2ee42558bc7096e153c2398fa11ef615b405584d31bb6212a6f0d41917722f5c2558bc7096e153c6f0846f1f4237947bd856d086a13348df510f8a72443c2c0541986d61d42a0bc5371fd94c262b5902b230143be98486450e7643baa0ac605060e1c32a09c3590f22)) (q (ReplayFast.packedGroup 6 0xae0258035248600ac35d873700b500ae01a924300960ae46c9922d0e720cec39b8349244648a469284230842105423384650dfe322c6ff8dcb1c0600ac10b85b080b71da4709404b806a249c15b85d70096147c29684e72452119c232805a856f00d4493834d06760adc9148467101d0c4e32c8e3285f31c1c70542b7806a490c19d83492405073e7bb8e0e81170d8c7fe8be280a719fc029405983fa084c6af405380a600d402c84251bfd016601a92432446016408f833b06920b1435d86171bfd016601a922320b2014c2eb852d2106012c439405380a600d47ba867f0b12373c2f586771bad014e1f18499006a3dd492185d707661cec39c851f0a5a014c2f890b9011610c491181cf1f8a0ae402c41cf8cfe19f470b8e1b193625dc65f408b806a014c7ba85f122d5014e01a8f750bae022c0298677191e17ac64b408b8cfa19fc33b8e07006a3dd42ec82f90bd6385c6b88c9b197e00a487a831280d3141c37b405b869a0cec12440598096139a01ac05b00b246fc01a8499185e19f415b8dd280b3016402d8dcf006a016c0e786791ba5016602c80690116073c39d93211c4d073e01a8499185e0ada045c673006901a602c83b5006a1264617873b069a1ce41a181b51c2e36c464d85d1197e461c2d6844d1ae217d470d826704a6292202ccdff0cf200d601a805b1b9500d68df80592182386c034867100690166034867b006b016c0458da51ba6326c65a803500b2373c79781cf18fe4ebc1148c9b196a00d402c8dcf0b6a0be439b82b7088a24c440690310f3621842de8ce31dae359c15981fd0c1212b437f87691bbd073e64d8cb5006a01646e782f90e7619d46eb82b7194a11146b38931215e161202cc5d105f21cec39c81b5039e31fc02c8d670be216b484f88d911e619646eb40598e7607ec02c85850f1619a442093271bad073e17c834d0686109c0e7917f0c2e359c6eb8267170207e46ef87211b15022e8df808b1bfd0c4e0fd805923f5022e39d93211f79021e8248ca080d31cec39b8c2f106e016c6e391bf0781016e1df873b06264c9c0438c2f056e016c33e8e1680b7021c61782b70626016c1a6833b0da601a40558249011601048b0408b8cf2022a369c73b069a0d0c33180ef0bee0992034c05b010e0f8c76b86d3008e1e2410a806918e91e260fe805a80d301a470a46d383fa32aa189c677010e30bc15b867d1c4d016e189805b010e1b4a189c05b010e30bc39d87370b960c4c3228db48da736a433f8db08627172c043805b1b521cec39c81b50cde36e42f5909f0b59016e0438c2f075a0be439d87390e6e06d402d80390f1216ec18985cb077e112c5d68bc3127224dc5e283c50b5a20242ec860b0bd617b45e0866f0c5a38c4369885686271e2402d80fd010e30bc28f87370a5a21742ea84eb10be19e46fa84d30625217e6f58e1d0896134c5de485d8f1216ec02d8039010e30bc1d682f90e761ce439b81b510ba37ac2258bc3127224dc5e283c50c5a16b4404866f0bb219a470d8857217217cc6b88e210db6446242ec67b0f1120de9a48dee8f13021c61782b71c05016e28f852d1a0e48b4271805a8e0719fc70b43c18cf637aa02dc05b077f021c6f34313979a18bc5de42b78e761cdc9a4405b9a0e021c617873b0e6e1c0c225805b0b961914701405b889a112c91682f9056e0c4c5d883bf078205743c48caf199232fc636870700b643ec7414789a45a326c6cc8e171c521e246494313810e0f8c21442b7a45a021c1f182f90e6e012c15b85d1062638a2381cd07010e30bc5de8087185e1cdc5e18bc512720be45d683e30e761ce42938343069214b40da84290b96485c2d685f10c1617b41788bc10a0a2e6c34c8bbf070e223a189c4290f65022e10a8c92810f0be4045808706261c0c6d68d930426364c63285b30bb61cb48cf886110be218c81890a30f26427441b8d0702ba322a41bc5db005e449c833920f170a0f1425e8555086e20da189c08b1c1e382c2ea8cdd0e1e384a173c5fb05ca1bd2043c08b010e0f8c17c87390a4e14b46ff8dad1c1e176c42e8e0b12860c4c683804b0b1e1bcc17386f486270f8c39c852d0a4e0bb46b6806712e6202433490a321860c4c27790ad0dee381c166865d03bd250e38b8e1290bb1c4c64147b397722ec434f8b8c862313d41698b9e811736b4188808b02eb1cdc1d2857f0edd022e38181750116381a381c0871bfd022e2da82f90e76364c0458ca51ad9022e033808a862305d40438e231c66370c188867b1c550c462da82f90e761cdc64d85d10c8a45546668445045200d41e28809101a19a43cd85bd19ea3b5c0778d83049e4dda025c04b242905d604386751bfd021e4a781750b960f8c17c873b0e72149c1a1851f069214b40da80870da214143d98cdd09c636b470583111a0e485c6c9870304222f6c5e889430dbe16b45d085f105e10c462f2805b09a625cc40490a310ba0fa46918311179e1b545e547b38b961cec39c81b50c1616b429383e30a5a1b4428288df09ea348c457831183f608446b691171b25021e4a781750b960be439d8739036a33ac30585ad0916004c4b880871b7e1c641888d86810f00bc04387191b260c4610888ae810f0a5c37f805b19e607b416683191b42084418887b3010d33ce6bf81fb115d33ae2e5914f1c1d337639c8737245a) (ReplayFast.packedGroup 6 0xbde7ef8fe5076a476c47f89930aa24b0c0cb86d1122e142c0958fd283d74a0c1ce83831325017e35d8c94806b062c02f865510be017c01a873709a1017e1db80350a760ecc0f584710042004c02f8643034a03220f5c0350e6e07ac42f893683d7062c46781a5006a1e2429d85810ac2168c2ca86e10c920dd43a98ecf0026008406583b5076610ac257859d02c2055c3088c2b23ce0bdc2ce83b50036090c10e81eb115e237c10281f11e4e3cc427a8ed88dc300d429d8581095e168c2ce8663122a40cc199833706ea0c4e135924a806b1b840c583130b4616743318035135626dc4e7849d0cb237cc6f8889c806b00d43f8489f850623da3f8c1a511491b860c5831300be16542d18647076614e41db8471018e1b8445287f111dd227649b8fac8627168c2ca83130caa1912189c31309a2380432a8cd8862715fc2d1859d0cc62274256899d0626268a44ec57f113a269444f89b6913b168c2ce86630afe22744e789ad113f18bc715489d8afe0c4a3c4c3b3076a1e2421484ad0b4616742ca885f09a21cdc331864519b23d4470b485f8036004c86680048f13062c46746e19342012c4804655895a233a2c6c20903e23d022a4c5610a0d13361c890a8895f006c0109138889307e479d418b8026006c8e3818a887719dc86e418b87fa16742ca83b50766062c30993ce87531acc21d418b87fa16741da83b303164f4c4d38e6e83170ed4733818b07520f942248549135d11261fe885f089212ba21dc3b307724d6a1d4c3b3076a1f4c73a893109a638e41fe85950b3a0ecc1da93d31cde183c0c587151cee0ed473384f502aa38ea0c5c18b138a168c2ce89b10cc6253a0c5c9770b2a16741fe83b3076a4f4c737860f0dfe217c24c8e751cce321464489310892168c1dc8979088a1e2473b85050a16152c2b2812b0cc639cc4d9818b135e19644df418b8d0617942df84cd0752062c44f86e10caa26e20c5c3a90cb2194c2b5889d123616344248fe50fee062c04d843a8f130ecc1da93d31cde0ff42ca859d0f1125e61fe84ae92ef16542ce83fd07660ed49e98e6f0c1e168c1dc854909c6146429f86451ce225dc4bc8504934f48443e94977935218bc4e1444987660ed47e6844910be13461db83b909a1253e32c8e7290bf0ed41d9885f1cca399c1ff8e6890bf0ed41d9885f076a0ecc7bd84031f1911261da83b3245507be2a983850f81020e251890280bf14e497d404b889207bc1da83b30096253c041805e80970ed41d9804b21c9253e1da83b707660ee449b875109a315ec2bb853483df11241fe801b00260244268844903de39a41da893107fe399a498c3b31cc907be2688449076a0ecc47281ef109615cc42fc40d080e3de20f7c3b30f6e3fac49883b303de217c7bd485790ae4182447d3f112f920de18b93c8901b3fac2c44331836206cc19844d1a61a112626888e5006b223c01a857b0afa3e9201ac01302e6008446787f10196223c406894f106e00d446940838afe384201ad32f0892059c39783b308a202d422388bf17c622dc440888b06da1e1483080fd099e1fdc192854b115e020c7fd8349006a0b02406c80d11b5253e2d3873d101a1654362888f129e1a64474494f9f8e15fc7d04837876e0ee43bd8e8b0aea3a42406c80d09a223923cdc62f1f39134644789a70f36134422483b310961edc7f5883720c225ec8c08be301fa02ac34a862b23ea236a3cdc4490f36212c42fc7b71fd625ec2288be28f37223c4d344d1911e15cc22483b3109620dc4bb4449911e1e6c1d9844910be212c4d388e488931124268888f0f36233c1dc894f2302222c3c2883d20c203f48da89bd134f2e142b8494f89a21a5446d85498a7a48c2268c88f0f36059c39788e5170a15c4424884b0f6e3fac830918109a21fdc4d388d888931124447879b02e61cf41d985491b5a36ac7fd4449911e059c39783b7076614642a58b9b0ae2212442587b71fd641844bd918117c602ac3158477129e13443fb8449134a269e2d1859d076a0ecc7bc84850cc63e124a7c3b70766152c4478519173615c44258feb17c618ac3db897b015611dc42f894f134d2e6e447879b11c92e162a7855113712e063db884b0ae525de42f89a692e715c48158be2929f0d8c77c8c9d0c5e1444930494d8d324c224a1d37311151e6e4a1857f0af61e6a4a1c3b31efe36a46d389368fe312b43f8488f911e233a49cc38307391fc629c87f0911f126444789390fe214e4472493991a6127446c49378af215f47fd488f89320ecc447856f10961edc7f581ef126325ec5f180ab0c5611cc469488f89320ecc1da842b0a96223c2a7854d1361223e0ab930a83df0d8c3db8feb03de25ea431c4a30952269242fc7b71fd632f4830485d8aca4e2a42bd01917c520de3db8feb20c2134c8c0480d87660ee429b880d09ca203e34a80fd1a5120361d983b91c851fc61db83b325f611c431580ab1af11e6e1d98dc11b8615dc7fd43c989a60f223c5c61d0c4209aa3c4c9790c1d1b4e02b802d1c4916d625f90ed251916c636094108b130d8431887448b0b139495084e689bb1c1c5c944d98e0e1fc2210c2051ead105623285cd07b2137426c874721de15d425743c180760f1a1dfc5f910dd014e027802b129a4c3a015c0530056379a15bc6e90a09016e4258fd6805700ac025c57f1c25))) (q (q (ReplayFast.packedGroup 6 0x62e30b85ed07ce184a041c0130ba247aa01ac01301e20012011c023006a3a2c2258e86806b113c2288f7a80473e74747844d1f05006e196839c802700d400d808300461b44009818b13150ea61a982fd18c1004e00983b50296142a17bcd9b1fc2424a0ccc3532809012e18b91e48027006c009804b03162462025c04b006b008c01a88e509a22332025c199006a239404188cd0046004c491856f10923f7c4c782cd05022f940258960833300d447288cd25ca020c01186d5131e00d4472801b133e23341c18199093e03742b989811092215435b878712ce0d541ce82fb255106660418023136a1b544d8401b806a239446680230026248c1d484990ae221247f28fdf033223340118383002600d44728923075212642b888491fca3f7c9f182f703123f4c93c801b01061dc41da8f99091a31ea17bc0830046004c17b43a98106165217bc91f0daa2472041c083109200d446988e4810700d404181730026006c0d54083876a233401a88e500463f7c9f186d11fca0bdc7e9812b0a16020c1d983a92442240a1d9c03500360ed43b789c309ea3e621d4c3b5119a00d447280231fbe4f8c3688fe505ee3f4c095850b0026217a136c6b504d90bde466801305062442025c97f0d6e2632011c8cd0506252a009c2f70772227402588a500961cdc0b683b90a7e3fec2b2889d119a13ac84f85ab0b3a008c00985a707061e4445483a92136212417d86f3136a263c7ef8d9b072a050c1798981068a4874135404b913a2334275804b0772065c1d989cf128222a402f89890612251a44ec8cd09d6012c1ab88d3109221547ef8787113a273c4c888a927c64c741ca814305f61b448fe8988913b233427583b911a6212c3db8fd501fa2272275c3b9032e05b4466890f117e2424626890b0e6e14fc7fd8565120a23dc27588fc917f065c1dc80830752242a452c3a913950ee60cb88a50772236c46f819f11e62394466838321361e444248fdf0f5221543c3802105f6212c3db86d1250a231449888be92370d5c58848ef872a050c18b91fc8e131b5438448e98daa4b0a46cc28b1b09233600d88cc91a72e142b748bb8ee22112457c771075522a63c8908d00411a8e8d3884a876f3f947ef8fd3076e4b0a0ccc383076a4b0c368850b02563f4c94c891a80430d5c49c401b91e606a4472801b11a62f04457909f0aa215c44248fdf10522f9445d904501aa236432c8494803722bc00d8199114a06a44728bc102da012c47787370756150c3b188f31ff623a42a885650ae2236446f86a31091006e45781a911ca427c00d80211152264c46c80e9208a22ec4d5838918892f060d4899311c92efe3b183aa916f0e3c45b4bbd862a41aa5d8c38b18952e7e1c890209323273c9338990973703f40bb4a918ec611aa45bc31523f9083e6e681f5041e3d22457c8b704fe22ba4e4c217041a391a4e3d091040a271610481f11e5927060158d42937f1dfc3a249bd80564f2a4d4c34d135126ae45d80dd1151263e4d5898f13961b7c4e049bb840e07c41048e5093733bcc0fd8e3c92030d9448049b784663a124d9c3870dc526be9b792d6935b4e9c42549ab931e1b5c36c89c4935300ac12249a7871a4a724d2c3712595268e1af823702f1248e2a8855312452686015834d067609122cac59d0b2a0ed41d98611085126761ac8c9c9327128c46c4987896a3e924c2c4a91521260e412884e92f342341ce4977a74a212a4a9c3752065253e24d85709283242402589c888430824210493d893a10dc92d493b8056474249bc6b50ec623ea498c39519210ee61da83b910b913ae08f84ea90674a1441984d690bf159c42f492f893a4b3a48bc11919e12016402895a91ef0e0c47b490786ee05fa480c315238520be1b2882e91ff1ad41b882c489d70ecc1dc86c10a7e13aa47bc353262a4c7216dc28906021b6416d48cf9df607ec722489f8bce077a44ec3b30772218e29f84e490bf1cdc0b585471ff51f863f08176905f0a2c18a82c48fe30e3c1774799970225f22d1c38b253913461c1909a876f04ac368850a83d7220496040838106233402581a31149020e2688359006a0edc1d98083130e012c0f588fd130a15342b7884b1fd61d143158ef90c62260c4a98545018e11da041c5a306b2012c04188f706120e741c1890e8f133fac96045a386b2134404185a303d60ecc1dc926f050624f449d86e18a9a19563bf92c08b4700d44c3894106120e741c189c68107134401a83b307721ffc7f580830b46261c93792c11379168e0418803107a1ffc7f584d103d60ee46e2869517d215bc2a689bb25822612041c803107a07ac0258035120e24142a680830ae113460f5804b006a168c48389050a9a2ff42d1804b11ee0d6426883032505168e0cb88a903d60bdc46f8381272a04d4268c32500962314479889f05160e6c009816b06de045c39982c122f2065c34a802b0ff64e0441788ba83d70ed48ed88c505ee07ac47942f7806a23920f5c1eb05ee0bf4181892e85ef15441be8359076a0edc1d983b92506308c3fe88030c563f7c41e92c30ae21b4424c85050a3211bc43141eb8aa20d641cd804b0e7a00d419281eb1b8a1a5417b92830ffa3f7c96186d1095f1dbc39242f7860622ba0f5c3b523b62204446878703d60bdc181894b06fa3f7c1dc85510f324b0c3688c2d1151) (ReplayFast.packedGroup 6 0x4b2246fc28b062e0b1246dc643197123362a3810d02fd11fe2e3903888f71cc423d847f0fc6224c3ac48c58c8632ca32ac5510ca9020e10e8265200e020c12147e186ae1f84010487f8f6e3fac92048778a7615842c092df0d66505c93b928d009a2562430c7b71fd641847fc900290670414419423f847a08fc1a847f5811e023401247ef8a3248ca2cec59906320a2c2cd858f0b391f36163892723e91f061ba934d26c240cc31c82ec8e3f087438f90208f6701d41fa40818c3a17d4176405580aa00a404046cfa0c21b3c4bd47958ac245ea3bdc5530f811d0639086168d7b174c3ab44c38c3e028422140138026130a35bc01327711aa60098cfe8d4f004c353462580263592304c0130d5117760098d0a8b6f004c67d4225802608922d9c0131a2516b60098dbc8837004c20d40f1802603c22d5c01323d516760098c6e8a3f004c63145038026411a275c01325f111460098bae882b004c86443e7802642e21e0c0130d790be6009908485db004c2d6402580260092142d04f0b32110a137c06f22e9073e2db905f0fdd07067e783e71abd05d60158da11aae0a7c71a40878aa226fa02cc04521cd00ce02183da804f009c043805904de05d401585310a4e147c2968d431b2616dc10682851b96073c874886120ae1fbc683918f1c16114490381c100661dec7fa859c804f021c02c826f02ea36b4824802b1a86364c10685b70e721cdc6e581cf180643a414b845110c240c482b83c1004e132c36685cd0b39073e39c85270a5a1bfc17681ce850b412402c42398afe37d2043c05904de021c1378059209218046e590290cf61892043d0491f15016613781751c26016404382f90b5635b46c98285191600ac1a68531069e0cec293851f069214b42078d431c1636b42e9918f082a21fc1608d071c06092c3bd829d04722d9a142cc8b00560d2419d8695058601642048d431b9600b42289207050a1f342818669228e348a17cc26f02ea00ac04380590676147c39b83490a5a0be42ee82c3171a234c2d987b309c613ac5b68609053e350a304c02b1a7208cc33f8d991b1e119492b45b38b6601640158d9f1932354c6bd802d0c121e5460945dd84de05d402c8bbb06920d0c70982f9176e1c3c1788b99070e1a5439b85dd0ede2e9435b84eb05022db235bc73717720d645dd8e130a6215fc35b8d6b033e2cb235bd181224a1d045758bad0c564ec22eecbbb0e6e2ee41378e1306761d9c5da85dd0b121cfc5b6862b135117762a8888111163f7c41e875d0ce615c217cc26f02ea01645dd87371772384c37f8f7705f21a543b58769034e06845758b2d230240443f342f985f2364a2cac2fd250512362ee887680d3149c2968068810f09bc0ba8e1300b2021c50b804306860d240ab82ef00b2149c296848d11b61654283806f012116561a4804306860bbc39c851f0a5a1bf42c787f4891b180429387370a5a073c284848d0e4e1da45d08bdb17a219fc36f857f1bed123629685270a12010c275860100561cec19d87370692463c0e682c10b2a46246c986b70462119c246859d21791ade5b48b7916e62d9c36f86b6810f05d41a183491c2609bc0ab82ef00b2231446d80871199236e293852d0e1e01a68818068919b2eec1a1834905de2e64293852d0a1234c45d948c582ea0d0c1a4826f02ae0bbc01580590676147c39b852d0586138c4628b990f66367c6bd82cf1a59231613780879f16021c7de48858e1e193c87184e488a311446c947f5a31a0f7a1f3c2d31a290a161a4834305e2364c6b68e0f03e6353a137cdff07ce1cdc39c8e1302ea1fd445f802b069a0cec13785c5048a00ac1428d931a8616745b38451853e382a142c02b050a31e41028c7084df09bc2cf861284df004c39c873b22fe1cdc44285ad0be2233427588c509d60d341a185f104ce11441378cd3243608c41428b7916ca196c70342858056081c1088d3884df17c41a6834304ce0a141378e06919b0d341a1917f04ce3f3460d8e06914b06a43b447f580560cec1a482c30e36185a1f3cdff02ea384c2938343069214b40ab815d114a00f476882ef07ce142489d87f4917f1c6c91d47f58056341c6a18dcb1a4635b4707885f0fe92296015834902ea0cec1608e130e760d34298851f0e6e14b412188c50462229445f88b509ca23342e388d317d62fbc1de8dac91a700ac46948cd8e6e1cec46288cc91a7234c69c8d53054233e2466c7370e7200ac1a4833b058214b428f84e50d9a23344e088d317d62fc41de862f1b69234e686829f054633f2466c73718b6302a462c5c50c8d22fe28f852d0a4e14c4828834d067600ac121834902ea0b0470987370462229445a8c0717da2be4272932f1809229623b84750b92010c1ef857f1b12139a44ec5f11bd9217e10281f11abd1ade0158d57053a343a1f3c71507cd1136015820903fa34d20bace1302ea11322d9c02b0b6e16cc6a945ab991610446f345a7841207c46b8459d8466380a2cac51f0a5a4652246c9bd1bdd08c60158231091a352a118c2330462330a275c02b069a0cec1218ff5135111362268dff0cfe379a246c237194d114664b86711925113670987370e420e943b543e78e723d921dccb8917160c145c943b580260e4c10e828b0ff634fc0b8834b223a009403892d487670d1419b82c0865b013c49391df239d)) (q (ReplayFast.packedGroup 6 0x141b587f0800b08dc0dc801903760e840024237916608dc4b4836911f20d944a881b50746199c4b185b710963f5c4ae4521836e06d447e4237846e22ca002c35102d622f4002423787460da429088bd036a08dc4db48bd8022007c06448b3837206ec3f8c7f106a11486000852120111c4e38988ce914b3bd40fe8f108a430d9445583a1074622f445281b51166055c0df852111860bfc78248a591560e840da81b70b4a165c3238bc68fe3004400c801f02d603240024713840e07c472a46f98ac214dc25f8fed0e261422333c1a91192181e14188aa8b6f3fac3db835d04be4a2a290c1b703761fc2287c289204512ae2568580892b3a5c7844479829641ca234c6b31fd90c463b8903285df25944a8869b12d10ab619982ee84830bf49a941cd893a12520c2c6c123b9044e25584a3152503c65628ac90dae29da02cceb5146218bc51e404582260d2c02c83911a7e08741b28347223a106c1d38045058a0b0492280f1216e14840da83b521b2090449582ad21b219440b58529068e14bc0b68365030a07345988ba317aa32a436c87c317b61f543b18bdc855b14a42978504839b4364294852f02da073459486df0a0a2cba120c0010cf6387a0e6c6510a5214bc646812b0a1e287c5be8a12830b2bd45688ae7191a3a64095850f15e1044e02c83911a7e08747f987fb022602ac0c281cd1fb642c4023841b0ca209040639005055a067418889ed062226cc3338ad686230c442a886e30ae20cac4d6431186224fcc2b843119096310c56742ad833a128c4ff89e115624a8c5594241843a01643fd8113072207347ed8047034611a20e6c39106ca0e9c022811304820b1c10e8ce50b9a01640d081cd055a067486541cd813a090416385cd0e8e087430e847927061aa20d0c26b0b5609920c2c113008a0e441b283a7030a06841208da283430e441b28185022601643fd8ff3043a3f6c8588757008e40142a38468830b0e4402c87fb06ca08741d381cd1fb6072c0c281a10ece0c420c2c1cd00b21fec0c285b70623068c18845b7822608747ed8047072201643fd8365074e069c2bf8469017e1aa485b8521086111a6867842d8196418a0c2c21d039a3f6c08980590ff6061482c80c703520c465638a7715922ab44f3927f1886224a0c2c21d039a3f6c0898059072234fc023841b03520c4491e8d5903090c461c8821d00b21fec0d4826520c601b403d81859442061454a84b70c0e3df20e6c113072208741b28ce500b240240228d3f04820b1c2e68311018e02fc062846d08d218ec354841b0b6e42dc29085ab0bd610b426689c70bba4fec0e64311808a044c12082c70b9a1a5431580ab0722016410e8d3f0c8a187420d80c103522b1c7f889e6830b2a542508aac82270e441b2821d04860c4402c87fb201233948ef85d1030a044c0e485d10722474c5cf861d0bd616da0c2c081205e2e7a089c39100b23fcc1b2821d04860abc8ef86f90e4e044c0ab850b03091be61c89319173e17ec676418587220d9410e8243039201647f983110ff6418c0d490091a7e177406a828719ca22940c28a21158a29dc55e83072549061647a81850df24b8c09a8a12830b29e455781350946061237cc6050df123d62a98aab14ea3f5c1c293788df34b8c7c98f5f09ea07e47db86f91e8122964f78a0713ee18149c344e193fe126c4fe411380b20e441b29009043a090c0e48d3f0ff60c4483185dd1fe60abc8ef8045074e2294673902f0b3217ec27084310e4e03540e485d102260f7432293fb0eca058c0958a95130a3d640c28b5a914b01641c88365201208741218ff3055e477c2e88ce5074e2e7c040931909c2044c21891df06ca397c10e8243039217441ee93fb142d13862bf84b51a0a12da188c39106ca087467282ad010601149c142ada08a01cc5cf41a1a26e220c5cf4045843a01641b28391008a34641a58350808b01641c88d3f043a0d941d38045083606847ed93d503960ab41da835101e242dc29084e111061c540aa852f0a5214146438d911b9234847068211062113861c8821d03423f6c1b28059055a0d440788521216e0e9c270857f1a6e4d7a290c07500f60992270c21d03423f6c1b2839100b20ab41a880f10a421384299846f216e072c0228431023e0f7a270c391043a06847ed836500b20ab41a8817102f646820e6c1cd1659068602c862b00021fec1c8817b043a06842c78641220a099406581ec85630ac4270821304223902270c2b11e02085471e42b1840a48da0e6cbbb17724a8c57541a18722016431580011fe60ac410e836519ca011469f841b074e18740bd85b707ce17cc2f584cd219e044e3218727114901661c88365074e0d2439b8739069a1cec015802705860b0402c89a90486173408986c519be1c6c32284692561044e1b2834900560b041c8834d00b2090c0bd911d058626a42e680fd0d2a0e9c013873b0e721cdc35d84e10226106c1f38769034215fc0e688f51a5224846ec89cc91eb23d46ec890c839b0bb404085eb085101660d48365069200ac16082c30e760d3439c873707220e9c0e6805904d609941f386b90ed107361a4836500560b0c34a82c10e761cdc1c883a71b12073411881a301fa1cdc482815d1f8924165bb8d2915c5240e135919b0bb923f64e389248197005400580ca91e72dc40c348e58516) (q (ReplayFast.packedGroup 6 0x87465c93370c5644aa46bc1a91579232e51b827f143d22b643e8aaa914f25dc43647a3875a21f41af85890c6222044458d791fca1e14058920917ce05dc07988588ca70c84022421b8506287a070c55f0e620e040b48353051246744ad88f30ca619643fe81311fca1fcc5f3809901c21e8c10d47438aba2aaa0d3c1a71579120e1d6869b00ba3ffc694888b01e604043c2813912f6464c3d643b18f86224c3f392090da204ac45b43af8d6a0dc446f43ad91e20ec41d788ad0e864c0444983ad0f864b5c2a8884b0ae22f9c24188d6875b0eb40ce88a6875b232c1d688ac92c719dc3ae49618dd21b94176495d86ae04d42ac88f28603187c81942a785120c0415349598c7e1d5a466c3770456233408a802491c7052406181550455228e2e686ca818702f4061802488ab253c4c18454824b151c25f86c1024a139a3a1c8a303461d0c456c8ad11c51d0e46588f1075b235c25183ac84e309c43a14957884a3e4a4aac43d05d908ce7f587b720c208cc8c049518ac24422272c503004a0f5c272494b8d8240123e5c5590f95252684384f890571d841d543ad8ab60eb41d7882a928f0fcc1fa858f00160f724a2c3dd0e6925062fc82ca927f1274247493987a64bfa419c69d106520e636a8839252d24d61458dd092670c149bf48878d32221a415d2210cb220aa495c35912b512ae29c84aa915b24ac14188ac925b224c95f492b8352232a41dc62f17c51f2e09a84f910761f2c65448a58aca4a32137c5f904dd16362c688a48553442c379423b84760aa2494c69527ed06562ee8194924b3354092836f232e08ec1604923954a126c55849218d2a1c32073cfe51fbe039a48fc63705d9247629d875692334f7c809491188ca4e82371c6610dc5243e92186bb24452436802876e9217242c72e81f51dfd242e0f981ff1c7d242619e900a920f1274910865920291fd62e6861f05d9001600287f48103001404047c1800a1f022cec0050b390ed600283b4877f00141df4013800a004a35bc0050d6d1a36002868c8d4f00143534625800a18922dbc0050b6d177600285dc8b4b00142d24647800a191a28fc0050a3d140e002850289d70014275486f800a21ba1e0c00507810be600282f885db00141764025800a0092482c0632235202e89a875283e3013c405401983e2081c72b4005800a09fc00c45c1806e170247ec56107f50016002893511fa0a044924005800a23f6114801891f30dc436548f592ea3ccc78281f51cc523b60f98f4883ef3dbc79981f71e0923a67a38f1903ea39e2107c20f1b9a3bf41018f1e91a7410496048cf9fca3f7c90492b30fcd23261cb87029187150c3ab48bf80da01042ea893a917b03cc02e877290b3017404a88588f9f1d1c06846e785224b72369c6d304161f3a0e7c20d039d170607985c085271b9c14982f291730ddc9ee480b8572479a017c02f101520563db881488a304f4228442188423c3a459c30b0369056e285815b085d22ae0958c8c91433fac33e934e90bf0a0450645b7863216da11fc02b047d094e1c2825290231544474480582da37521e4c039079106f601581bc846f14dc11b44698a7e11a23dcc3670f711fc61c78bbc8e6b14dc93b45b186e216c2396c5c71cc10d3619f834c8d2700ac8ec44c388c6130a333c63b199d199620e91708c8f1cdc6d742dd87260b72304c35b2511181e1b7920a8b6f0e4c3044049a74201221a3c347276916ce19e8cec8b5b17149c745a5863216b2154c02b0551167e1929358869b0d342d9439f85261a4a128c6b31a8906ee2b9907f280506e695487fc836f36ec493805e836b25e42b740198b6e16942cf81b7037206ec303864706ce4f543158001036a1c0c332839f11720064008c0111d5a09447a541b5834623b40dc81b506ce090c05593d50c5635e445046478c0e199c32347038e6e4d2a333c27b050624a2323c60712de09e449a46078c0e23242db81b726762e7a2dbc00512ae0a0c492431d863a256a073c81117cd007e4dc81f1040e392200cc019003e064407345a982be13922d3c10506161f822cbc31f253d1486181839c88f30c7c23c42338d2a08ca226d2db0b010e8e0aa850a874312f4419436981fa494218ec7fd1fca3f7c11c42ff85fa0bc61ac8ccb20050bbe1ac830b100a1d0a151cdc504e340ac3c64255a2220e72129c1350e6908e65f391b925ad08de2b08580846703f4a0b42319d623bb41518ed28457151c48341c18d4200820bac3611df10016002839104e222aa008c25504a63a6a002c00502ea068c2cb87370b4a004400f80c90c8e08c20bac3690b2e16a4002873702ea1b1c2d282ef1c6e07043238e290cfa08e20e0c3690b2e16a4002873702ea1b1c17787691c6d05d600281c102ea08cc4924175800a07041b48175063a08ac119c1b7036a360c0f88d5a84571cb439b81b5125a25144a4893306ba0a241c38c691ab608ac11987f3225507061d2817586d2199c002833b0e6e16942cb83a70c8e05d411b8521128a252449f85510c621c0c62341758e6e06dc2d481bb117e1c5417882ff04fe24b449988d302ea05540e042ff836e06d44a8892512aa0bfc42f8d3886d3001419d81bb036a0da41d08323074e1c6c16143a1800a0cec39b81bb036a0c84160811f1f1d0da600288ab046f06dc0da844d0b4e351a002c1b90376) (ReplayFast.packedGroup 6 0x2ec50f82e721c64d0c08592dd13810b9e09183730a8204640bf80bb143e351472c84770d5e00141f6810b00fa0b9c0b140b9832e4fcc2b4876d0ade21244258fe51fbe3fac06083b70fce4824368812b021611c423b864f017111de1b981171cb2298a238c51b23c50ede5478acf159a0f0c55d40f7a5ee29b46268a7a80e70dcc039807501ee15040cb811926d50e8e53392c1156d0b26565869f14cd03de06a80f684772a3c5538ab309364df205cc0b91f8d01ce06a802900e603dc086cb7f02464a846a240f7832e031e9f9856f1092212c7f28feb01824b945f38a8e818328044fc8a0707862822039c37300e603045bf85410232048c6a2817f21c602ec50f850a8183065c9f9864f0ad21db47e3856f216621245458acd076e281a039c0d50ad21db40148373018e02ec060817b1cb2287c00280250a16065c0b18073062e03dc5bf8d4503e24bac2f68431041e126450a937d13dd03de9f986d101820dcc0b5861901ee1bd42c9828f07c20b24215823b09320dec2b88af1109103de2c785ed07c210ba063ccd5022e05fc28d85190a0e14140a5815702b218649ba82c7051e48a44db40b9a1662b2c5338655156d00a62b480c719e211dc0149005017222bc35286b1118a03bc08a810d0cce2a7c1f882ec817340141d58cf10ee21c3c1d140298ad21dbc1148173088a031c0cb85691aea32dc48b8cf102ba055407b8477022a043454f807b07da00a41f8854506e605ac23886e5017218ec8034471a5ce1c948c78399896e11c205cc50109fa1b9455582ed02fa1cac2ea88f50cc100a62b4876d166239e47b48ef11d223d1c01481ff0fa202546ae80b881ef031c23b8cf10ad2065c08a810d153e05540ae8d750a1601f42fd8b2d23b61b9431d8af907321dbc07b439986e6401a07bc5fb0dca18ec6ba8cf101ee32dc063837302d60e646b982ed02fa21d43954af999e2055428585fb0dca18ec0ae8115018e0dcc597821d15f2092a31dc6410c760bb2597d1db03cd2cb66788569032e055428586d1122e35d49f9876d0c9e15bc7e3884921663f7c56687e7140d2a7e54f802493f729049998a5288ef11dc0cb88c501d911de4fd807519e235d4063854506e6065c84c8115021a009421f8243252611da4fdc56919e2055406a8b2f032e245c0ae850b0da21dbc59692230fa62a644cd89fa965b2cb40764b318ad21db43278fc721662a2c9728a0689171bc4377848a965f33c46ba8197022a05740768af9165b0874063837304852be64b89243085d2bc67f28fdf03121d6c5054661944e283c50a8a1b142e198424f927895d71ef49f14ae78d6a401256bc69909ad1e761f092290b92173c635404986e61e740244ad180563a021c5c38b27fd2b0e305860d05d922e6372870f117106561cb8194958313142844abf87da10a438a850a952b4c4c54a908a957b0a1429a4aaba606199a54fc41522b92a5631f863912c122e64d988b884733f947ef92090fce04ac368850b205e08e2543c117045602ec72c80c1004a15a451b8a8715271dc49694a879fbe3f9431c84eb03ca08e253ac14b009516561a9859487532d2c1d48b50943f052450f4a6382fe270605d89c0949f0dcc0b5821d072626343b888fb25a618fc365492b85221c0a2efcfdf0fce3f947e98dc5269e24ac34185b923f2177a51bc77111f50bc617e869f05e115ae252856a943f04fc01249b7936e1bd24bcca4507122a0c06e897894070bf45094979948a2a3c5408979150527961c7935c939f4b7c98386370a3d273628f8724939712b41e5842a9387078c11248cd87260c7c9b688cc9383030401248cd919a0bcc0608291004926fe2a381170d6a0c94a0793d7045526f60559006937303cc4da49b78bda10ba4dac13900131ebc00449b38c7e18e417646a18d42246a4d8cc5518a630da40fc81f181d26b61ad81789357174c87b49a98196432a4d1d01d26c51a4629a86910991267e1eb84e893271edc7ee481f981a1b5c5fb4477a48611da3bec77d103d26462568cf6931f156c8ce498d8e7241ba4c5c36d049122f64bb83de875b0eb445e4859875a2162367c3ad0d9d00261d680088ee70eb43b945df875a177a40fc3ad103d26261d6912e8eef0eb43bb465f8afe3e222f2c65f0eb21794247498386ba3be24c0d017109525fe14587d48ecb0c543b249798cc2126c93d47c78aba197406e90930f8e07324bbc00f0991086e1928d4c834f069c10d4975875645dc80249738efe49d2191c3230089069e56181a7150e23c4555496f92e625a6338927891e3128c46ec65924f1236e2518c46834f069c0ce8a0284372af40d4821a81af017406b88ad8f6e3fac45648cba056253a0d3cac3034e293c17b8aaa915b0eb41b1906102f23274079803123e10b561c6873102d23f947ef82d50fe51d961b2828b0faa0ec20d3cac3115a232c3b2821b11b6069a456cac3115a28dc3b2828103462a1a456cac115861d944568a6306ba086c10e8391266e220464e88f1153d22b6329821a8f470d6493487bd16211d963b2821b84362a1a3b2c9e50f462b0446e89690eca22b455e496993ca298c1ad839112ce2afc86a8a7506d64d724b3c36b12cb1d8c99f48dd8ca6232a46bc7b51102268c5f147a391ae4a8c51b824f11ba1e8a46dc3910abe087446d9337153e212443648f18722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ccc55d40b98db6153c2b8884b10aa02e43c384bf0b2a1b8c060d10b018229f236dcaaf1562250c7ff466193b227a40cc89ec843700a436d8867115e213c330854f0ae2212c42a87b70f0e4a142ca821b140119863308aa8915f1b6c2b488750a9e15c442588550f0e06ac2ca87b7250a086c25f9305114329ec12f802114f9086e10d8a7290eb27fc558932f155212fc9828a710b2a200c41e85710aa22aca433ca5f0a9e15c44248fdf244229aa36dc9d913a227842a7857110aa1e1c2ca89db04371bb4885821b0db5213e25f853f06ea1acc234908b200a496240ec0c507511f466198c5f250a2c923bec12902c51dee25b87711f491b8e0a28565185a250428346dd843a232236dc18d0a151ac653d891b15951a9602390ce8cc32e0494242c9a1660b222c1c58315750b9e021910685930b2455b40b98f6e3fac05c82e713d62ae49428a688bbf276434e89e88bab27749428a5a8b7315a401481aa8b0727b4535932f159d15ae55d8bb1149914865238bb1153114061208a7c895f0ccc8e644a582de44ca23bc70f121911561ba86b112b1104e1ba860b0e3626cc3ab43bd93a227d4500932f14110ea654f80bf00490e8e25184a915350e2e522909315050dfe79d82cf1ea90bc61c0931a85cf0e8c8598dc4822b0dcc01289c1022a05fa12bc2571406284212bc30906062962128c4a9150104962a78a8281c326cc1234029805201ce54780498506289a014c049005209440248029024a038403940e7a66627d2070c79110aa1e1c4788122805300a40398551021a21b4039804901ce065c12b89bf070615441b9822910923f7c3ae817b049e0874070814b063e476c23c8393119a17f414980bb1366092212bc5470dd222e43e040e191e227fc52f8a7105fa03820bdc8f10cb6292a086c8f11535039e03980490ad21e4442a8787032e039c08680c1149e27ec3c888550f0e21247ef8d9b0247297c9998aae821b13443c882cd0dae0ea4533835302f5039e0cb807307064a742688791109201242a38569022e28dc1b980e7021a0a2c18b82c121562a4a086c04913ee29c454382f71485039e36b90a4818329e49998a5880e701cc04cc9f910fa2a0a039c0291502154443688491fbe20a40398a6d221603545418659039901ce93f8a82809300a404c804900e62a9c54c84a5021a29ac5678abb032e4fcc46940738092026403980290246065c08683830aa203045528a0914d22a5c1a9856b036a21240bd80e705f629ec9548a548183030411dd1db0437412423c40c181820bc20bdc383109235a442a40c186b20e0c2a88791036a0304539865514b1048e2a88049013200a42b48a8d14fe296c540835d094a15c44258feb0172400c25f869510ce01242a880291502026453f84a50ae2212c7f580b9097e01cc2a08a8d14b60d74801869509ce1d143158373260a05ec80382e6809302640398029225201245478acf154e2aec54c8359077a12942b9884f10aa20743c38a27032e282c4ad82110426104a060d1f9109101260148073013244a402485690962030455c8aa5152e0ef409140c180e6086c19285690f22134442586d10181086e0cb8099005201cc4fc8a7f15020e34252877b213604ac3688117064a142c238816300de11da091c4a51ef503de18c8934813301cc014837301321504091912916fe065c08c8d4502fe0eec9f98695015602ec50f80f704ae371411d888b04362a9a12bcaa508aa2ac211dc38306b23714440888d1fbe1e1c9f1839d0da20bec285841902c503de5468a5b15022a0c1ae88cb200502660148099159e2a9c55d819727e603dc53592c11116086e41e894f156503de04c8a8f159e0d640148073032e4fcc505816b04762acc07b80dd14fa169452b40f7951e0e045538ab3129e21543c38521144d026603980290452065c07b821b070602645528a6906a6095c1ce82d58612289212bc551100620f428040998436177c1c185510ad2026418f8257095e1a546e2888111160dfc7f28fdf107a4aa45f3875d122615c212bc9fd13fe232c2c140998436177c2ea82f106b20e0c2a8838b0cc235ac16986db0dba37149a7839d233a16e43fe861b1fca0b545f381b104ae02643be466194de29cc52c8a7111964b02178ca0113ee0bc44fa45df8da21bb49f1889b0f0e1754534859514f517562a893e3113220f42b888a11125160e50092c113e9086e2a88a810172222c41e894f150503de2a88073005203dc10d810b08ee146c28c847102560e2c5528a09156221ec424894e871715441ac80c71df227f210dc11704360c942a886d112c24f8c110889311323fac41e838b154a14064a78ab08717396408b83731b8a4d3c34a862b1a7a092405d8a1f000a058a07bc073005205ac4fc80f70b4a25e207bc02901ee1b44085847708e204ac4fc8a8114da2a0c24d81ee85cf2a04541838b148a126c37140f78aa22a045368a83070e160c4a740c7870615441ac8569241223cc3e182fb01833fac6e28695095d02e65428a8d2582296a039c02900e604342b4876d09de065c9f980c70ade212442588551fca3f7c7f5878701820edc3f392090da204ac02e80b901ee0b9c85992c685cf0dcc0b58117062e237c14582f502c60b049c288be81733f7c96b8a8b0bbe2b2a039c07306e602e42a0812316fe04646a285d302fe) (ReplayFast.packedGroup 6 0x6840418245018a074a17fc4cd208a17dc1c8821d0ec60d9c13b80cb203a406c0d08d2f048a011c49d42df8b1e46ca15bc5930b36184a152d1ff0a1509de1c8821d06ce1fac0bd878b0c8909be338867b1f4d056e1f5815b0e5108864858e4e843707e472b41e79c9e07e472e417b84921744121415183c205448394125843a03a4865800d1ee6090a063c65b16b9017e4b0868f1ae5016e54589dd14da2a141538a5a80530d741ad8b16802705ec02d805f108a004c0148569151a086c4ee83631502049477c405f80be05ec00980290ad227745428a8b1506128c26f8a8d0756261a02fc05f018e016a02fc5690052016c11080ef0cce06ac0f3805e8443004c5228a8f150212a45d840718d6a2694038851b0a321ba415b872307d60fc482940c7805215a406381aa839715940a2819482f715a43b8805b0ede1ad439b817b0b7215941cb8d3f064a051469e8194830b14fc0c241918852010c218417b8ad21dc40098a4500b615a4547876f17622b9c128410b8a36327a075c27714ad01460478050818311048404071936611aa009c0290ad206ac038805b043a0db40a28e590aca06540e49341002501c6009810b0ad200a402d821b035605142b2899901de199c0f38771075603040e58507098a05ec378863b062e1bc407786671cb208840c8807101d505ee368861902f508860a2910b044243cc046807c839715a4014805b0026086c08580ef0cce079c3b880c107561b444cc81ab0bf20fb40758641207205ea075ce5906da08840c880eb21ae10540e58ce505d9088606983a9018a12ba0f3c32508ee258435c817d0e5505ee2688fc715762b3434c8ace821715a401481ab028a016c72c836d0ad230b428584c500be1dc4077866701820fac085863b05da072c1e690d7103a3602060c5690226378202fcc2d098a0514285832515ce1dbc39287290d7217bc17680ef0ccd004e2b480290356051402d8e590aca030425f811f2212141c2fc805f072e0654069800d00160b2c002801302c613a486382ab1009017e0608569005206ac0a2856522121b4402d805f0ee212d41d180ef1ca603dc7d6410d954e126c55940c18ad212d406085690ee20e8c7d240c18ad200a402d83250356051472c8565018208741cb819501a6046c7169392818315a425a805b064a0e8c077810d044203047d6817b01ef295c32e8ab2818315a4014805b01de0e8c19281ab01ee340c0a28e5906da1dbc35a8d3d03ce034c89f879d157e105406086e91366262a060c471018108862b593c71fee1482086c10d154d079e2b4876f0d6a0c9419e93df11fe48a40ae81e71cd23e7c7bd939d1e7501e625f850500f2442210dc53d097e06ac0b68565155612fc08f8145185a410c43983bf1149017e25f811f00be0c940a28c2d114a09bc0b141d587060df45aa41238bde142a063c397043a3964192814501a6177408d8e2d02c5030620987268173150c35b405b805202e40608a5b13ba2a0c02d8a851fae212c3db88231fd6500407e91b7150210dc24d80c715163ffc54683750a7e4bfc1dd84530c5640cc2b48770818f2a0c5408a5b01fa2a142a7835b08d23be4546405ba50a1edc02d40c1805215a40d58123018e02e40ea84bf0ad205b42b2821b054a1cdc1ba853f093e14d42868fd7109621543db87871faa165406080fd014a139c97f814510ba30b422186ab083217e411086f505be058a152c21b0246031c0ea84bf01720a947eb88491096215441487b70f0e3f542ca80c101fa03548db885d07c60cbc17f8aa4865f153c21b849b09210bfe1a984b115460c2c34d825507062a9a152c21b0246031c0ea84bf260a3f5c42588550f0e1654450421b8246031c014821b13d23f5c42a8787266627b210dc123018e153c05c81d5097e00a424f930513d6276c17f85950d2a200c8a1883d129e277a091c629018f00a42b481ab018e075425f8c2d0da22acc5758122818f00a44f08a5f03aa02e42b4821b27e627fc063850d08d22a6c07e86a310d9031e559838106a62ac4996875b0da2031c095847110fe1ffc1ce83091435086e01489e114be02e40ea84bf0302127c9828875156229c4258837d05fa2a6c792844f1845075601486090a9e191c0ea821b0db63f5a10dc35313d2278c2ef830b0ade06d4425884d065e1fa43c082a50e1a08244e941d5805215a40d580b90c8e00a4304854f0cc21c743b988491096215441487b70f0e42ec7ea92850b2a02ac07e8a730436075424d8a9c8ee700a47eb86088e3b00a430488f10b05198647889ec8c8f00a4304862991e229aa304ca5f13c22aa494287b50f6e3f7c4258ab30aa20e0c4b185708a1b450c8bb83aa89bf250c93843018602191a258d143101e46da24fc375028a2a520eac6ed072a442c0a7930522ae03549738471098a0f8c1f581d508aa125c4d982ed068a1944314421b828a11a432185430756401422a870f0e3a30b428581630a1a360205cc0290ad202e453f8a5b13ba2a0c24f854f0ae2212c3bd87b7250a2a14a0080fd1fd60d6c4278a8d0c12400c43f86950a7a13a425890591e1d06663b987968173044c014856909be086c43380b9140e066450540b990ce00a410d86610ad2159405c8375028a22bc25f853f114a442437185f922164bac3b88752915f15cc36dc84b10aa1edc3c39285156e)) (q (ReplayFast.packedGroup 6 0x235e39788d701164c4479244e58a7a13924aac13d2645253e3158d40928711cc83683d512a924e619a9198926b003c0058152925f4fe4734492b809a0f722d4c15f268a16a21f3c62307cd0ab619a82ac85230a44088929a862b0c5414593c30c2244dc2f687f092530e3409a86df21a6454a471c30711c5249645083c086230dc4a07831092270c7c97489ce921b03fc4da40b98c7a02e2485c345051e06820dcc1b9073902ce0b480b28e171e0438540b38abe0d5c1c18731004246743ff8659066202ca481c6610c2d23d635a831f139902ce2af83570706008479282ff0fc21ff405980f31fca21640c448f3893a4aaa476c50b08e2020481948e38c0a1c2a46dc10f02360092469c53f06b60dd4a00817901fa02ac2738747200d01c6681807090670c142dc41b3897a20ca0d8c1b103661fca466c659135d232e1b189ae919312f456b4867897a4ad493a41c98392009240ec65b135d1fb62af81690e62207443d46d78a6e139a16cc8671951006e2af83810dae0c144cd92c301aa225444d82690fda1e1c0eb801b05b121861b1886091731cc425e926d252d0cbe9b2832e8f7718cc05a897d0f7624ba350c6d70d4122be1ba863f0b8e1d5a452c21d072624aa450c4330bde10aa442c3eb085d21fe9048be7257e07fa367c0f30d9d21de095895090eb3fac4944319863225fa433c7c91132454a431c047083521761038f1890a3088c402484f86aa0d4c5f94847868a0cdc1624803886e2a0a3f4ca2f12fa27721a7c65915050b0e62986d518710aee3d48b3b1d2a2d420a8c54d0a9e31720a6c5a5069e1fa2090c6ed072605ac1b7831907920a2c681880302a2447c176814d0b6e063c09080250586088c15d483d8cb23232413c7631349120e7ff88811fca48242418be6903b12ec3fb480f86aa0d4c515480ba44228ca402c393217d200e18c91e48fd30c6413b479d90fa2bea022c3150089129625280248e1b4afc4138b1a8df7154494387588da70d844b946c9959e211c51f46278c4e110a347c9ed016a28fa313c62706a119c629f89388c83309443e8c268c6b2cfc32c8b4881f705bc07d45b9870a25722cec03922c50e961d282b08827104c30b426f8cfa09ba15dc2bb15a114a608e899e8a1b10644ab45058a9e236a26cc13f11c513361a2892488ff171480f402d805a1b4a23dc76110ed09b6192826c80530d4c01441d587020752216c013034d0fde388847e87930e4c2ce43bd8b7e0f221dac55b08f509561ab825485ff0e044794295872e240a149c20d09b109de1b683b484870d540da423f86b206d2110c357036907fe079885883d7153c2a98b5683a70bec35241259496196c5594069953618d4519405f95fe00a4364401380260d9c386839100be0e9c0ce865303462794193812500d207fa092c391043a19c4831800b01960cba02fc0130e1a15a402f81250a1a0c6c0a585b9034606741c88151052618ec0e990cb0fd50496386801300be0c6c0a585b90ca606741c8821d06ce15a4290898d024a1da44d987eb048a0fdc02392d0824b068c18d8653033a0d9c0a8812505fd020e3478a0080bf1c340098569010614340d18653033a0e4410e8763044203549b281eb097e017c0b88529204a287c03a850680bf0674110907126ca194c1c8821d06ce08fc320805f04860fdc1974243a03a48fc14a86fb0a0908fe1c8821d06ce1fac4d089a307ed07ae2c183bd1fc64cdc5548a5f03d62ac2110c1a303a5020e009870d0ca6067410e83670ad20e940d184b5074608fc3b4808301aa08849b289a90fd21d1c12189711eb1020e1c88367208a133480d901d0b56020c697879c847f194c0ce8391043a0d9c3b18277044241c44d4834b02f608fc12142778ec60e4410e842d04ed1fa65668a071fc62aba3cec391043a0d9c3f589a126724d8a290c0010a420d2a17bc9d705ee27823c5ca571416037455946a59fd61a923bdca0725ee27da3b9c96b1f691d2e52980dd155d1c8e5078a1b144e0bdc4f7471d84363ccc0fd8e628437084410d470d8026067435bd3f3198e15bc4248fe51fbe2f9435b42a7955e2aa453889e1054e297a373d3fd1e1d1b6e76182011d6d1ade559909314151a9694889928b47196c2d146a394d64a144f6468f93ea4a144e845dfa0b22144122423f8bbe08fa33dc21503f63d22171c215040e3c7a034c06900ea4d94865832e80d31ee40ac836713ca194c1c8821d0a1601a4838867a83ff1ee41c8821d06ce411426685f705c607fc32989e520c640bc28580170cf71a3c82d83508ce34d944d48653065d18a639b92d30a8e18a2246c201091911de23b850a8cc312c43084647939239ea314c80b136518261c7898c8a1b194c10e850c8bbf494c14a45b983c61242110c21d06ce08822b5c74b0c724972290c62b1a5d143691c876889bf12fc43144b187d617b4285444988923d52257c43108561724441449f898a07a2248c6f105e911de26286f488d701ac037928c873f13141cf4453a092498c17a444f829a1b9a1cfc6ef073d105644284e684431fac352824483ff1ce431d89a083eb3c3c0ff8e5b03ea3ca20ffc20b1bc9007e00f8221041607fc77a44138dd205f430941f783ee104c100820d1df9104e4768f1e87e34834282432f843a0d9c94a87ea83a70e44191821d06ce411417f901d2036) (ReplayFast.packedGroup 6 0x1dc41b885430ea61ab43aa80a3034e1bdc422816d012a038c0728193031a236c07c845b1eba3b947d782d3146d03e61b88737068e14d44bb9178812b06742b4877106e2150c3a986ad01721d5431b82ed01460e5c240890b0342088c04a807d9482057403e88da812b02e41b88755072e12042a187530d5a18dc17685d9108a1cdc127809501f1028e2b28e59028a065408d839701a606742b48771045a058405184eb8746261a11ac27f1429028e072856509de0dc439b8397030205b42b4854301721d543a9863705560ae427583510146096c11a854f022619841f581908a9f3b047728e6d139e3eb479f80f300ae21043ed8136846b12dc23288f5110908b60ce85651cb205140ca811b072e034c2b4877106e21cdc0b688ed074612d40678dfb1bf23a345218ce506a20a1c382854f0cba15c434789db109220741c3822d046a1fca382cf5d1fb2291c8798ce70be23ebc3828fa8948f3d7479f8d3b03f2284a476c5651cb205140ca811b0ad21dc41b8854301721d543a986370d5a13ac52183972096051447690f30a1523b613385f311d9290e1a28a41a3e6058a51bca790daa29f2369cc3f0da62fea501c659166d27ee94e865916ad27ce89b89a4939f3c3c1038e6c83fb07f410a8f471bda39e24e6c209042a3c649238e7880fb079403e41d9a05e07624dbc5fb0a1502e62c78591017126d67e88662936329ec2828a70935f0a0c13f8a2e8eff1dfc50441518aa205424d4c4071f25269e73b8e3b09ea399a2dbd11f0b6d0b8e1718c768cf719ec81d49a584d209942f5834c93470d1419b921e916f46ac392485d90ba39e239fcee309ea3e32358c84b10aa3fac3c3873f151a1ac44f54751850228ca240c865116e09a207cc16d01f102567cc8eab08be118c22d87511d22120404a9316903f1b5440f499f9fd61edc4ad897e92db284c3d48a2692c30e5c0b6911f09d60b1249bc569126d256e4bd93f5147924de8c58a16921b3c2c276826891eb12c482a847788ee141a45bc265203a406c2fa834c89033aac7cc84811f49049e25f812690db04d49dd48358b26163c37e481d95ee4bdc57e480d914e190232ecb1f163a4bdc584464193d619744f143898c6226ba038c64113260e24038465d93aa1b4c4f443898712352406e878b024a269a320c07113261902063c65d018d1dfe50389f114024fcc36946418b46282a2decaa5154625cc54e44d980262774546888f145d12261b185531a924e542b7902d09f50ec651786d315090d8606e8ab082470dbc35a88c30c7a18dc4b08d0305da0c9426c81230e4d05d6540817515190c16318836110390aee40388ac83a70d5c1c085530ade16f497281b5272a212c06d80d9060a1edc486817880e3290415d899303a627cc52b80710c820d9421684890efe0c641d8477f9d32290a244c42d1d320e349ca909b02561b4445b81a3160501c6320880d02ce295c038877f085a12f41c685510e623a649ca8d49253a426c8e0812b0da2122445b8c1680e315445a38763152226849b080710c722cf44368b4311ea21247f38b3a901b19044068835085a0e3474c9395213604ac36888b7183a24dc5814835968e24dc56a480d985224dc58346418c82203441a855314aa28a44d088a7149120d60d18b0710fa2c12406cb4716662d2449b89a10aa22b544538b3c8eff29549a88a4c865719dc33e89ae83a70cac15d924b148a2034192842d0efe1e3414581d310963fac6e286950e66275a406c99327011dfe216838113464e52367c3850aa615bc9ca8d49109604c43db88ad012a25ea352c11b02c516f61c085531092212c7f287b70d4906660cc85bc8d4b3f4c0c48fd52176040c07f88588657264c83a924b057626fc52a42bb85760cac36781a3085a1e34425832106ca1a944eb46cf857619064cf8a28844315bc406884a83a70db41c085530ade08840e9884a89f7017436781768657264c19582ba871f0254456432b8ad206ac4f985530ade212c7f5811706de1cf4195831725761a546e2873f0efe18bc6ba8c1e8657154c2b7884b1fd616244248fe5145235d42168ca91822267460a42bb9326256c15d8a5506560c842a9856f10923f9452b838f27590cae32081a3030a154c2b7884b0f6e21247f284ef0026295c1c692f721362f9c90486d100ba04ac45b8b03183225b44d28bde85772d1c4d48b430a9a068c56a8b4506421e34424884b1fbe20d43db8b490d920aec1bd832b0b6205dc5a080fd09f620bc09586ad116e448c80949a9968a2d242a892f70ade2cec424814b1fbe22dc368900f167d26961af93f5015a24360bb80311219256e4ad8a44934704d452148d9862e052c37882f50bfa142a1c7c38f11b11dfe610877f0b122f820f7c13503dd264e4c9895d033a29124d0c543104d267e2828a4a93333e247dc8f1918063e624c9c19d12ba09e450a42c3858626c24c5cfd715050dfe1bf8ee292ff27ac2c489d48f9b3fac3db836312f641843a280ab01fa18ac3e649798952394a4b8c36d0d75207e37f881f0db22fea2a7c5510a9e2c824b1c5430c860c4210fc21f22b91b2636a909a876f0edc364811f097e21cc553495d84f6256e1418a0e926309ec52a439586da0c940b68395051624c46b78d730a3d1aee19286bb0b3e50443958725051e49aa4accabb0f5229ca4abc4a31565))) (q (q (ReplayFast.packedGroup 6 0x5440a481c50e3a07b42c785f105c6044c0e841cb83da17c40e586471cc5072e0e5924f1e09072e10589c91e3d07160c0800f032743145098a151446289c3d18a2482a324d48bc833d051a05420c0c569001e00b40c083930ad203e20c6d3d1085e285a0c0c28b0ad2003c01681ab0eda045c3999197031e45e43628d330c9a01647e04153851642d402088da821f043c72f91d72765043e817810f23ae44dc6708495040e269a087c10f19d20e920a8c93502a645e49c180772299049e72f83a5021e40bc67441139a660542087c569022612dc0c940a3a18a028c2b740f98ed20e9a072ca79129a29ca028d3c30c2901060b88850805b0dbc82e401995160ec4546400f832e003c18b8051033a15a4016815d008200640288297001e0a2c0ce802d00820c5c0a190e11ba2219437f90b502ba078c477816d0e1e22fc38880e501220ff47b48f991e323ee476585db039d03960218f691e323ee4106899880830a2c18b815d028643840f188ef0ad21db407282c70082491c093914a81cb05741458317028643840f188ef0ad21a1c8b482a9024e03941658263008616d41fb84b702264cf2016c00f05160c5c0a190b500a200b46e881a702c6043c08d88db032a17741118525015202ac07c878c805b003c1458317028643840f188ef00a206742b4876d0302058c43286f322d2047c08d859303a23da473c8ef11f8e3c6401683fd07be1f4a0c0c1450d4a049a007c00f00a205440ce8051039505463258569074612d402c8faa80330b1c924876f0e55003e00c800f08c60c940a8815d058e01040c0415180a200640ce800f08c60c942b4815103023444163810f0ede22dc14a418183a2475c41a872682a3006400783250236268c1cb81632726450209dcc3d0f52317a007c19d00a2006419285690276069c0a8800f0d7207442b782af03021dbc7b48f19041a07cc7dc889d1e8d06060e881c50e364f12007c11b0016003c0068569003204ec0a8819d034e0144192856f10923f7c0c0818d2726001402083f512da072c7b48f991de23c6410684f51f723b3c7e441cb8ad21dba0c0c11b00320c941cb818100820ecc70241818ad2006409d81510ade21247ef800b034e0c940c08f6912da39e410d821703da17c47dc41818ad2006409d832502a215bc0d3871b10923f7c9e2896c82770c941cb814501a6049c08d80e502c61b8c5e980430a3614ac1cc41279cb2072a07cc99f109500be3d489da80330064028819d005e04ec0a886f7034e15a43b6825b0ade3f1c7e488491fbe085434c86d5159d00be07c801900a206742b4876d088a0e5c0c084ef028a034c72c81cb0236049c0b0802f03fa24da017c1451cb2072c028811b09de06742b4876d088a06041fe83cf03fa15a43b68fc71d963bc473c8f8900ae16fc269802e81f3006407c813b8276047c41f887309d2148c493819502b236da07cc051033a15a43b680f9034e1bdc0a8857110923f7c10a8fc90daa1b643698ace842b2b343d48a7881f3014400c819d0ad21db42228397030213bc0a280d31cb2072c08d812702c203e40fececb1de239e47e380f300ae04dc3d69031077a3e240fcc92710b903e607c8572824f046c0b180e505660b1a07cc84b1fd621247ef8a1b076e288c9398a12803301440ce85690eda006424c80f90276047c361812703fa24dc24089370ad21db40fc41fd879646d484a852327de4bc40ab808f032903e600c84990d2a01440ce8619270a03e40d3815104b615bc10a884b0d620eec3db862b08e61904055895a81f312641cb816d0aca05140698e590396046c26a82ab056a11c4285850925ce0b2c29684c5079e08942e6846e803301440ce85690eda0e5c0b681fd0d861abc09381a70dee054427580f902b2058415582b9056a447c17682e3226e17bc00c849481f3067402881fd0d8603e20fccf69139a07e47dc8cc11e8d03e62b4876d01f113ae157857081f303e47b489cd03f23ee489b8f46824f04ec09381ca89ab0394165847683fb01440ce85690eda03e40fe848182c20ae442e41fda70a3da40fe81f9040a3ee47a38f190b9644da072c08f02c5014639b837100a20a2c0a18317216a32b4870822303c6236c4b0405180a2067435a846301ca0e8c0d3854d0ae221244258fdf0f6e25b4141822c81cb014435a832506e20e5c05c922511860a3448580e301ca177446d82c700824e4a231c3250aca051472c819502364a3c16342d38f52204453c42af90923f7c4b6425b956e29cc97b8aba842b1e3425e84d48327064c72d82151ead08b63f48a808327084c1088e6a83232dac5b48ae312362dd207cc573014721247ef8a2300fb289c9338a1280a3028c0ce85690ee201440b084eb033a15a43b883710e6e0e5c0b6854301721d543a986ad05560ae41a8807d04b603e47d288e9214d050613e8a3a81f312642b4877111d2025650d8a1511ba289a03ec569090227cc1718d09214e3782028c19d0146069c2a686f70ad21dc402883a3096a033c7d78e8d0ae221247ef81a715ca25b413f881e80a3067405185690ee221141b88737072e05b42a180b90eaa1d4c31b86ad05da025424c8113214e01f407180e50326236c07c846308be05041a886a9055e01420a0c34504b647dc38e407d872e120448581a1044601f40a08625121a064204ac19d0ad2) (ReplayFast.packedGroup 6 0x4a7208dc38d0d91042605181090f3a2c02089c3e30a0d04262a9807d0ade21244258fe50f6e006419286b501fe04249728fd31faa035409580fd11fe211c19e826b04ca17dc6f68162821301f400c80ff0aa615bc42480a3021228b47f28ca9034d042603e80190aa615bc42480a30212300443e8bfe8213209c3b189a1019e146c28c8e9110f61a3c60440a38146003c4e882810032028c03e80ff001e044c5a689a102122d3a089c00f022604244fe411393422d641c389fa821312a43cc40ff864a0dc439b8153075d028e14080a313da03e643e89e081cb04ac02540a380fa028c00c8553114e2a144d08a9c81732b0c39340a380fa00642a9856f10961edc9fa93e912fa02c407f85530ade21247f2824f0146268454788c7020d028e55388d1020d01f603e80a3001e27c2056c553147e4bd41c692991465028e03e89d5014601f4056838106c61cbc2a981690ade4b949ca884b00ba1edc198838f02f102b605183630aa601f42b7884b0f6e3fac0bb900301fa1a544588a2f0d9e20bc51640a3947a01f600780a300fa028c0078a088147154c2b7884b1fd625fc05185530ade212c3db88491fca093c9fa93e901622ae447580ff020e2b3a051c553044101f628289fe80af1414541402d8dda29d200cc02d0032015c08f92050d824ebc9c64057803200b400780570e6e0dc405180ac80af00b400c873706e2028c007824f00ae03942a9856f10961edc03e8ab713d2239c51d8a7927d24fd41c280ff02064e546a4885910fa2b3203ec73706e2028c03e89db25ee27b203ec73706e2028c2a9856f109a1e0407c884b0f6e21247ef8fe5064225f49f493f501fa02c408492f700fa2a9c05c9415248e3582084c24f14e6230407f8a7d020f21f4904885917cd03e651692f7147d03963bd8a0a80af00b400c873706e2028c007824f0226015c27780e5281a03e4545827d144503e627785530ade21543c3824f01f24bdc48d8a8e81f329b453988c103a5039651789d5146a28ec45881d280af154c2b788491fca069c02b8ca914da09f450940ad822e08ac0b0912d067a0d1408d4057834e015c3c68849015a3f946548bf8815b212442a8fe50f0e32a40c8830f14d9028e1458317024d0066051802d001e02b408b81a3151a27e451780190aa615bc0b0884b10ea347a056c0a3005a003c14b80e50996047c08385530ade212c3db814106ca0c848f9828b01f223ac51e89eb14f6256c9f48385015a02c49ca8d49025a0eb408440f9852e047c1b2832123e60a2c2a9856f10963fac26580f913aa28b44588385091105062a9856f10963fac3db84cb052e277454688c7045a46042448695070a1f3418b8a6c820f28244e889f113f2223c19089fd020e212c9f9856e820f3fac3e68695020d0396051802d001e00641b28321072205442a986410ade212c42a87b701ca28f49f480fd23e60d14145814114f503962a986410f6e256c0558feb02d21cbc1b187d520c22f8c143828b01fa18ac0e78173101a08bc2de87f908e60e1424c80e482e728d49388a3a82a3003c3bf401983d6006207cc0f927ed05061c28d4901aa3812093c15323e5041e8c093f715a5028e083802d001e01dc0518cd502c2181c266828b067a046e70290b72195028e2a98d7d024e028c5128a2312e62872083c39b001e41d207cc6951a3d028e187814080ef0e6c08940578a9a015c9d581070ade21247f2938880af153403b80a2805b00b4190831700ae29b454792f71515015e007802d062e015c08d82fb03aa03e40a893e125ee05020a8c5530ade06d4424835504722de207cc0f90aa6090c5b4411b823600b202bc02d0642003c02b8159062e0bec0d386f702a24eac03b810702e63a644368c5682e730ec161858682a315a445d4137870a4e6a083c0f907024e6a07cc27d145901de03b8b971752094c5d340778a9a0e049ca81b5026a01da051cb2b164e2ca41be824280af0a5c01683210ad2003c0d5815109961db4051817302be056418b82fb049e39e47658ef100ae03cc08387a50cd21eac07c813703f22dfa09bc6f7034e3f2409a84f51f3240bc44f8f4681f315a43b68ef101f204da0a8c02d06420bec08d85530032049e2a983811afa06d208dc3210227003c9d540f98a9a4eac07c856e821f04d417f40f98a9a21247f28ca914da0e0411f8a7a814700b4190800f062e064a03bc35516d100d681781ed0be210c2016c00f0ad200b401a811703560e441d38569001e00d407c8737005a054c0aa80a300ee043c72f8617096218442c986bf0b8a1bd423893e6821f40bc0c081e50a1611dc87992eb0a320a3c68040778ad2003c01a811701f21cdc016815302aa046c05181a70ad2043c0d54035814603e42b48163006a068c11585470ee2181c188871d0516326c03b81ca806b15a4007802d03560e441d38569001e06ac0b1800f0ad200b407c80a3006a05440a481272392243444181c4806b0e4439b828b216a237c8dd8315031e1ab472f80351385028e07c87370ad2003c016811302a6028a089c0f9001e028c0b18569005a0a2c85a91bb029644b4493822b03560c540c683fb03c617e43f840f98ad2003c0168113072203e20e7c92713560b1a0e2c39126ca03a48bc81d1044616cc70c83a4830340bc4db81ec822706042b4800f005a06ac3b6811702c6)) (q (ReplayFast.packedGroup 6 0x27d209bc28d14d6282c402813714f903e60d1820b01f204f41bb8197043e073c05585690ee206ec9698a07155e2a8c315870c827b2b34547813d041503e62b4877102da03e4105416d8ad21dc447d829725a61734365868b051a2b345478057041605b40da41bb91ee27e454084a9037504f60cb8353027a282a07cc8fb25a6173414b86cb0d164bcc3c688491fca3f7c02b828d02da087407c839305230b4c11f428d93261ada143c9eb266202f213bc143173909ce2b4897484db1b24565425b8436069c2a68983163d094639e8582849f2aec4f68243902a4a120f7ce9906e6073c08c8a6d063e04144e080e300da1e3446788488393298455b8abb11ee2a12086ca7d021a07ba0a9ca7b133a29ba020c36d062e01040a9828b237642d40e4423fa71227e211ec27b13ad08e61418a24846b2a343708a84845f2c546278057250a2054216422b8506288a112c84b0f6e08620dac54d06160d4c0da838104430a0c4f7421f922e015a09ec3810279086e009805684331754542421784e22a2a10aca7904e229ea105c42d00ad081e5048271140d07f60ce89f483f317c417a41eba2821df20f2c31f0a3e1ca20eacacd05b629f20e9c36114a9073e2a093688397144c24741c5a5520bec08341bf80ae0dd484586b306ae059c424884b10aa1edc3c38fd5073a03f414e8299054206fc10c823d1aa21fca0dfc3750d66177c27441b7a02e224a0cac35b1096331442a401980321ffa0a3c551028d064e18b827683230d642a9832b12d21e82034c06909c90516305814482a70c5c0a9418f872645f207cc37301f102b629280ac831b05bc452416d82da1b720c0c0bf043d05fe39b856a81f305ac31440ad8a3a0c02038c55b0bc9015e02b8071015a27c2058d27d090501c60bf8071016209fc5134071830201c40bf81a301f1060603881a313d905fe02b827f13dd031e06386348213212c0844175837e0c34782417394ce500c535415b95c2195456f41519e6a3e048a38ede828f4cdc78a41458dd2056a0a0d2a91101041e2a88106827b1534459412d94021b845044071825a01c4517412d846a01c6096828100ae27c42a98070825b0a0402b89f10702003c515880f10aa1e1c1ce810f86122832038c0710ae104262a9856e820f0e0c0da4105827a0a4207fcb0d25822c2a072c31f1b0902c62a9856f0b4621247f2920910961edc1af93e927ea02c40798fe502d21cc41c681b1020d038e18f814702c501a60b8806881a70bf40874075863e4db41c98955004901a629e8535087e139202bc19d01a6041402b81a7032e01d4007805f0aca051488486d101ca038c491825107064f8c4498fdf1fd61d14034849b146229744ef816704be4c7c46b40e381a6041402b81a7032e01d42b2814522121b440728e5309b22a0203ac1050a7e015c0d384bf0aca051428391090bf21b440cb80d301ca1544007810900ea444c88580e306f60e5c97582510eb6139c40780ff06d2224a03ac565028a44240b684bf0a0e14fc39b90810bf21b8c03a80a50886140c2d086710dea0a440124109897e4c141d18b8f0281034e0ce810500ae069c069924a81c70514889837b16dd034e25f8565028a141c1cb80d30dc601d4071812c81cb06740724095951a033453d4057832e067402b83a30a9a15c442587b7045a0a0c04a4057832e015a05ec9ed13b2277447b89e880af067402b80e502122a2c05e8a8282130e0c47886c9155d03960938a8e80af06749258569020a1534084819d0282050c148831f02a203940ca852302ea015c51788f11465015e1af82811506015c7eb8a8d02e6212a0bac00f12ae2a3c4278ab3147e15c4282884b159e05ce3db86b302ee03f443941518a7a0034005811d07ae13940b1852b007a023c1cc414194fa29c44788a6c817b1b5405e4109833a04242a681410ae2255c066898a8283212442a8fdf0f0e1ea42ca8a8e8213003c08483870dbe028c5b7412d8a0646d2082c1970209049632c8124820b04b4082819d150904b60828281146904160728105025a4a143db884b033a262a096c19d001e296a082c0e5020a049e51f812384fa289a082c55102464a1408287b70fc2212c18490a70ae1048e0078281145504862ca8a7c8213003c53540ff93aa09cc4eb40e5833a502c4ee40cd8f521ef42ca40c3a07e220205ec4a30cb21bea051c4a314bd01c62518a32801f0a5c007807080331edc7f2872f02d206240d884fa801f003c0db801880ef2d4c5b187a916c1003e00780a300ed01f614089f0801f028c03e800f034627e2051c0a3050201f400c80a3018602f408481a68187045c1b7816b05160e4c2db88de817b028c140807d0032045c0908e59064a154c1b78a3f047221242b880bd0745028e03e8569001e006406683250186069c07281a30f1a21244258fe51fd632a405192a91361039603e81a7034630041c6909b1d324e5436880e517e9030e07f80191cb215a4007807d019a0c9408b836f0246049c05ecd330a8a45e40bf833d068a02f40618a1f216e058a093c55302e9048e0d1807c81ff03fc03e40cd864a045c2a3822b0d6a09b447f940f108e0cf414785d10986049c09180cd0341049e2b3834682130e049ca8135145903fe0d18a2e8147162462c407d8212003c0518b390146042403e8019001e03fc59a83871406) (q (ReplayFast.packedGroup 6 0xa40fe408380e601dc2a8856f10923f7c10587a900ae00a452c80a3010603e453440838aa215bc4248fdf00520a340418a6911524f8c93c82fb0211020e42587b7021901de014809913b101ce0148a6a805f23c4538402980e600a414680570416004c10e802f0f1a21247ef8083010e0e44023933700ed021e105802f0f1a21247ef80830f52212c043825f115229b2043c20b012a020e017820b0f1a21247ef8fe500ae004c0418047188232a403b408384161e3442a8787022900be041820b0a9a02642b788491fbe00ba041c20b0a9a0264587856f109221547f28787195216545704047851a10b41b389810f1900a6014828d072601cc0418057041608741b3819d008e1e344259017159e051c5044047851a015c0ce820b0a9a0d9c10e831b020a0e4c04c80b901760d7404382710ade18ac42487eb048a3f7c954804715ba106c32887591df21b4456c80bf00e902ee04c89ea81730a3402b831b0f72082c2a6821d020a0e4c04c8b2506ba09c42b78b2310963fac12d8745200618ac34a87eb0a5202fc03a80250e2a42dc9e28af4805302e4039802904161e3442580bb063e03fc54682d5115103fe2b4825f023102ee05d838311ee065456540bb842e2a32014c0b900e6026401489dd020e0c244e940b980e603fc105878d109615a4567825f04e22b3418f811880e701cc05c80bb051a0e4402b820b043a1e340a388491fbe1ea40ce89f68177020c03980b900ae0dd410585510a7e02642b7884910963f7c3db87a913b629b4a0083831152134416980fd05f61b4435993312116139c3938639037e130456140b9851a0e4c039808300ae082c1ba821d022e1e34424884b1fbe1edc4d680ab01724d443f5819d028e0d2c30489b303c62e7c3288843140d02e602b828d04161e3442587b704e6500407e8849043a0dd41c9853f0ad202ec359908b063e1154274863909ce147c2608727136602e42f888b5130a12e482c8277254e07d44f740bb84161e344248fdf017623dc11540bb84162a2c36a80ba822f020c1058073022e4d440ce809913d2046c4e841178416015c039873d0106026414689dd017a0a1c1c184d1063e4a74084c6d10ca20422039c08300e6082c3c688550f0e04549a881d5033a282a08ac121151d01ce146839301fe015c1058375043a1e3442587b7135a02ac03987eb033a0d2c0bd8609065e068207fc09913d9020e1468083022a045c2a8856f1092212c42a8fdf0f6e1e1c07f835b041626b494287a9015604ec02b808704be18ac01087eb186903fe04c8083022e15442b7884b1fd621247ef811501fe1ea410541158106045c2a8856f10961edc08a928506b604dc0968383020e06541848bcc826f0a3402b821d0aa215bc425839306ce051c80b819d16bd04b604c8083022e15442b7884b0f6e04549428feb18a2097c7ff822f063e15a408cc76f1ed1045608b8083041604641a981070612045208cc0990aa215bc424828d02322c4c18d92a9033a2b6a08cc099051a195458b831b255206740ad4117810602642c140838106015c07cc28d043a48e2071c09920e9020e10d80e3034e15342b7884b0f6e03e404183530706041c1848115048606545e6411581322bbc3708af281070a3407180990436069c2a6856f10961edc07c8057043a21247ef87a91fd604341c8808306ce03fc99b901700ef067403b410d81320862041c7b701f2026404140f9813209443e840e381c615442b788491fbe03e41a9838309a2041c94e86d105f6194410587a9013204344ac824313b504361468109831e078c1c9805712aa0dd410e8521131a26cc1248863048903e604c80e30aa215bc42587b701f208641b5828d072225941468057043a15442b7884907224cdc0ce877a81f3038c07c809901c615442b7884b0f6e2124041c28d06360674954808281f302642a882250add038e04c824f041503364788a5e8177403c541409981f205ac14680570416065c0d18099019a038c1c180bb13ea35d42d289f70dbe13845b740bb8416033474c828d02d6015c0cb81a30132038c05d81091fd604346ba85a502a504360c88a6881c7296c4fc85a501a73a6453640cd851a015c0d180990416065c0b58a6b141635d42d2810c8177015c0d18099032e26fc53589f510fa297a04cc0d30132065c1058115019a045c05d89f7032e082c08a809901a6045c10f80bb019a04247f581528177015c1b981cf017604642a0828d043a038a08bc20b025a082c066838306a60a3408b86e114e60c7c0dc83091439045e1a98a250612041a08ac0d30132015c0cb820b046a07bc4fc40d38132082c2a6828d00ae065c10e8373159e282c1ae86e1157615040d18119039e2a3c05d80d314fa038e1c98105022a42dc0714099834601cc04c819700e6045c47889fe822f015c14688c5041601cc06683530a9a0e8c2b88849038a21f453840998346065c04c40f981f204f40d1819702d6045c2b4876d0416153402b856f1092384c0b64117851a015c0cb821d06e6082c0b58a6b159e2a3c09b811705460d240158cee827b068c07c828d00ae065c105820706e604f41c68e99042a0e4c0b98541039e041405d811503c237620b9c29703921b8413640f981f2068c1bb873702d60a3402b820b043a065c09b816d10921e420b6c28d1fca3f7c14887fb02e6) (ReplayFast.packedGroup 6 0x27e207bc12501ed078e3a58a0683473db433b8f56833b12c497641978d5633420bcc1fd0147028c21980b082eb02c430b80a282b7129c05841538cfe19d47ad41478a7601ca016c02d0b2d050e1f280b0828310c40f180b0827b4f440584073801e01ca09dc53d06c61edc7f5886102f22f8c295894e816304b434b80b0826f158425f82371122137a058c0b1027504b60d4800e824312fc877411b9f8e3ee43808fc88233157c1c68fe51fbe48243ad940302561b444a881a6822f0e4c0138d3f008102c60d48a7e812f146c5eb40598ac21132022c3dd1e260f6a017ca6d150a2a344ee850f14b500a633585d310de41dc21e83dc80270d9c95e91ad0b8a07d2007c1a30026051c0a0813d001e054a009c01309de025c0228147027a050408c812102b6045c09681370162065c0174013834e025c0228147027a0504090811b026e04b40a980291952050c3e188450f6e3fac01791810d2a2f8c315897b015601640ce87eb002504b604b80451201046e0d38097008a051c09e81410232048414b82db02a6086c017869b1ffe22047f2831b0232046c84980130f7205d4096421b828204640a3813d05b6054c04b8045032f0dac4f24045808a025e0a381aa808b04840a08147032e054c0ce8013008a04dc10d81a7027a04dc08b876906364aa43da9285028612fc4698096808b0674009819702a6011404bc12d04fe025a10dc13d0232045ca0186d5012e225418686050e15067613c8096832f051c09e8141059a003e08c8117001e1f9c44a878111c6025a0bac229026e025c186925f02e9051e0ce8072828301cc0ce8141028e04f40cb81ab027a045c1c68141028e0484009839112ce05ec01741978f8e046a0a0c13d0242056c08b81ab0282004c10f802f177e086a0a0c1ab022e04f4090839102822684191802f025a0d8c4038765110242240a9414183560c9c08b813d0242065c994802f02824a8c318812c832f06ac08b8153024204dc1ad8391064e04f40cb87b9267e04b408d836b0cb20e240174197826e0d6c1c88763211200bc44092a3032e04b210fc30501ad086e13a812c84330ccc13540a7814e0d42109c22325fa02a4132901b203a0f9a0fad137173d078e9d181e303ea399a04cc09904262f6210bce2f17cd084e39e809917961a7c5c9414182822f8a104c209040a084c78d42099ed608247814215928a013639a804d282d082e1ec93a10d79081e31e891e83ff010c87841d58ef20f6c021816282f70d8c0ea817a816709ec05940d78cb64b64646918501ae224a0bdc55f0e6218bc1b188cd02f507f630888a10c2d037633680dd1ee219e47b640dd8cda03743398f6a81bb19bc33640c7818e03745c1865b1791037606e8659170d07e6311847483eb101473741ef9e1e4fac9aa8e4c83c710444d441e18a7622ba0eac55f26e1073e317893d1075072e18b921283934adc1ed866b118506ee18781ba838b11ec0aa8468837f12f441c407f8ec201fa0ddc3831b2906e618f87c108aa166437581f903c906de36f81068187030c403417b82ce18bc0bd41b5895a03e20d0c55d05fd065e0178807032d0166315812d00b218c4017836b1185065e0d18120832b3ce476d84f51e99064682689b4831f2eac5c58ba7265e2ba202cc059122a051c319812c831b0d2401582c082f70d8c41d88571af222040188fe50362061c0ff818882e709bc86e86770cfe3f2a0b6cef703f639020b5d0610f7e223441d40f1884a010c1ef400f801e03c20adc00f11c1054e0078a76828f003c5504143801e2ad209ec00f140904ee0078c48826f003c532412d801e28e2090c00f13cd046e0078aac8233003c5624117801e2b2208ac38d0abe08cc44987c30fce061c3688876821b271477f4109813a4c92083c5550ebe225444b8b190f06072c27b41019f8642b47e440ff9156142207cc53b0ec21602071c7390e760bb205bc06f07f1025e0078a2081170d6439788791e4a095404587fd0ffe18b431787b720c2040414d87f3012e02dc3cb827b0ee900661c0835710f20bfc00c87fc819b0c3c3ff887881770f2c66b874709c502e63b9869510a625ac7db40a3925e028c7cd840d1f01028e20893d8813302645e6869b1721026634c869d172902561c981e1229a42d203bc1a500ed021e2ac81690e5e219a03bc1a300e7003c544800f0506288202bc831119100be0078ac68053003c5028ac504a629da010c5570e11004e528800f804201dc014820b001e0db41468013005e06dc3d440138052003c146808700ee08740098057072e01cc105809913b61b7c2684021810e025403b8383041600bc3d486df11362dbc3c380210606429a017c077010e00a4007828d043a004c02b839700e600ba04ac08700ee00a4007828d043a004c02b839700e6082c32980990ad227ac4ed89630dbe25e44ef408780ee00a4007828d043a004c02b839700e6082c2a6865314da4bd43d44077809201da041c303144d01de014800f051a194c547407386da0e546568143062e23bc8b3901280af00a4007828d0ca6038a023c737031a0102014c0870052015c02380768053021c0418073041600a4534935114ce1b241c681fc810f01cc01480cd14b5020e03b8083010e011c02b40878052028c03b808300e61544014896f14b5020e039828d00ae08740418391028e))))) (q (q (q (ReplayFast.packedGroup 6 0x142c437813c81bf193c29d92f3244e158482480df0a1224e426288a32065037e82782cb0a760b8417c848b066e0dd480d8312815b02bc11d814b02c606940d4918f01be04f405190490af60bd437786f1209e04a415e82bf2026239419f83410686420405687f5207216440c4824b2495037e06f814d08fe142a0a6c5c70bde183a06fc56101be412482982f5025240d41fb40df8b8e142c28386ef07ee146c09f40af815e052c2b0816108a6141c295850b0de21bbc6ed81a5054608ec06f8207075604fc2e98bd3204d037e0a58561054612cc2c040af829605842298ddb0476193c0a5831708a6142c377805111b215842c0823b096602bc1039034815f052c2b085070a5e14ac28586ef062e05740c68ddb034a0a2c81c82b926ea17341b68bd31b0101c618b815d11be0b1c1998f21106d01861b18c9d111221ac412888110523f7c317872f02ce10dc95f849d0cb2156c0e7900f00e2366c0e692ab0fee1a0424780af04da13c403080df22a20a42091c7bb147d04561c6817a81d703ac0968a8081d70a0c50c4019803203ac5358309144d03ae1cd8281147e289c0a680ea80330d641ce825500321ffc34f8a6b06320db4093401980e62aec0b38359073a1ffc11981a7024e08a40cf8a0b0ab2022c00c40cd80e6045403981a513da2b3c0c18a7d019a048a0c1c38106b201cc58889330ffe08cc55d40cd80e606944f682ef14d60db418b828b0faa033451341238dfe048c02b4115833e282a02bc0731476015c0d3812d145e06944ea82ff022a28d451f835513e21a842d38a2d1456060c13d8a2883070d544f8855f14ea283436881ba822b28ec02b81a7025a28bc51f8115030a28ac99987fd1fbe202a08ac057034e01cc51e81a5033e27544f88115147d02ee05d933280af015c0968a2e80af28ec0398353030628f41aa89f10ab206944ea805700320c3c506418386a628ac51d8183145a28fc3988557258a224c1aa89f102d216c451a84bd037e41943f1848714650d560cf8072830728ec51f92c511361e1c0c1891b13a9060e1aa818313e10d5651d8073106606944ea4353947623dc51f4351941a02d44e940118022283a197cf89065e39e2112c64f1f2d029e053822481d703ac547434b850609e21a3c53922d90d161678ef0867739e432f832f84de3e62081c5e702050cae7bd8e6904de3e32193d08125010c8e545827b14a50c8649584db062b163c188c301002a413a124c18b0491097e6f1825f1bf90c363b092de860b41249409183249a4032053c0a70a690c062c883d508850bfe1ab835513a90bf67dc825f1f490b8e171851b0a6e15040ea81aa85c741f416dcf891f4a0a1c73c41d58dc6442a028c51b02961464283904900e614dc28d814b0a3214242bd8539062e075416d80a30dda236414588370666014216dc07302960a8a16bc30305fd0b560a0857f1cf23e6413a8fb885a74f3463e42c382c2028a160c61b13110ae683b8c66856b1cfc7d142ab9d523a4c27a8e9e844f087491c864323bd06dea0b93db0dad06260508188833712f43e5418988ba110a0c1c19b00e504d62b08226824b025c2a44103920a0b5c89840bb82321ff204dc55d097a04d40a18949030502360a181b6810f3b747a984f51ecd015e2ac838102d20d64397927100ae021c25e88811116040c1558fe503621e14651818912f6026c1d6844723dd015e02b927480d30f2c39b80bb00d2138c21e808d1249022615a80730ac627e40448a8d151e2a0c95f88930572049454285190a462182044c2b900e6049454280890ac2069c5418a8f0ac627e43b0865905b2244c53642b980e615840d38a8f15161b542b189f9071a05a4541854b0cb24a5c44a8b1905822a1425e84f7076a0ae2157c143051a0aba160c07315062a3c32c8561034e2a2c36a80890a4a14642918101057215d43b580bb05190ae62b082b881130b045408125150a01cc5418a8f0cb212741618fc320360b4c95c808925bd0b4e546913d0ad90b0e2ba87611f3e2a3480d913d0f350b060398a8315022a3c2b081a715161b5432c849d057304042ba8f9f215a3e8a092c0730ac627e45478a83125a01cc2b189f905720e2c5478be7024a04ac2b081a71506196416c8a6d063e15dc2bc807713ba12f439881690a961edc3f19285042e11f452d83c911ca0fec7c842b980e62a0c547856313f21f2444c92be824b01cc2b18124842f0e34243848509ea085a15ac07713b90abe1c686d50cb2041a155c88707850a26144892882df05c40b780048553010c02242a38a3611c49318548853728540e08a26853314dc2c24279942a09e4522429787fa0f1a14ac3fd07890a461fe83e88163103c058428d894202c2143c40d016109de20580b084eb10240584273880e02c2138c405016109be20180b084db1004058426587fe02c212fc4110161090e30180b08347090c7c9415382a6068a0dfc383037d02b629980ac832f14fc0cb418d86760632078c5c901e1096e615807284a7155c45c417f8c8605fa128c0e30d19074e0e98a08849f125c28884928493442425f83f0827f40cc47c874e80f312fc03c9109027e01a20f6c31f03d909163728ac084873b9c27a8fb6846b12b4039422f941a0a0450a42258c4e14d210dca1b0cb2289a0fec5fd00f623f20facd5513b104965418a8f107a) (ReplayFast.packedGroup 6 0x3f941b181670e5e0e040d88a2700bf00c443f4051a8122772017c4bf05c9000611980010392079c0178741005e009c000816101460504057845f026a4adc005904f005e05840518027000202bc2e78141046607a4262808108da17f40d4402f846600040e481e702b2057c0b082fb06aa04b403b91b7043205fc051814102ea117c2e7846d079e0fb407d80e3004a05c40f484c505da18ec31080a901da1dac028832503da00bc02f8583063a01f20bfc159046600040e481e70e42006a0bac14101461cdc1198219079e0fb410390df093d006e2e28902800305640af82fb06aa04b403b8233000203e4145831f064a192c114802f001f0a0c0c489ee800305640af816106aa04b403b800f041608cc0a381e70e9a1d1c13781750432173c1f092290e6e18ac000817f0c921874310936501d6015c925826b05ba4e7c15387bb13a227a44f689dd0036276a0bfc62b0002173c1f0800d0466051c0f389b3098a05fa10cc4b123d1082e0b08159001e08cc0a381e70e9a057c3a3826f02ea028c0ce912082eb051c1058174801f0584119800f0c2e02bc05193a1024308bc090400f85be05640b0833f014605042e783ed01c6191430f800f043208bc14d83d31b66420210cc64b06da173c32286212141003e0b0833f0146173c3228621227a192c0af835524aa09bc1f09365001e0864850400f825a003c194433f85be448204fc0cf013e3f6a19dcfb31f3e09c47ca43378b8e05f4392431b86323dec7bc82711f010c6618c8f8d04da3e6a18cc26504ee3e4a039c20521fd01c60388072809b013403940e181c201ca05dc0bb00e50c5e4c8807286270d1c03941e183c201ca186d03500e50c0619d807285ff0c3403942a9855201ca17ccddb00e50496092807285df15240394299853201ca172d09700e504d609a8072836f06dc03941fd83fa01ca08cc11900e50b8e81b807285c3468c03942d58dae01ca165d2ad00e50afe2558072812f025c0394045808a01ca10ac21500e5016602c807280ff01fc03942bda57201ca0e2c1c500e50ae64158072836b06d403940f981f201ca156c65f00e50a8e48e8072853725440394237846e01ca145c6f900e509fe3ca807284fb1cd4039426fa82e01ca12fd10f00e50956791807284974abc039423da1d601ca11dd03d00e508ce2b08072845f14dc03942118ac601ca0ffc76100e507e63b3807283cf160403941e38afe01ca0eac57d00e5073e2bd8072839b15e403941cb8aee01ca0e4c53900e506ee039857f01c106ae03985f70a7216ac0fc82ec835306a433b867f1f6506a674581a91e7a3e9c32b8e6a835319d47cf419180e614e42f5819081a7034c54740b581d6015c1a8827d016a27720d2c0eb155e27a456580611599067e03791a4831b056c075413d885e04f20bdc21d252a401a0a6c2d500e504a64e58072823723a406fc721003d02963908e4b03ce08440fd826f1e4d0266005907880e3029404e903c809b131c2a4400f809a003c0d485970ed5014618d831f0ed5003e026800f0edd013607780f71f8500567f8823d13b9004603980110afe0142008c07100e60144008823b029625446ed804d0e6a1bc482480df209e265c00a809908b2009c09a40998e6a505c0268561004e05ea038c05100220e7c11d814b00e602640b0807108a6142c37884b31f8e0534164409980a2052c0948099031a0b5419d80ad83fe4efa04cc129033e0144008823b02960c5c0d281ab01c20b547918911015a45bc827820f23524d943788099201a046c0f18eae83574154285833b0b923c320d2c2e51b1906368248491209d04a60288077002208ec0a5818d02be04a430b80e105aa3c8c8248918831b0144008823b0396185c00580ad01c1053610391a881c339e432f80b11f7102b67918911277e46a416a9049041e02647e34051829602b409680730ac2069411b8059024a160437892630a72014482782e3001604a402280a2815b08ec05680e10c2e0502070c07302c2052c056850b0de200441cf823b033e0a8c0d4814d00da3c84048803d0ed603840c1c05704fe08ba0a6d001055a1dac3ab89b3209a09a492540ad829602b40b08452815b01cc0a59049015a0bd40a680a3063624e4008823b033e25440c1904f001607243b54189870205a451289d3011628420c1d0490b1e17d41ef83d926ca1dac8069005249502b682486f109fa0b2c827814d015905ee3bc83dd0602136a056c1d5015a06a403b80a30da2060c17d831702f6490c2c641839cbe0254391417b93de0a6c4e9414d8476185a056c077001e06aa008c14b0022009c03985610afe02b44a8928d0de2498c827800b242200a60518029015f097c64340ad802201cc2bf85610476052c056850b0a12412426282f5062e058436585d302e902b600880af0e9201cc2bf86f1242202b4931904f0146002c0e440ad802201cc05786f124221d243a3857f034a052c2a481410a5602b49db8137019632c209bc02301d502be0088073035208ec3b540ad80860722008c0730476052c2b080af015a14dc11b9109251a1bbc37889412092413c00580df02c6047c15681370d8e4d9c91d9235203605348708010829b24240084137a066081c25940df897e15840a591090a6e0c5c2d4815f026e0a62056c0af0476052c05683170636489c97990f901be)) (q (ReplayFast.packedGroup 6 0x13bc03b815d02ae029c0018001000e00ec04f80b500c6032421d866f22b23b147e0850b018216bc4af40c980c6178c0d784450046112c08493251d8a3a94049803901e609643bb87d903bd030601c80f322920a5204fc0070002000c04f80b59e8619bc7a2409f800e055c0b0809f1ec60b3c775409f82c2055c0008097059e19bc7b040978cde3ba202cd3bd059e0b44777403b800e000400180a702ba055c0b0835509de4004016827704ca00ec02c850b08260c6202cd159087500ee7d991591f2900b679d8f9f1d7e3b8c1bf8ea100c6178c079825926ae04e2003c1570466001c8ac85eb0a16049404f871508ed001e000800703aa3e947e086791f71001e01681570002000c0b0803b000e0bd4834837f14f100ee01d85f30cc6407439d90d1132e420404f403b846614ac31193210a0d00b6001815702c211e4000800708920dfc50940078cfe19f47d84003814e05740ab816100ee04b403681d90022113c047816f000a000c003809f083e00bc119803b048a1bb401680f90e4e406c366403b9dae423c12e82610bee0b340178233012e079c02c8147203640e449d8f191f723da47e3803b0525025e000802f203a198c80d82130ed61cec886809706ea0a8a04fc01123b63c2c214400780da000c847825d04c217dc76b815d02ae07642278011000a05bc047802f02c201dc0f181cf0cca109c11a932b05de4074826901b042614b449d910d027e027c1648fc6800705740ab81d9089e0044002809302de0b34053816109de000c7638f631dd600e40798007083a142c7ca85fb00ca0302003c4ef00023e7c7dd85bb08960a5440487ab027201947ca841f02e5000e0ab81d90022000c20f841d000210ea001c15703b205742278011000a05bc166806d014e00bc0b08077025a13bc28582ef23b61b4470485fb05d60ba437784bb0a5a4bf400380031ea63ae403285e1013b03cc02ed1010521001e111809d00e239fc05a922f0e060b243278eec8007088c049806d000601740328e9f013a01c474480b5245e1c0c164822480070b340608ebd0bc20a4440988172062415c3d78139000e000c07a80c91d66170c8f68297088a032c76484d7221a20b42e6868505823b12065ceb30d2a0a7c16381c70452033c0fa8e7c81931a4c21481e31d95030601c80f302721eb43d787a70eee205c2ce858b035a0a4478488bf1f2d029e0ab816102ba13bc7a78edf1d7603cc06480cb03b200440608f79014e01947c281390bc21ebc40b82908197055c0b08f4f0192057475d8edf01e613bc79a806302721ec43ee815122b23b7c8d78f7881933b7c16682cf03b23cd2060cdad02ba3aec0ab8edf02c23d3c6d584ef0182073c20e80112732017c8178f0721023cd40f9915b1f0d030605380011ef63e143378f82814f029c01e82ad00023dec7c180c1238a19e47c040c1800200f40ab80770a160bbc092810b0196024421487151e15029e05382ad1ef502a6100803e814f12640008473026d028606c8a82812f032406780a105c1005600a89311519017e29580fa80a309b47dc4029846608bc25f8237025a05740b2801b0f1e1052006c22f053202bc0068abc803708bc119801b00a205740aa811d22120be42fc805f004e185c05780292102028c188821480bf01440aa82f9046644242fc811d023e05740af801b046e08bc000807707da140c0b8805f0146076c1e880e321021dac22082a30cc60dd4075805701ba3b3424e87bb1eb227a202fc1710bf208bc90c827d0e5a1cdc06083c080a3006c25f826f05ca01441e9805f243209fc17c85ed02964baa02fc4bf05ca01441e9826f0ba608cc06883eb07da038c02f83bf1b6641dc2208025089e4baa02fc26f097e0b942e9805101a20fac07183d3003608bc11b8233000201dc14d8a1f02e241dc22080a107820bb4357868b00be457c0b9405f84663fbc05383792486091a028c4bf05ca09bc00d8233004e185c154829901a202bc006800b050a41da00dc4bf0466006c8db826f05ca009c30b83d700f203442fc91730051006e11b84bf045e08cc0ae8155023e0444884801b22860f2c034872d0145006e0aa82f9046644242fc815d0002009c30b80af014604d41ea843d05da40740b940018002006c3218051025a060a00dc001025a08cc0e481e700a21daa000c051046600040548097046d0006075862b025a017c00d80010c0202e45418437019b08cc54786590fda21a43404001825a006c05c805100023d6454540b981d6127454140978e8e192c290812080370144000862b00ee08cc0758097028e079c3a3801b13d227b44f0849d21b6241a00dc0510456025c028812d01d60a0402b83570466051c0f3874700be000403b80cd017244842f685ef003609fc0ad40b99eb202e424e86d115663b340e0415b8256052c15382570341033631f86390466051c0f3874d0e8e014400081851a7a0f840bc815d02ae0b14481828f1eb20bb40ce815a812f014409680eb00be01dc119876b034a025c066887b11020a0c4ce8a24824308cc09040fb8466498c0b240d185de055c0a040a98f9e03440a381e680bf04b41aa89f906aa0882028c23301f20d54096807700a208e454640518c5601446bc885717c622047f28fdf00fa27e44638a8f043e017a03ecfdf04f60a0c03e8a0b010348844ff407d9fbe) (q (ReplayFast.packedGroup 6 0x72411a80c5017e0f34230806f234a05ca037c23323d20fb407184a480a7032c4938099019201bc0f89005248600b4029812d064a1dac33d40cb813208d406482c300dd031e0e480c6819308d40e485ef082e172c17680c7887a3f4464d82e280df04b404c80c700de1064002835510ca067c1a5826900e203a2063c099046a028c0298e5e81730bb433381d0813302e49cc80988173031c0648005013302e40638098819341248c49390818f41248ac85ef0c26172c00f80c18e8223a205ccb7b005a41249e040b7825a0d2a05ac1ef137619fc0b6400988560022058c1c901c60fec1768017087a3b52007c35503fe095c140800e80bb109c2f6805d0c2502be0d389ef1426289c508821b051102a61648712814f0c9430b400d814600340a0406b83c60384a03832e807311cc170825f007217bca03920d00d5027e0f483e0813b0c3c8d840519f3201447c440958282055c0d182b504e23e6200dc12d0035022e045830f060629e2045ca8b060e29b201bc12d017203ac24e80298506286a012c12d007600a4012800500ee069c1aa828d156627fc54189e102d20e3474c827b14e2292c01982290572045c5588a5f14360c2404540338ea22a0a012c157000a069c15a80250bda17cc7cd8675067500960d382b502ba009401b809f006500de02180f1013a0f7a019c029034e0ad437e815d02c200941aa804307aa250c08282ed22ca00dc33383a9012a03ba012c02906aa069c15a8043256e11b42e7904d0066027c37e82ed014e04143108ea122ba009403693af0c261b9c19d8269018d029e1aa9000813f130434382d480670724333863b0d4e4cd2014c04300660b9c83c83dd05fe163c01480b7013b406c21d833a813306ec051409784660922049d383036d02160f18fc080d708cc122843d25ce05f41764045932a02142fc928100d6413c0058044810b072422c832680d70c843bc406786ae4672032cfa51cf209cc7cc4063826a1eca02fcfb91f1209dc7d2405d82fa185a02cce791f7202c47c4404d828e40ca003c0071ea500fe13d8a0e807700148c4400d801a0264829400d8076251c01384bf046608bc0578535062a0f74495800b001900ee83e83d900660f6c2c780850281005600481570072097c0c880150bda445200ac1c903ce08448b2862b007a3b44055812d00ee058417a81c903ce08cc0d3821104d200ec92582b90e4a1a5400a40398012000c01c403b856a0a3419189ff10da29c201cc009007a069c1aa8ed103224594134861702ae00dc0ff81f90e2a0ad415580770452074c14693810f16292c4f088d501ad00de03b8bd280130cac0048e6504ca399a011c06b126a0242004c32b04e60a1c7bc40079ebe09b47a7400582ba055c001802d05f2142c177804d0a5a14bc26280070046002401c8423000a000401d8f091e6e143475e81d91c120bac01b82cd23b6088c14993471f2d00ee4939229017e0c4a01cc009000e000c0ab802d0022076479b40098046001c0018157005a0be4078804302c205740048eb70072488c33582c71e823bd414e820d142100e60ab8003005a0be407880070012108c0008f431e8219e479d40098046055c001802d05de1314297852d0a160be4078804d008605840ae84ef037a01b40ec8e0905d6024401282cd23b6088c0499347058e00e47738ec31e2201940798008807300e47598ec9041a0a7c26e40398bb600e47698eed006e0a4a01cc0650139008e003800302ae00b417c80f102c2057427780231e563ae476e8f531ebe076407980650bb60b3402e4009a28a06b401b80088047001c0ab8161002207647954007800600b40ab816102ba001c0118f52805b010c03784190121008e021823309de008c048846b00de03c43358ee11d7a3e4c3eb8f96804710642868ee1091a3af2003c0030086055c0b0815d07c60be407880071dba3b9c10080230846000477186791dd1008e7738edd07c60be40968011244619ac1388231058e3b8c1dc81e30e55001e001815707c60be407885e900ce075c0ae84ef000e0b3c01182910022488c016803f015207cc788402d8db6284a011c2cf03ae205c40d87af0fbe04e40ee80f30db5001e001815707c60be407881611ebe001c21180011eaa19e47b0400781e23d7c1388f5503c63da2001c15702c2029c00381e30046017c01c800304da3bc4167803b1ebd000e01c816102ae000c011805f00b2001c03182cf1a4634840168ee080c700e40b081570006008c02f8059000e364c6c8802d1ea500e602f8023000e078c053815702c20574277841d009a001404980391dc20b3c7a94039835e019c2f4829110260d1475c8edd007203cc3bb405f800e078c0018f46805b073c0164023800e078c0018f47000e078c0ab80231de100b602f9080804706bc00381e3014e05740ab816106aa13bc031802d00223b2c079802302721ec43ee803b14e2400404b80d913ed025e74e91471d4500ee30b8413066e0a92016c063035e001c053815702c20574277841d084e0134002809300463ae475e8ec30bd20a4440c9146804700e44dc40078006029c0ab816102ba0d542778001000e00ec04b8f9d1e763afc771837f005a16ec03191650046030204bc03b000e000400180a702ae0574277809f016a025c7638eeb1f76018c2dd844b0181025e0ab8001012e) (ReplayFast.packedGroup 6 0x4ac11981a7039a072c00e8faf03fa19fc33e82691f7243f47df401f81120a0c1c6801f0f92226494c8a1a803f08cc0d386d1071a152c65d818701aa04ac0e681cb003a3e940fe867f0cfa09a47dc90fd1f810056006872a80270bdc4e8400d8026003400a81610281005600a81e302ae000a00ac00d00260532007c34b007e09e2006c00d00260bec007831f064a0fcc00a859b000e0d54057400fa312003600f81e30466003400f80270e2e07e40ff8077063e0c9403c8159048a001c007818e801b004c002800c803f00140098015046607240f380270006038427f84591c2214d200ac4b30019004e39081590005002e21b893e8007002c009800300760142001c00b22b20054009800b0006069c02e801d9f9200747cc40158026017c005915900263e940c681c9002a1fbc0f340138016004c012800523123e947cc82710c2e3ee2009c00b008605740b08013239601b400f81f7116a0adc003401f84aa41642eb9243000e0a3c35793a88027002c0e78005039605840ae80271de212cc22c84672312007c12a8f21099638447cc8ecb1ed23a447a3801301e600c442d8fc70fb20a84126401f80160014259918908b2073c0d381cb02c20574778802301e2132c0138e11003e004c7e34023804e38447cc8fb91e323b2c7b4801302860a747e3872b058e1c1c618401f9e321704765400b803e019416d800b05fa39e200fc0271de2007c02c8e111cf23ee413a8f9900463f24259845908ca119c82480851d223d1c10189050fb21f7482b87930386015478c8eab00c60952011ce7904ea3e6470880270089007e00f83e3065e008c0d3801d03163f22011c6170a160be438c80ac803f3e64a038ef10bde007c277802308263f22011cfc70c2e1bfc73c868320923d1c0fd8102803f171c309400ba0a6501c0058237277d007627a8ef0802f08cc15f40138d12174c29a90771179002664689f8800f004c0038017046a0d5400e84290012031c2e58ac302de00b434980b7110609a200ec35500ee001c00e8927016e04b419682270c560a0c54789f915062774546865911950076096834b000e00ac92189270326326c00b823506aa04b4009801d028200140d38173050619445368a8f05b227e200ec0070056490c49381930bae005c11a8355025a004c0e48283011229b454789f91506079c32c895f191a0b64095850b034d005e003802b0026005c159801d2486249c1aa907101da01040a6922324860d5408f82b30c2e029c487809302c5007601a8008802f001c009801d002e002418d80b71e4249941344017803a001c00992432446249c4a5801f2486249c1b69223025a1dac2cf8025067a050400b834a803f488c9218927039200ac09681e7046e145c0d38617012a1bdc0c9834a803b001c0158013003a175c02792432446249c22c811f06da078c0e580230172007c0b08f2102ae00e44cb90772575007e00f814c8073001479086bb0c2e17fa011c35524ca03bc0a68117000a05847908023034e46ac04381950402068a00fc617012e25c200ec007002602dc00f801d006b078c180401f802649940f18050803b3c8413440178b9641ec4d24007800e005c0b0801f00da17c48de801d0c2e184c88a833703c600e200ec017000e007c44e835500da46f4016808f046a17c4438839302ba007410e863b03020ea4135810b08a1007e00b8007025a0d2c00e821d003e08d42128355005a0644134402d80e23fa200fd26504d2099c1cb9000802f00b400b82bf025a0a0c0444017802600b4003801f001217240968017095e44dc1a5801d0e3e190c3b54017800e004c00f80090b92257c01683cf0252182c5618721007a02dc1a6801721fa06ac1318261003a01dc64080bf00ea07ac01a401d825a26ba00bc66705a6004c00485c901c6257c1a692010002073404f84c9003a005c03a84ec807b037c003402d800e004c00f80090b92185c30985f101be019200fc007002608d400f802d007a069c008814909da08d430b80a5065d00f60038235003e13bc035402d846a007c0c5850b046a01aa00fc2350b92184c2f8801f046a172430985f10181001e0098007005a0504233813c805b0584003803d0026271c0368091046a10a423684210cfa0822003c013005a05840038053021a08348c84053805a05840868f1103e63d02003c007002608d421483cd005a05840d5842102a6081478e4007802600b40b0805300da02440218073000d014e009802d02c2271a016c141046a0532009c0a300a617f403d802d0132004c03782350169028e04c807b079a00b4009806f00a608d40e482ed087a02d4058847480f70264009806f00a601ec2fe89c7046a0b0a03dc099002601bc11a80a3000a336a037c5ef082e08ec11e843d15864482009c099046a01bc0298013025a031415880b500f617f40f6818280df04b404c84170bde004c0298235039201bc1768fd10c2202a4058c00110c902a68ac811a80df18340c1401380a6026411a81c900de02c42f7863b05c23f4412f85330a622b0c17681e1015201ec576922f00261daa054c5c7062e07842e391590b5a02a2058c053016203160b0800510ca271a058c06f013208d4051406f805a014c04c8417039208d406280bf079a1184037886518e60f2c06483ef016221940e6820e819300b42368099082e)))) (q (q (ReplayFast.packedGroup 6 0x3c1aa8001006e00140ff80f904b612cc009804d0596173434a8011004a18e430581e5002e27b42808a6a802f00140ff82cb009a1734012860b0c720794315825b000203ac21b92210cb2156c13d8893112e226441187830f9223cc22b848f077602ac1f18145027a4eb4047817a802b0004075812313d9004e002837500230a0c42f400d800203ac50387c714a5001e00080eb13d21eec02b400586aa01dca048283144a0004075862f133a35e40b5807d1101000e1aa8077281201241cd801906ae001400380030739001e002830f13dd0016024895d0dfe000407586a101660454140830f0616015c5088a13008e2892001c7fd1fbe0202000c355003600a403b801b000608d40009408800701dc013801b0506088402081e313a6000600d8077004e000400192210506224c09d8a248007003c00d8003000e0afc14080050c86015a003c01b0006488444d8787112e21ac32c828d000e281c12186810c56481407340078006001c00d8003001a299c140894b0025003615781a7030a00444ec86a114b1001e00d80bb0455001600781c9046a0f2c085806902220b92001c00f039201fc17f86b3036a00740ff80f9067218dc00a800d08b600b42f682508003000c0138355000201dc00b801b000a1d4440792210cb20a044c78893146a275417d87b7000d005e03b80050036005c5548a5f13c24cbc2d38ab105722aba00bc01b2442224c44d8feb0f0e005c4f189d925824ccc4f582b913d1005e91088930f6e156c32c835700ce0a0c17d8a1d000f4a140bb89f501fa346c41e400180ee0d5400d82210036000c013855f00620d5c0198001046a078c0088017143629c409582d68003009c0018355003609ec525802b06da000401a87e725ae1b4453a8a710d4242946818007143500d644987b7137a42ea019c01b06ae00149108659107a263c449812b05f61edc5cd81628063502400d402b80360a04009c9f11466015c4588fe3107a01dc910825b01b603644ea8893115a28f2001c07706aa006c110802700060d5400d801300430a0c50e401380360e6c00c81a7088a0084018803f0056004a018ce9900361114018802b005100c600d89db13a60a0400389d50e72064a010c00f00360e6c01089e1017a276491081b511261e244f54021801e006c222802b14be00849978aaf036a2ac2015c35702d21cc49108fe3112603641988030804f012400d400380360d540138abb1566282c01581a7006600d406a8143051a066c53e8305000500d60d38143097a282c1cd8019013629f465d87c30f8a1edc58c84f709f21b44095807700961a8a019c0ed01ee03bc3c58ea6804f009c4ae801a804f009c0d385570cb20a340a1801b2442225c3c1848f087214542898435112a2c6401d80d511261cc41cd835500320724222803d06ae0cc40188a01007200d408384f913ee00cc503403186ae488444987b701b60a0441e90bb02ee04bc0188198807b069c2ab80270cb20a340a1801b2442225c3c1848f0a2610d444a8b19007603541cd83550032072403b89d1055e00e44f4810709f2276c019c00d0da204ac1c9830505e625546e4803c804f006c0138355034e27fc554803f0086500c3d48a71006601dc4f04033955e006c1cd803303260ae452f932f1561010e4ff81a7112622643db87c900ee278494282811952297c519811714e100fe13d8a4a8007000c7c6403b8286488432c88970f06093a001c1e30005006e1aa812d151e006c0d3804315161b542ab873113f200640b494031126225444c8b190f92328c541803f150a12f43cf803b0fc500fe021812d00a2013c3b583cb032e00fa028c12d00862a3c00d81a715160d544fc82af1505013e0968a8f0036069c021804595161b5454186590201010e007812d151e011415f80431505000e001924d1f3101161aa812d03fe2a3454789f9069e006c0d3812d151e231c646918525ae04cc4498feb00ee277405082ba8037006c0968a8f06aa27e45418659008a00fa004c12b029e0022022c00f098a1bbc07f401b825a2a3c007812d14da0e1c4638a830ab6196400d8045036a0d5403b8a8d13f227743ae883d230a030c4498131014222b2022c01b025a29b454186590ab60e1c463835513f2010c0ff875d107a461454688930262028403b89dd018622b2021c35513f20106001812b1079006e1aa812d1506156c53683870cb21d7444c87c913f208fc90481a7025601dc00b876b0036016c1b881e300020a8c356803f800e285200dc1e30035005e00b8002807b003c1a486908077156c10b4039870e023201ac557037d00b60ff9306805715643a14025828e1f02011c14712a5007e0ff9360803b07fc974401980320e341c08a8e803327e41c18a0a801f04b4007821104420222007c00f00320e0404440198112007c119801d034e008c0158acd004a08cc0d38527032600645358acf057a092c55d8695074100ae011801d003e08cc0d385270a4620cc53e819314d606cc178830b15761ffc40087b70f023f5451380fd0c0a248416a402594fa020c2dc4023803a049a00fc07713da007603b8089281200740e681cb1f4a19dc7e1401d8112007c4cd80d50a960e343f388990f92061c00e8233034e04cc095873106ae05a4449833105060a0428c90ad2356286c42f81cd01b206e44568a24803b) (ReplayFast.packedGroup 4 0x69c001812d000e0112004c003025a001c5458005000203ac03b835513ba00640b38009034e200c1294009800604b41aa89f9000e01dc26580110012016a008c00f025a000c002800101d6001c03b89dd06aa27e408a8a8d028e079c24c8a8b061a18ac5418437019a181450a40099506003c002855f02d204b43988003000203ac21b8659257e00244498897001b1f8c3c184bb0226002a003c12d0006001c5428005000203ac03b835513ba27e400c8115151a096c52d92850f6a3f7c94c8a82800f04b40028003000203ac03b835513ba27e408a8a8d00fe071415e83350666069c11680d301ca1ed2002c003025a2a3a001c0070042001403b800306aa000407582bd001a0044009828113e2043c05940138006001403b82bd28150046002807700060af400a8ab2801b001400182bd04b6000407589d914561eec52f400386aa000c566800101d6281c03b89e90166003404e8a22801b000c13d8a530502015c002873703260e6c0018a0700ee000407589e9159a02cc0458a22800f003c00280030002001c55781ff01f2096c2598a5f0ea2009400f824b00ee1664305869513c207941208a70800f01dc00080eb086e0d5400280030022281c4f48acd000e00340b4855d0e6248841ba8893006a1edc41187e30c563f5426788f28023)) (q (ReplayFast.packedGroup 2 0x1dc1aa89dd13f2059c41e84f30fc90026007812d000a1cc4001800101d601dc1aa89dd13f2059c2af8a83086e196495f883d1126225c095800c800f04b40028003000203ac0038a8b00122a14008807713ba0d544fc811502322a343da8821108a08b452d8023280218ac07e802f077623cc5414011800a) (q (ReplayFast.packedGroup 1 0x1dc4ee8005000203ac0308a828013001409680031506196400481a71516210c0028009034e155c32c800101d6225c3c1800b113210dc09687310006) (ReplayFast.packedGroup 0 0x7025a000c0008a8d03fe0022000c12d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31657 : (runProg 6 (evenMask 217) (s31657,get4 s31657 0) p31657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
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
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R (R Z4777 u8 8) u72 72),Z998,Z998⟩,⟨Z1821,(R Z5463 u127 127),Z1821,Z1821⟩,⟨Z2628,(R (R Z6634 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3873,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4850 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨(R (R u56 Z2861 56) u64 64),Z6951,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z476,Z4152,Z476,Z476⟩,⟨Z1417,(R Z5101 u127 127),Z1417,Z1417⟩,⟨Z2232,Z6198,Z2232,Z2232⟩,⟨Z3054,Z7516,Z3054,Z3054⟩⟩,⟨⟨Z724,Z4412,Z724,Z724⟩,⟨(R u29 Z1556 29),(R Z5330 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u108 108),(R Z6446 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3333,(R (R Z7748 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,Z5540,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6668,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3978 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,(R (R Z4871 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u56 Z2036 56),Z6036,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2969,(R (R Z7145 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨Z502,Z4246,Z502,Z502⟩,⟨(R u76 Z1451 76),(R (R Z5171 u103 103) u127 127),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2317 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3096,(R Z7560 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u80 Z813 80),Z4584,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1644 80),(R Z5360 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2515 113),Z6528,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,(R (R Z7800 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R (R Z4813 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R Z5707 u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,Z6800,Z2779,Z2779⟩⟩,⟨⟨Z290,(R (R Z4001 u8 8) u72 72),Z290,Z290⟩,⟨Z1354,(R (R Z4892 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z6082,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,(R Z7271 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z543 76),(R Z4296 u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1491 93),Z5228,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),(R (R Z6374 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3180 u64 64),(R (R Z7612 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z905,Z4684,Z905,Z905⟩,⟨Z1730,(R Z5387 u84 84),Z1730,Z1730⟩,⟨(R u49 Z2531 49),(R Z6566 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1192,(R (R Z4831 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1957,Z5879,Z1957,Z1957⟩,⟨Z2807,Z6834,Z2807,Z2807⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4029 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1393,(R Z5072 u127 127),Z1393,Z1393⟩,⟨Z2182,Z6134,Z2182,Z2182⟩,⟨Z3020,(R (R Z7363 u44 44) u108 108),Z3020,Z3020⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4348,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1509 29),Z5301,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6410,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3302,(R (R Z7713 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z979,(R (R (R Z4760 u8 8) u72 72) u103 103),Z979,Z979⟩,⟨Z1763,Z5420,Z1763,Z1763⟩,⟨(R u49 Z2587 49),(R (R Z6601 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1002 24),(R (R Z4782 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,(R Z5480 u127 127),Z1828,Z1828⟩,⟨Z2652,(R (R Z6642 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3877,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1993,(R (R Z6003 u44 44) u108 108),Z1993,Z1993⟩,⟨(R u113 Z2927 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4180,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1424,Z5129,Z1424,Z1424⟩,⟨(R Z2238 u108 108),Z6210,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7532 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4464,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5340 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6498,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3341,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z4799 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1865 u108 108),(R Z5586 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,Z6680,Z2731,Z2731⟩⟩,⟨⟨Z244,(R (R Z3984 u8 8) u72 72),Z244,Z244⟩,⟨Z1335,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨(R u56 Z2044 56),Z6050,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2976,(R (R Z7156 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z510,(R Z4258 u84 84),Z510,Z510⟩,⟨(R Z1461 u84 84),(R Z5196 u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2321 109),Z6278,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3103 u108 108),Z7580,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4600,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1659,(R Z5370 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2519 113),Z6540,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3417,(R Z7807 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R (R Z4817 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,Z5712,Z1934,Z1934⟩,⟨(R Z2783 u120 120),Z6807,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4006 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1358,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1358,Z1358⟩,⟨Z2133,Z6092,Z2133,Z2133⟩,⟨Z2995,(R (R Z7275 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4310 u84 84) u127 127),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1495 93),(R Z5234 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2381,Z6382,Z2381,Z2381⟩,⟨Z3197,(R Z7622 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z926,Z4724,Z926,Z926⟩,⟨Z1737,(R (R (R Z5396 u84 84) u103 103) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R (R Z4836 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1966,(R Z5950 u64 64),Z1966,Z1966⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6856 u44 44) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4040 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1401,(R Z5077 u84 84),Z1401,Z1401⟩,⟨(R Z2186 u108 108),Z6146,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3033,(R (R Z7378 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4362,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5315 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6418,Z2435,Z2435⟩,⟨(R (R Z3311 u120 120) u127 127),(R (R (R Z7717 u44 44) u64 64) u108 108),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4765 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6606,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1006 24),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,Z5521,Z1837,Z1837⟩,⟨(R (R Z2676 u84 84) u120 120),(R (R (R Z6650 u44 44) u64 64) u108 108),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3881,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1292 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1999,Z6010,Z1999,Z1999⟩,⟨(R u113 Z2939 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4192 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1437 u12 12),Z5138,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2303 45),Z6238,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,(R (R Z7546 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u80 Z758 80),Z4508,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1581 93),(R Z5345 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R (R Z6506 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3355,(R Z7775 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),(R (R Z4804 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1869 u108 108),(R Z5629 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2749 56),Z6696,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z264,(R (R Z3989 u8 8) u72 72),Z264,Z264⟩,⟨Z1343,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1343,Z1343⟩,⟨(R (R Z2078 u72 72) u103 103),Z6062,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2983,(R (R Z7181 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨Z529,(R Z4265 u84 84),Z529,Z529⟩,⟨(R u29 Z1483 29),(R (R Z5207 u84 84) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7586,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4628 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5375 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6548,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3428,(R (R Z7818 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨(R u24 Z1154 24),(R (R Z4821 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1943,Z5736,Z1943,Z1943⟩,⟨Z2787,Z6812,Z2787,Z2787⟩⟩,⟨⟨Z298,(R (R Z4013 u8 8) u72 72),Z298,Z298⟩,⟨Z1369,(R Z5057 u84 84),Z1369,Z1369⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨Z2999,Z7310,Z2999,Z2999⟩⟩,⟨⟨Z558,Z4318,Z558,Z558⟩,⟨(R u93 Z1499 93),Z5255,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),Z6391,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3206,(R Z7696 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4751 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1752,(R Z5405 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z6582,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1202 24),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1972,Z5976,Z1972,Z1972⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z6864 u44 44) u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,(R Z5082 u84 84),Z1408,Z1408⟩,⟨Z2203,Z6156,Z2203,Z2203⟩,⟨Z3045,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4381,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5320 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6428,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7723,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4769 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1811,Z5441,Z1811,Z1811⟩,⟨(R u113 Z2605 113),Z6614,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1042,Z1042⟩,⟨Z1848,Z5525,Z1848,Z1848⟩,⟨(R (R Z2680 u84 84) u120 120),Z6658,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1310,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1310,Z1310⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨Z2958,Z7091,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z498 76),Z4216,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1443,(R Z5147 u127 127),Z1443,Z1443⟩,⟨(R u109 Z2313 109),Z6254,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3087,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z806 80),Z4553,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1604 u127 127),(R Z5353 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2511 113),Z6516,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z4808 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u45 Z1886 45),Z5660,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2769,(R (R Z6757 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z3994 u8 8) u72 72),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1348,(R (R Z4887 u8 8) u72 72),Z1348,Z1348⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6074 u44 44) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2987,(R (R Z7241 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R Z536 u12 12),(R Z4280 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5221 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6360,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7604 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4648 u103 103) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5380 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6556,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z4826 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1951,(R Z5752 u127 127),Z1951,Z1951⟩,⟨(R u56 Z2795 56),Z6829,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z315,(R (R (R Z4020 u8 8) u72 72) u103 103),Z315,Z315⟩,⟨Z1382,Z5064,Z1382,Z1382⟩,⟨Z2170,Z6120,Z2170,Z2170⟩,⟨Z3009,Z7321,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4334,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1504 29),(R Z5267 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),(R Z6398 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3232 u64 64),Z7707,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z957,(R (R Z4755 u8 8) u72 72),Z957,Z957⟩,⟨Z1759,(R Z5415 u84 84),Z1759,Z1759⟩,⟨Z2575,Z6590,Z2575,Z2575⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4846 u8 8) u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1976,Z5988,Z1976,Z1976⟩,⟨(R u56 Z2852 56),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5093,Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z6180,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3049,Z7496,Z3049,Z3049⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4388,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1552,(R (R Z5326 u84 84) u127 127),Z1552,Z1552⟩,⟨(R u80 Z2471 80),Z6438,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3320,(R (R Z7734 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4773 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1815,Z5451,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z6625 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,(R (R Z4778 u8 8) u72 72),Z999,Z999⟩,⟨Z1822,Z5464,Z1822,Z1822⟩,⟨(R u56 Z2645 56),(R (R Z6636 u44 44) u108 108),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3874,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1987,Z6000,Z1987,Z1987⟩,⟨(R u49 Z2895 49),Z6954,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z477,(R Z4160 u103 103),Z477,Z477⟩,⟨Z1418,Z5103,Z1418,Z1418⟩,⟨Z2235,Z6202,Z2235,Z2235⟩,⟨Z3056,Z7517,Z3056,Z3056⟩⟩,⟨⟨(R Z745 u16 16),Z4436,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6448 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3335,(R (R Z7749 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4796 u8 8) u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R Z5560 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R Z6672 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3979 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z4873 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u56 Z2038 56),Z6038,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2972,(R (R Z7152 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨Z503,(R Z4252 u127 127),Z503,Z503⟩,⟨Z1452,(R Z5191 u127 127),Z1452,Z1452⟩,⟨(R u109 Z2318 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3099 u108 108),(R Z7563 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4588 u127 127),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u80 Z1648 80),(R (R Z5362 u84 84) u127 127),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2516 113),Z6534,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3388,(R (R Z7801 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),(R (R Z4814 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1920 u103 103),Z5708,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z6801,Z2780,Z2780⟩⟩,⟨⟨Z291,(R (R Z4002 u8 8) u72 72),Z291,Z291⟩,⟨Z1355,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6084,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,(R (R Z7272 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z544 76),(R Z4304 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1492 93),Z5229,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7613 u44 44) u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z906,Z4688,Z906,Z906⟩,⟨Z1734,(R Z5388 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R Z6568 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R (R Z4832 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1960,Z5899,Z1960,Z1960⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6838 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z340,(R (R Z4031 u8 8) u72 72),Z340,Z340⟩,⟨Z1394,(R Z5073 u84 84),Z1394,Z1394⟩,⟨(R Z2183 u108 108),Z6136,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3023,(R (R Z7370 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4350,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1510 29),(R Z5312 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),Z6412,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3303,(R (R Z7714 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z980,(R (R Z4761 u8 8) u72 72),Z980,Z980⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,(R (R (R Z4783 u8 8) u72 72) u127 127),Z1003,Z1003⟩,⟨Z1830,Z5492,Z1830,Z1830⟩,⟨Z2662,(R (R Z6644 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3878,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1281 93),(R (R Z4856 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1995,(R (R Z6004 u44 44) u108 108),Z1995,Z1995⟩,⟨(R u113 Z2928 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4184,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1426,Z5131,Z1426,Z1426⟩,⟨(R Z2239 u108 108),Z6218,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7533,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z750,Z4476,Z750,Z750⟩,⟨(R u29 Z1568 29),(R Z5341 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),Z6500,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3351,(R Z7762 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1096 24),(R (R Z4800 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1866 u108 108),Z5598,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,(R Z6688 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z247,(R (R (R Z3986 u8 8) u72 72) u84 84),Z247,Z247⟩,⟨Z1337,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1337,Z1337⟩,⟨(R u56 Z2047 56),Z6052,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2978,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4260 u84 84),Z512,Z512⟩,⟨(R u29 Z1468 29),(R Z5197 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6280,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3104 u108 108),(R (R Z7581 u44 44) u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4616,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5371 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3422,(R Z7811 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1146,Z1146⟩,⟨Z1936,Z5715,Z1936,Z1936⟩,⟨(R Z2784 u120 120),Z6808,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4007 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1359,(R (R Z4901 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2136,(R Z6098 u64 64),Z2136,Z2136⟩,⟨Z2996,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4312 u84 84) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1496 93),Z5244,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6384,Z2382,Z2382⟩,⟨Z3198,(R Z7629 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z927,(R Z4728 u127 127),Z927,Z927⟩,⟨Z1749,(R Z5400 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,Z7833,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z4837 u8 8) u72 72) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1967,Z5954,Z1967,Z1967⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6857,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4041 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1404,(R Z5078 u84 84),Z1404,Z1404⟩,⟨Z2187,Z6148,Z2187,Z2187⟩,⟨Z3034,(R (R Z7379 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4364,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5316 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z6422 u44 44) u108 108),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨(R (R Z3312 u120 120) u127 127),Z7718,(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4766 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,Z5433,Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1007 24),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1844 u44 44),Z5522,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z6652 u44 44) u64 64) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R u93 Z1293 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2000,Z6012,Z2000,Z2000⟩,⟨Z2942,(R (R Z7061 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z495,Z4194,Z495,Z495⟩,⟨(R Z1439 u12 12),Z5141,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2306 45),Z6242,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3082,(R (R Z7547 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u80 Z759 80),(R Z4512 u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1590 93),(R Z5349 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R (R Z7776 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1870 u108 108),(R Z5652 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2750 56),(R Z6700 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z265,(R (R Z3990 u8 8) u72 72),Z265,Z265⟩,⟨Z1344,(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),Z1344,Z1344⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6066,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2984,(R (R Z7208 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z530,(R Z4266 u84 84),Z530,Z530⟩,⟨(R u93 Z1484 93),Z5208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7587 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4632 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5376 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6550,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3430,(R (R Z7819 u44 44) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u24 Z1155 24),(R (R Z4823 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1945 u46 46),Z5740,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2789 56),Z6813,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4016 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1370,Z5058,Z1370,Z1370⟩,⟨Z2156,Z6108,Z2156,Z2156⟩,⟨Z3000,(R (R Z7313 u44 44) u108 108),Z3000,Z3000⟩⟩,⟨⟨Z564,Z4320,Z564,Z564⟩,⟨(R u29 Z1501 29),Z5256,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6392,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,(R (R Z7698 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4752 u8 8) u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1753,(R Z5406 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z6584,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1203 24),(R (R Z4842 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1973,Z5978,Z1973,Z1973⟩,⟨(R u56 Z2846 56),(R (R Z6865 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4048 u8 8) u72 72) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5086 u84 84),Z1409,Z1409⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨(R Z3046 u127 127),Z7490,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z671,Z4382,Z671,Z671⟩,⟨(R u93 Z1534 93),(R Z5321 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6430,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3317,(R Z7726 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z991,(R (R Z4770 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1812 u103 103),(R Z5442 u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),Z6616,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1065,Z1065⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6660,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3886,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1317,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1317,Z1317⟩,⟨Z2032,(R Z6026 u64 64),Z2032,Z2032⟩,⟨Z2959,(R Z7106 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z499 76),(R Z4224 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1445 76),Z5148,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3089,Z7552,Z3089,Z3089⟩⟩,⟨⟨(R u80 Z807 80),Z4556,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1606,(R Z5354 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6518,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,(R (R Z7797 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R (R Z4810 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1894,(R Z5662 u127 127),Z1894,Z1894⟩,⟨Z2770,(R (R Z6772 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z281,(R (R Z3996 u8 8) u72 72),Z281,Z281⟩,⟨Z1350,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1350,Z1350⟩,⟨Z2083,(R (R Z6076 u44 44) u108 108),Z2083,Z2083⟩,⟨Z2988,(R (R Z7250 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z539 76),(R Z4288 u84 84),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1488 93),Z5223,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6362,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7605 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R (R Z5381 u84 84) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6558,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3455,(R (R Z7823 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1186,(R (R Z4827 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1953,(R (R Z5767 u103 103) u127 127),Z1953,Z1953⟩,⟨(R u56 Z2796 56),Z6831,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z318,(R (R Z4024 u8 8) u72 72),Z318,Z318⟩,⟨Z1383,Z5066,Z1383,Z1383⟩,⟨Z2171,Z6126,Z2171,Z2171⟩,⟨Z3012,(R Z7331 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z599 76),Z4336,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1506 29),Z5274,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2396 45),(R Z6400 u64 64),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3234 u64 64),Z7708,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z959,(R (R Z4756 u8 8) u72 72),Z959,Z959⟩,⟨Z1760,(R (R Z5416 u84 84) u127 127),Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z6594,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4847 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1978,Z5990,Z1978,Z1978⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6873 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,⟨Z1413,(R Z5094 u103 103),Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z6182,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3050 u127 127),Z7498,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4390 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,(R Z5327 u84 84),Z1553,Z1553⟩,⟨(R u80 Z2476 80),Z6440,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3321,(R (R Z7741 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4774 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1817 u103 103),(R Z5453 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6627 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1000 24),(R (R Z4779 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z5474,Z1824,Z1824⟩,⟨(R u56 Z2646 56),(R (R Z6638 u44 44) u108 108),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z164 u8 8),Z3875,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4852 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1989,(R (R Z6001 u44 44) u108 108),Z1989,Z1989⟩,⟨Z2916,(R Z6958 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨Z1420,(R Z5107 u103 103),Z1420,Z1420⟩,⟨(R Z2236 u108 108),(R (R Z6206 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3061,(R Z7521 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R Z746 u16 16),Z4448,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5333 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6494,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3337,(R (R Z7750 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R Z5563 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6674,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3980 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,(R (R Z4874 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨Z2973,(R (R Z7153 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z504,(R Z4254 u84 84),Z504,Z504⟩,⟨(R u76 Z1455 76),(R Z5192 u127 127),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2319 109),Z6270,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3101 u108 108),Z7578,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4592 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u80 Z1651 80),(R Z5363 u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2517 113),Z6536,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3412,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),(R (R Z4815 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1924,(R Z5709 u103 103),Z1924,Z1924⟩,⟨(R Z2781 u120 120),Z6803,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z292,(R (R Z4004 u8 8) u72 72),Z292,Z292⟩,⟨Z1356,(R (R Z4895 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6086,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2993,(R (R Z7273 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z545 76),(R Z4306 u84 84),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1493 93),Z5232,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6378,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7614 u44 44) u108 108),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z907,(R Z4692 u127 127),Z907,Z907⟩,⟨Z1735,(R (R Z5389 u84 84) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6570,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,(R (R Z7830 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),(R (R Z4833 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,(R (R Z5926 u44 44) u108 108),Z1962,Z1962⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6841 u44 44) u108 108),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z343,(R (R Z4032 u8 8) u72 72),Z343,Z343⟩,⟨Z1395,(R Z5074 u84 84),Z1395,Z1395⟩,⟨(R Z2184 u108 108),Z6138,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,(R Z7376 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z618,Z4358,Z618,Z618⟩,⟨(R u93 Z1527 93),(R Z5313 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),Z6414,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3306,(R (R Z7715 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z981,(R (R Z4762 u8 8) u72 72),Z981,Z981⟩,⟨Z1770,(R Z5423 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2589 49),(R (R Z6603 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1004,Z1004⟩,⟨Z1831,Z5496,Z1831,Z1831⟩,⟨Z2668,(R (R Z6646 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z176 76),Z3879,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1286 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,Z6006,Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R Z7015 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4186 u127 127),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1428,Z5136,Z1428,Z1428⟩,⟨(R Z2240 u108 108),Z6224,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7535,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4492,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),(R Z5342 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z6502,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R (R Z7769 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1098 24),(R (R Z4801 u8 8) u72 72),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1867,Z5606,Z1867,Z1867⟩,⟨(R u56 Z2736 56),Z6690,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z255,(R (R (R Z3987 u8 8) u72 72) u84 84),Z255,Z255⟩,⟨Z1341,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1341,Z1341⟩,⟨Z2067,Z6058,Z2067,Z2067⟩,⟨Z2979,(R Z7169 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z524,(R Z4262 u84 84),Z524,Z524⟩,⟨(R u29 Z1469 29),(R Z5198 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z7582,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4620 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5373 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3424,(R Z7814 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),(R (R Z4819 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,(R Z5716 u127 127),Z1937,Z1937⟩,⟨Z2785,Z6810,Z2785,Z2785⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4008 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1360,(R (R (R Z4902 u8 8) u72 72) u127 127),Z1360,Z1360⟩,⟨Z2144,(R Z6100 u64 64),Z2144,Z2144⟩,⟨Z2997,Z7307,Z2997,Z2997⟩⟩,⟨⟨Z554,Z4314,Z554,Z554⟩,⟨(R u93 Z1497 93),Z5247,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6386,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3199,(R Z7632 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z929,(R Z4730 u127 127),Z929,Z929⟩,⟨Z1750,(R Z5401 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z6578,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R Z7847 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R (R Z4838 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u56 Z2841 56),(R Z6862 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4042 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1406,(R Z5079 u84 84),Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z6150,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3035,(R (R Z7380 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4373,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5317 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6424 u44 44) u108 108),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R Z3313 u127 127),Z7719,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4767 u8 8) u72 72) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,Z5434,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6610,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1008 24),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1845,Z5523,Z1845,Z1845⟩,⟨(R Z2678 u84 84),Z6654,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,(R (R Z4863 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2001,Z6014,Z2001,Z2001⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z496 76),Z4196,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1440,Z5145,Z1440,Z1440⟩,⟨(R u45 Z2310 45),Z6244,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3083,(R (R Z7548 u44 44) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z776,Z4513,Z776,Z776⟩,⟨(R u93 Z1591 93),(R Z5350 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6510,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R (R Z7778 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1109 24),(R (R Z4806 u8 8) u72 72),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,⟨Z2754,Z6704,Z2754,Z2754⟩⟩,⟨⟨Z267,(R (R Z3991 u8 8) u72 72),Z267,Z267⟩,⟨Z1346,(R (R Z4884 u8 8) u72 72),Z1346,Z1346⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6068,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2985,Z7210,Z2985,Z2985⟩⟩,⟨⟨Z531,(R Z4270 u84 84),Z531,Z531⟩,⟨(R u93 Z1485 93),Z5210,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6352,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7590 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4640 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,(R (R Z7820 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1158 24),(R (R Z4824 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1946 u46 46),(R Z5742 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2790 56),Z6815,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z300,(R (R (R Z4017 u8 8) u72 72) u103 103),Z300,Z300⟩,⟨Z1376,Z5059,Z1376,Z1376⟩,⟨(R (R Z2157 u44 44) u46 46),Z6114,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3005,Z7314,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4322,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5257 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),Z6394,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3208,(R (R Z7705 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z934,(R (R Z4753 u8 8) u72 72),Z934,Z934⟩,⟨Z1755,(R (R Z5407 u84 84) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6586,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4843 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1974,Z5980,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z6866 u44 44) u108 108),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4122,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1410,(R (R Z5087 u84 84) u127 127),Z1410,Z1410⟩,⟨Z2209,(R Z6168 u64 64),Z2209,Z2209⟩,⟨(R Z3047 u127 127),(R (R Z7494 u44 44) u108 108),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4383,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1535 93),(R Z5324 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2469,Z6434,Z2469,Z2469⟩,⟨Z3318,(R Z7729 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z992,(R (R Z4771 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1813 u103 103),Z5443,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),Z6620,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,Z5530,Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3942 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,(R (R Z4869 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u56 Z2033 56),Z6030,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2962,(R (R Z7121 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z500 76),Z4232,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1446,Z5162,Z1446,Z1446⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3091,Z7553,Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4560 u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5355 u84 84) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3382,(R (R Z7798 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R (R Z4811 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z5691,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6795,Z2777,Z2777⟩⟩,⟨⟨Z282,(R (R Z3998 u8 8) u72 72),Z282,Z282⟩,⟨Z1352,(R (R Z4889 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6078,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R (R Z7258 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z541 76),(R Z4292 u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),Z5226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6366,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,Z7606,Z3158,Z3158⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨Z1723,(R Z5383 u84 84),Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,(R (R Z7824 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,(R (R Z4829 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1954,(R (R Z5827 u103 103) u127 127),Z1954,Z1954⟩,⟨(R u56 Z2797 56),(R (R Z6832 u44 44) u108 108),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z320,(R (R Z4025 u8 8) u72 72),Z320,Z320⟩,⟨Z1388,Z5070,Z1388,Z1388⟩,⟨Z2179,Z6128,Z2179,Z2179⟩,⟨Z3017,(R (R Z7346 u44 44) u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4338 u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5291 u103 103) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2397 45),Z6406,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3235 u64 64),(R Z7711 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z960,(R (R Z4757 u8 8) u72 72),Z960,Z960⟩,⟨Z1761,(R (R Z5417 u84 84) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z6596,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u24 Z1212 24),(R (R (R Z4848 u8 8) u72 72) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1981,Z5994,Z1981,Z1981⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6910 u44 44) u108 108),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨Z1414,Z5099,Z1414,Z1414⟩,⟨Z2229,Z6192,Z2229,Z2229⟩,⟨(R Z3051 u127 127),(R Z7500 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z714,(R Z4392 u103 103),Z714,Z714⟩,⟨(R u29 Z1554 29),(R Z5328 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2477 80),Z6442,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3323,Z7742,Z3323,Z3323⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4775 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1001 24),(R (R Z4781 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,Z5479,Z1825,Z1825⟩,⟨(R u56 Z2647 56),(R (R Z6640 u44 44) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z165 u12 12),Z3876,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1254,(R (R Z4853 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1990,(R (R Z6002 u44 44) u108 108),Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4172,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1422,(R Z5114 u127 127),Z1422,Z1422⟩,⟨(R Z2237 u108 108),(R (R Z6208 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3067,(R (R Z7524 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4452,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5339 u84 84) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),Z6496,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3339,(R (R Z7752 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨Z1091,(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),Z1091,Z1091⟩,⟨Z1863,(R Z5585 u127 127),Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z6676,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3983 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1330,Z1330⟩,⟨(R u56 Z2042 56),Z6048,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2975,(R (R Z7154 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨Z505,(R Z4256 u84 84),Z505,Z505⟩,⟨(R u76 Z1458 76),(R Z5193 u84 84),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2320 109),Z6272,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3102 u108 108),Z7579,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z819 80),Z4596,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1654 u88 88),(R Z5366 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2518 113),Z6538,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3413,Z7804,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R (R Z4816 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1931,Z5710,Z1931,Z1931⟩,⟨(R Z2782 u120 120),(R Z6805 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z293,(R (R Z4005 u8 8) u72 72),Z293,Z293⟩,⟨Z1357,(R (R Z4896 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2994,(R (R Z7274 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z546 76),(R Z4308 u84 84),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1494 93),Z5233,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6380,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3195,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z908,(R Z4708 u127 127),Z908,Z908⟩,⟨Z1736,(R (R Z5395 u84 84) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6572,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R (R Z4835 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1963,Z5939,Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6849 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4037 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1396,(R Z5076 u84 84),Z1396,Z1396⟩,⟨(R Z2185 u108 108),(R (R Z6142 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,(R (R Z7377 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4360,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5314 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6416,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3309,(R (R Z7716 u44 44) u108 108),Z3309,Z3309⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4763 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1788,(R Z5430 u127 127),Z1788,Z1788⟩,⟨(R u49 Z2590 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1005,Z1005⟩,⟨Z1834,(R Z5498 u127 127),Z1834,Z1834⟩,⟨(R Z2675 u120 120),(R (R Z6648 u44 44) u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3880,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1287 93),(R (R (R Z4858 u8 8) u72 72) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1998,Z6008,Z1998,Z1998⟩,⟨(R u113 Z2934 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4188 u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1431,(R Z5137 u127 127),Z1431,Z1431⟩,⟨Z2241,Z6228,Z2241,Z2241⟩,⟨Z3079,(R (R Z7539 u44 44) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u80 Z757 80),Z4504,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),(R Z5343 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6504,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,Z7770,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z4802 u8 8) u72 72),Z1105,Z1105⟩,⟨(R Z1868 u108 108),Z5608,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2748 56),Z6694,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z256,(R (R (R Z3988 u8 8) u72 72) u84 84),Z256,Z256⟩,⟨Z1342,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1342,Z1342⟩,⟨(R (R Z2077 u103 103) u120 120),Z6060,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2982,(R Z7171 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z525,(R Z4264 u84 84),Z525,Z525⟩,⟨(R u29 Z1473 29),(R Z5202 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6286,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7583,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4624 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5374 u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6546,Z2522,Z2522⟩,⟨Z3427,(R Z7817 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R (R Z4820 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1940,Z5735,Z1940,Z1940⟩,⟨(R Z2786 u120 120),(R (R Z6811 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4012 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1368,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1368,Z1368⟩,⟨Z2145,Z6102,Z2145,Z2145⟩,⟨Z2998,Z7309,Z2998,Z2998⟩⟩,⟨⟨Z557,Z4316,Z557,Z557⟩,⟨(R u93 Z1498 93),Z5249,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2384 45),Z6390,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3205,(R (R Z7690 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R Z931 u84 84),(R Z4732 u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1751,(R (R Z5402 u84 84) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6580,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7850 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z4840 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨(R u56 Z2843 56),(R (R Z6863 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1407,(R Z5081 u84 84),Z1407,Z1407⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨Z3041,(R (R Z7381 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4378,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5318 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6426,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7722 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z988,(R (R (R Z4768 u8 8) u72 72) u84 84),Z988,Z988⟩,⟨Z1801,Z5436,Z1801,Z1801⟩,⟨(R u113 Z2604 113),Z6612,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1009,Z1009⟩,⟨Z1847,(R Z5524 u103 103),Z1847,Z1847⟩,⟨(R (R Z2679 u84 84) u120 120),Z6656,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1307,(R (R Z4866 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2002,Z6016,Z2002,Z2002⟩,⟨Z2953,(R (R Z7088 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z497 76),Z4208,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1442 76),Z5146,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6252,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3085,(R (R Z7550 u44 44) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4515,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5352 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z6512,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,(R (R Z7779 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),(R (R Z4807 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1873 45),Z5657,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,(R Z6708 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3992 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1347,(R (R Z4886 u8 8) u72 72),Z1347,Z1347⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6070,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2986,(R (R Z7220 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R Z534 u12 12),(R Z4277 u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1486 93),(R Z5214 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6358,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7598 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4644 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5379 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6554,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,(R (R Z7821 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1164,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1164,Z1164⟩,⟨(R Z1948 u46 46),(R Z5751 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2792 56),(R Z6817 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z314,(R (R (R Z4019 u8 8) u72 72) u103 103),Z314,Z314⟩,⟨Z1380,Z5061,Z1380,Z1380⟩,⟨(R (R Z2159 u44 44) u46 46),Z6118,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3006,Z7318,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4326,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1503 29),(R Z5260 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6396,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,Z7706,Z3209,Z3209⟩⟩,⟨⟨Z936,(R (R Z4754 u8 8) u72 72),Z936,Z936⟩,⟨Z1756,(R Z5410 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6588,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1206 24),(R (R Z4844 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1975,Z5986,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z6867 u44 44) u108 108),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4128 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z5090,Z1411,Z1411⟩,⟨(R Z2210 u44 44),Z6178,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3048 u127 127),Z7495,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4386,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1536 93),(R Z5325 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2470 80),Z6436,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,(R Z7731 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z993,(R (R Z4772 u8 8) u72 72),Z993,Z993⟩,⟨(R Z1814 u103 103),Z5448,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),Z6624,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5533,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6666,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3970 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R (R Z4870 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2035,Z6034,Z2035,Z2035⟩,⟨Z2965,(R (R Z7138 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z501 76),Z4244,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1449 76),(R Z5164 u127 127),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2316 109),Z6262,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3093,(R Z7556 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4580,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1642 80),(R Z5357 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2514 113),Z6524,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3384,(R (R Z7799 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R Z5692 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R (R Z6799 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z283,(R (R Z4000 u8 8) u72 72),Z283,Z283⟩,⟨Z1353,(R (R Z4891 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z6080,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,(R (R Z7265 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z542 76),(R Z4294 u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),(R Z5227 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6368,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7611 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z894,(R Z4672 u127 127),Z894,Z894⟩,⟨Z1729,(R Z5384 u84 84),Z1729,Z1729⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,(R (R Z7825 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1190,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1190,Z1190⟩,⟨Z1956,(R Z5852 u127 127),Z1956,Z1956⟩,⟨Z2804,Z6833,Z2804,Z2804⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4028 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1390,Z5071,Z1390,Z1390⟩,⟨Z2180,Z6130,Z2180,Z2180⟩,⟨Z3018,(R (R Z7355 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4340 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1508 29),Z5296,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),Z6408,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,(R (R Z7712 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨Z962,(R (R Z4759 u8 8) u72 72),Z962,Z962⟩,⟨Z1762,Z5419,Z1762,Z1762⟩,⟨(R u49 Z2586 49),(R Z6600 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4849 u8 8) u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1983,Z5996,Z1983,Z1983⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z6925 u44 44) u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z466,Z4144,Z466,Z466⟩,⟨Z1415,Z5100,Z1415,Z1415⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨Z3052,(R (R Z7515 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z722,Z4400,Z722,Z722⟩,⟨(R u29 Z1555 29),(R Z5329 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2481 80),Z6444,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3331,(R Z7747 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z997,(R (R (R Z4776 u8 8) u72 72) u103 103),Z997,Z997⟩,⟨Z1819,(R Z5456 u103 103),Z1819,Z1819⟩,⟨Z2626,(R (R Z6632 u44 44) u108 108),Z2626,Z2626⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31657 ok31657)
