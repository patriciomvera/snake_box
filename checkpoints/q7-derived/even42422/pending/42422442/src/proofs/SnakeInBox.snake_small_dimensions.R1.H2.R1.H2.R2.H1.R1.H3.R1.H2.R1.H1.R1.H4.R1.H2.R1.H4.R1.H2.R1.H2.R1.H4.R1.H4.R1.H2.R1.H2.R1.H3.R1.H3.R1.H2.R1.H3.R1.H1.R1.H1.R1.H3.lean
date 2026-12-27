import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 963882476215304220) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 9150539935839179931724) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 7305550241306580729868) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3449251) (lf 109960357789828) (lf 109960357789828)) (node (lf 132504104607919) (lf 7084333445201925619756) (lf 132504104607919) (lf 132504104607919)) (node (lf 61029271330887) (lf 1130485979237498892) (lf 61029271330887) (lf 61029271330887)) (node (lf 131957436268718) (lf 90169483231246) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5704491029) (lf 918841538447507508) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 9298023799943902789678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 747687708499165220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113038991888536552793096246) (lf 9076897043945958047764) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1573022) (lf 14362001475) (lf 1573022) (lf 1573022)) (node (lf 12953559221) (lf 8265042165009354391606) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 13959913552) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 9076626843361478115376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3539273) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 16107044892) (lf 11611234445) (lf 11611234445)) (node (lf 12101532530700077023240) (lf 15033172046) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16175145191) (lf 82472767504396) (lf 16175145191) (lf 16175145191))) (node (node (lf 5167751181) (lf 105564055535644) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 8264961094718503436332) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 698140415144149006) (lf 6510223437) (lf 6510223437)) (node (lf 16175194289) (lf 8560226076996030562318) (lf 16175194289) (lf 16175194289))) (node (node (lf 5838921751) (lf 12215148598) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 8855401021365870575662) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 16845684774) (lf 778333) (lf 778333)) (node (lf 66528440393833) (lf 7674674279463350894614) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11611185285) (lf 16913031292) (lf 11611185285) (lf 11611185285)) (node (lf 12953575583) (lf 123157516910646) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1130538762775740532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 7305793459875714990136) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 98966650126366) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 131955757547606) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925291) (lf 8781478918390379118604) (lf 1925291) (lf 1925291))) (node (node (lf 96217938911371) (lf 810737553727979550) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 7822338316140471222316) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 1071941932995690510) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415253) (lf 91269397528596) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675913) (lf 1117002669690388552) (lf 1543675913) (lf 1543675913)) (node (lf 1007679) (lf 100067638165556) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 1071953478740197424) (lf 1827019) (lf 1827019)) (node (lf 136905708339384) (lf 6494001601647080685604) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 127005875364007) (lf 1116987273641295900) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 963875879145553984) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 6124994647185017716744) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 112160789856286) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493409292) (lf 1130494775062216712) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15369609389) (lf 9076842996352382992396) (lf 15369609389) (lf 15369609389))) (node (node (lf 5436219405) (lf 918828892922937388) (lf 5436219405) (lf 5436219405)) (node (lf 65424633159703) (lf 131952938975276) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 10403086356) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 8560172037099036901396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269899) (lf 131954482479182) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 1116991671688085556) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 936856485035114564) (lf 6241820701) (lf 6241820701)) (node (lf 8389533761) (lf 108862657576996) (lf 8389533761) (lf 8389533761))) (node (node (lf 15637880997) (lf 918834384642424860) (lf 15637880997) (lf 15637880997)) (node (lf 117111747289221) (lf 7822338331533634011208) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 134153707094086) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 136347495546908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 8781289767206029213708) (lf 15503777959) (lf 15503777959))) (node (node (lf 80396297311661228071944203) (lf 3416479) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174817457) (lf 8855220876281263800364) (lf 16174817457) (lf 16174817457)) (node (lf 100949364581849158054887438) (lf 792710508485935116) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211049) (lf 7231916388498450808846) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283269) (lf 963869287243235380) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 8265060175009817395246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 891802896575283236) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440055) (lf 7305649325995941199894) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1835200) (lf 1117024659922944112) (lf 1835200) (lf 1835200)) (node (lf 16980091061) (lf 112162400469046) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 1130537660848177232) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 8560172052492199690288) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 12684992677) (lf 6715389548831227346974) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035271) (lf 16643981390) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803301) (lf 7305649320498383061004) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 94567463469188) (lf 5235040284) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864357) (lf 7527136367765052981292) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096337) (lf 1130494775464869902) (lf 7584096337) (lf 7584096337)) (node (lf 16175145137) (lf 134149948997646) (lf 16175145137) (lf 16175145137))) (node (node (lf 100615985488019) (lf 900827140743299136) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622839) (lf 123156980039726) (lf 16711622839) (lf 16711622839)) (node (lf 778323) (lf 1130537658029604902) (lf 778323) (lf 778323)) (node (lf 66528440295481) (lf 7674728322658879438870) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125906229502117) (lf 819741997224149020) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 138550679928886) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 7305541231908302716936) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 7674737348549831868472) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 8855256897381701435422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 131956428636256) (lf 15772262603) (lf 15772262603)) (node (lf 16175161517) (lf 7674728317161321299980) (lf 16175161517) (lf 16175161517))) (node (node (lf 95667109314694) (lf 86866653634590) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702859460757) (lf 112161729380396) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 698140415546802196) (lf 14430134419) (lf 14430134419)) (node (lf 66528305913909) (lf 7674638249566820237332) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1261038683465875464) (lf 112155421147203) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564861) (lf 9150449850652492824628) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1130538758212337712) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 6789194542823244169252) (lf 1007723) (lf 1007723))) (node (node (lf 11208532105) (lf 1135002771930857500) (lf 11208532105) (lf 11208532105)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 82472499068936) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 9002947964452679057476) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 4362477615) (lf 10603839518) (lf 4362477615) (lf 4362477615)) (node (lf 13758980237) (lf 1130512367248523272) (lf 13758980237) (lf 13758980237)) (node (lf 1080992568731861164) (lf 81373390077966) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1225023082331226124) (lf 954870334929666092) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 93696104730989123407757334) (lf 8264952088618760306734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 1130494776001740822) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 8560181044298291658772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606860) (lf 1335374) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 9298113875234985246772) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1071964473856475204) (lf 15101305045) (lf 15101305045)) (node (lf 8120967233) (lf 6789194543922755797030) (lf 8120967233) (lf 8120967233))) (node (node (lf 15637815433) (lf 918839882200645660) (lf 15637815433) (lf 15637815433)) (node (lf 8412670170696942895236) (lf 1080973869248528456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 8781587002582412951560) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 130855843250256) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 1080980466318344220) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 9298276018015710412876) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820872) (lf 6493920523659648335884) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 7379508371979579588652) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 1130512367516958732) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210993) (lf 101164599672846) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087049461892) (lf 12080930868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655861) (lf 1080959575597367342) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068439) (lf 1130504672680280102) (lf 135804653068439) (lf 135804653068439)) (node (lf 1117028513516142806) (lf 7305658333195195957270) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1368227) (lf 16107044931) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 12214452278) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 16846274670) (lf 15101305041) (lf 15101305041)) (node (lf 3490065) (lf 114361021104176) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 7527055295275178770462) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 123159530176596) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 6789194529629104635916) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891447050372) (lf 136350381572124) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 9150449846254446313516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 882790748645785614) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577896691) (lf 7674521155976508391444) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 1080969474624847936) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711688377) (lf 9298276001523035996206) (lf 16711688377) (lf 16711688377)) (node (lf 1007691) (lf 1130511270421233712) (lf 1007691) (lf 1007691)) (node (lf 8121032761) (lf 108861718052886) (lf 8121032761) (lf 8121032761))) (node (node (lf 10847144912193109418018) (lf 1134993975837704220) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575601) (lf 7896107289032050409536) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 6051171642093026263048) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 8560226100085774745656) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 105563719991326) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 136355548954736) (lf 1679437) (lf 1679437)) (node (lf 16980517093) (lf 8560181039900245147660) (lf 16980517093) (lf 16980517093))) (node (node (lf 1006739465) (lf 1134993975838007326) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424759956) (lf 9298113870836938735660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 1130494775867523092) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 7305739396888977145876) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 153935386148872) (lf 1135019267223158860) (lf 153935386148872) (lf 153935386148872)) (node (lf 2056381) (lf 900818886755680308) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 12349300792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 8781442902787499622436) (lf 2072701) (lf 2072701))) (node (node (lf 15637815463) (lf 900818886352863260) (lf 15637815463) (lf 15637815463)) (node (lf 97926681079912863791333380) (lf 123158187999296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477)) (node (lf 3375405) (lf 135253084520516) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 8855401012569777553438) (lf 7583703085) (lf 7583703085)) (node (lf 14832738501) (lf 1130534357481406472) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 7305586271203111387150) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 11543273516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 8264961095818015064110) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 1130511268676403222) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513076) (lf 9076734914359372414996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960965571011592206) (lf 1080980466318344259) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389140541) (lf 9298167918430513791028) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 936857584546742342) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371))) (node (node (lf 1044931881714614408) (lf 1116998268757737500) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630687899719) (lf 123158724870216) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798663) (lf 135249057988616) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 130857453863016) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 11068316686594672459788) (lf 1117010363385823260) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 57729259970569) (lf 14227767374) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 81373255860236) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1155085) (lf 107213926793244) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 9297969755648862617644) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 1130534357749841932) (lf 6510223439) (lf 6510223439)) (node (lf 7583965233) (lf 7674737325460087685134) (lf 7583965233) (lf 7583965233))) (node (node (lf 3691175955) (lf 954863187500105782) (lf 3691175955) (lf 3691175955)) (node (lf 4362543157) (lf 8265096203806836424750) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 1130512369261789222) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028512710705334) (lf 96767089967126) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 29140078338053) (lf 16643981379) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 8855401025763917086774) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 1130537662458789992) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 127555160834096) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 7822230222052832739358) (lf 26941189316623) (lf 26941189316623)) (node (lf 936859236700815496) (lf 9298276022413756923988) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052579048063176) (lf 9076590794773249785868) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301854223) (lf 548892) (lf 5301854223) (lf 5301854223)) (node (lf 99517816152213) (lf 7822320301741961707564) (lf 99517816152213) (lf 99517816152213)) (node (lf 131956429430988) (lf 936833944174329870) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577880243) (lf 90169885884436) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386419851410) (lf 12885450816) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499755) (lf 7527091336166825705524) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1130517867491098672) (lf 1810635) (lf 1810635)) (node (lf 136905641238713) (lf 130851950936086) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745419399) (lf 900814488306286620) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 7896125303430559924288) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 6493920521460625080328) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 134152767569976) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 8265042151815214858270) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 137999849668635) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980517037) (lf 9076734909961325903884) (lf 16980517037) (lf 16980517037))) (node (node (lf 5435940873) (lf 783720904101576748) (lf 5435940873) (lf 5435940873)) (node (lf 1499191) (lf 8855446056262632734764) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 1130504671472320532) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 134706483601589) (lf 9002839851673342902292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 221203) (lf 13691805772) (lf 221203) (lf 221203)) (node (lf 2056383) (lf 109963242962996) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1130537659237564472) (lf 8389402717) (lf 8389402717)) (node (lf 8389599345) (lf 101166076067876) (lf 8389599345) (lf 8389599345))) (node (node (lf 12416589989) (lf 1008905279020367900) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 9298276011418640646208) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876133) (lf 7674674271766769500168) (lf 1876133) (lf 1876133)) (node (lf 3522861) (lf 8560226107782356140102) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73733) (lf 3228023) (lf 73733) (lf 73733)) (node (lf 106114751783085) (lf 131951999451166) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028331806791) (lf 698139315498287116) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192058031) (lf 6125057700878335901710) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 7822284274044454305838) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1130531059885998102) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 135249863294996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095703) (lf 14228414548) (lf 12819095703) (lf 12819095703)) (node (lf 4094009373) (lf 138550545711156) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1130531063107223622) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 135251071254566) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 954873077803057180) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 1008918473160114252) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 6124958620587021942796) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 9076870068527682142312) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1117004865827602460) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 9298113888429124780108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 7674485122781442850828) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 7822203208151649861676) (lf 12953460909) (lf 12953460909)) (node (lf 61028197523471) (lf 738675560435449868) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436235950) (lf 8560027918612425900046) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5704687637) (lf 98966985883700) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 792723704772952100) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775538391) (lf 6125057705276382412822) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1835166) (lf 15033720928) (lf 1835166) (lf 1835166)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 16846028880) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 7305793455477668479024) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1135043453861691420) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 1117024657037197390) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 6125057699778824273932) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 109955995164700) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 9150404810258172526636) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 1130485979371716622) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 8781587005880947834894) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650327059) (lf 12214362166) (lf 30238650327059) (lf 30238650327059)) (node (lf 136901614297269) (lf 117659421818926) (lf 136901614297269) (lf 136901614297269)) (node (lf 761939) (lf 1130531060959739942) (lf 761939) (lf 761939)) (node (lf 66528440393785) (lf 101165136543766) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12148056197) (lf 774706000279355420) (lf 12148056197) (lf 12148056197)) (node (lf 12819292335) (lf 131953610063926) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 5239505895649074839560) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 7674728341350577111096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 7084369466302363254814) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 136353804124246) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 9002839847275296391180) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 819744752982736926) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 7896125292435443646508) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 1130534357884059662) (lf 16309199059) (lf 16309199059)) (node (lf 64329148440629) (lf 6789194534027151147028) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3825393685) (lf 13423108168) (lf 3825393685) (lf 3825393685)) (node (lf 417835) (lf 7379562419573154644020) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130534360165761072) (lf 2056415) (lf 2056415)) (node (lf 136905574121656) (lf 6789149506826970382372) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8486322024707295297670) (lf 1135001672419213340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1116998268757852224) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7231799291609604079624) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 9002902928456405270596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622125) (lf 963857187447881758) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 1130500272620437512) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980222125) (lf 6493920524759159963662) (lf 16980222125) (lf 16980222125))) (node (node (lf 5436219401) (lf 918841537910636588) (lf 5436219401) (lf 5436219401)) (node (lf 93694038668630720082395158) (lf 9298276000423524368428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 16845537300) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205941) (lf 9002893894868871446548) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478020865789331144716) (lf 136350381572174) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 12080234548) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 13154607172) (lf 8389369933) (lf 8389369933)) (node (lf 8389402689) (lf 8560181053094384680996) (lf 8389402689) (lf 8389402689))) (node (node (lf 15637717129) (lf 963870381587218460) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172896167502018) (lf 112163608428616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 108860778528776) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 135253218738246) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 138546787237916) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 8855446073854818779212) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 9002650696090946486284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 1080969475564880044) (lf 9297942734051098345516) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644900102929465358) (lf 828747552983023628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 7674638246268285353998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 98966046916740) (lf 1080962874132160564) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 112161863598126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 11007123492) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775308983) (lf 90170020102166) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 303139) (lf 1135039058432458864) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 963870381587415094) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1130538760359821392) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 7674737344151785357360) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 11611185293) (lf 7527046288075924013086) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614601) (lf 16912449614) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 90169349013516) (lf 16175145189) (lf 16175145189))) (node (node (lf 112159649513604) (lf 116559171977244) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325255864341) (lf 7822284272944942678060) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901350691461298487368) (lf 792718756098211854) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16174948529) (lf 135249460641806) (lf 16174948529) (lf 16174948529))) (node (node (lf 118208171532435) (lf 918839888039215168) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 9150666020136072118318) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 1130538757541249062) (lf 778315) (lf 778315)) (node (lf 8121131113) (lf 107762206408726) (lf 8121131113) (lf 8121131113))) (node (node (lf 8412526040113556504708) (lf 918821190502694940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 7527172407557188288576) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 7674476113383164837896) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 108863999754296) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318524510375) (lf 100066161770526) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 136354475212896) (lf 13758980235) (lf 13758980235)) (node (lf 16980467917) (lf 107761535320076) (lf 16980467917) (lf 16980467917))) (node (node (lf 95668115988618) (lf 963859941058854942) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322458773) (lf 11543363628) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 1130485979774369812) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 96766955749396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 153933104447496) (lf 954875282128011340) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548467) (lf 9298023803242437673012) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 882806692436803640) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 7305703376888051138596) (lf 2072827) (lf 2072827))) (node (node (lf 15637733541) (lf 11677319196) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 9298113881832055013440) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8559964864919107715080) (lf 6778560549) (lf 6778560549)) (node (lf 3260711) (lf 127556503011396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 7583703087) (lf 9150539910550412492830) (lf 7583703087) (lf 7583703087)) (node (lf 14027432133) (lf 10402988040) (lf 14027432133) (lf 14027432133)) (node (lf 1135039063197843628) (lf 8559955861018387841038) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1225023082331226120) (lf 1080958479508570156) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 101717107957927) (lf 98967723868206) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1130500273559961622) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 114359142055956) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 639043) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 116560312827956) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1130534361507938372) (lf 15101305037) (lf 15101305037)) (node (lf 7584096321) (lf 7674638259462424887334) (lf 7584096321) (lf 7584096321))) (node (node (lf 15637880969) (lf 954868679756480540) (lf 15637880969) (lf 15637880969)) (node (lf 8412670172895966150788) (lf 13422411848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 127552476479496) (lf 7986864231) (lf 7986864231)) (node (lf 3522869) (lf 134154378182736) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 1117009263874179100) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 57729259986953) (lf 136353133035596) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044900) (lf 6789068428839538032652) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 7527082324569524437036) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 1130517865075179532) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161873) (lf 8781478919489890746382) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087049461892) (lf 12080144436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136309) (lf 1116988373153202222) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 882796796832153638) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117028513516142774) (lf 91269531746326) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1400995) (lf 16107724912) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 9150539923744552026166) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 16846323828) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522833) (lf 8560226095687728234544) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 8855220868584682405918) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 9150666041026793046100) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712081641) (lf 7674638245168773726220) (lf 16712081641) (lf 16712081641))) (node (node (lf 112161729912964) (lf 138549404860444) (lf 112161729912964) (lf 112161729912964)) (node (lf 93091568025198314593337364) (lf 9298023798844391161900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 1130511268139532302) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662547) (lf 82473304375316) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 1116998271643877440) (lf 118209782210711) (lf 118209782210711)) (node (lf 1116998273120780468) (lf 136351119769646) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608356753915930) (lf 891809493645049904) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775554793) (lf 114359276273686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10847144907794593103878) (lf 10603446300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559225) (lf 8855337980866691924032) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 6493893499862860808200) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 9002947957855609290808) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 7527172388865490616350) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 138554572243056) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175112397) (lf 114358605185036) (lf 16175112397) (lf 16175112397))) (node (node (lf 3288457229) (lf 10940039198) (lf 3288457229) (lf 3288457229)) (node (lf 9002839869819446395028) (lf 116559775957036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327672045637) (lf 792718756500865044) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320629) (lf 7674674278363839266836) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269787) (lf 1135019264605519939) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 7822320306140008218676) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 16845832248) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 9002803831672416895012) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416508041) (lf 918833285130780700) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115941660810297348) (lf 9150666030031676768320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 7674638242969750470664) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 9003056050843736145988) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (node (lf 7583834161) (lf 9150548917749667250206) (lf 7583834161) (lf 7583834161)) (node (lf 13758931085) (lf 1130538755527983112) (lf 13758931085) (lf 13758931085)) (node (lf 62129856700463) (lf 82472901722126) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 1130512368188047382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618382004) (lf 127553281785876) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613777399830) (lf 1117009266760155220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 123157382692916) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1130517868967493702) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139))) (node (node (lf 1044936279761125512) (lf 1135012667535654940) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 47833655336967) (lf 131954818023496) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798631) (lf 8781695088973470040072) (lf 7986798631) (lf 7986798631)) (node (lf 3506487) (lf 134155988795496) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3375433) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 14362001436) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 1117010363385823310) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860028488) (lf 8559955859918876213260) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3020005387) (lf 98966985670684) (lf 3020005387) (lf 3020005387)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 7583965263) (lf 1130537656284774412) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488242360368) (lf 108861181181966) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5838659603) (lf 963870386754863158) (lf 5838659603) (lf 5838659603)) (node (lf 8120639541) (lf 9150539919346505515054) (lf 8120639541) (lf 8120639541)) (node (lf 1108003719927611542) (lf 936839992360697894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1112522164304265398) (lf 8560081966206000955414) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773348923200854310916) (lf 16644595832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228243487) (lf 117659958689846) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 1130538761970434152) (lf 827459) (lf 827459)) (node (lf 3408153) (lf 130853695766576) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 7896017198347805163550) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 136353669906516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13355992209000575352874) (lf 7674674273965792755724) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5301985295) (lf 1597468) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573461) (lf 8855337969871575646252) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 10403037198) (lf 131956429430984) (lf 131956429430984)) (node (lf 16309182643) (lf 9002749779680795328532) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 13087801408) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007677) (lf 7822239241346715402292) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 11812429872) (lf 2056413) (lf 2056413)) (node (lf 136905708437736) (lf 134150485868566) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15503581351) (lf 963864884028997660) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 9150503900445091135552) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 6789068426640514777096) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 135252279214136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 9298059819944828796958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12248998395249496195084) (lf 96767426125872) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16174915757) (lf 127552744914956) (lf 16174915757) (lf 16174915757))) (node (node (lf 5436219407) (lf 878300894926897196) (lf 5436219407) (lf 5436219407)) (node (lf 31339772698647) (lf 9150593961442522431532) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 882790749048438804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028069) (lf 7305793440084505690132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 221195) (lf 116553870327875) (lf 221195) (lf 221195)) (node (lf 1466539) (lf 7822338320538517733428) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1130538758749208632) (lf 6510321693) (lf 6510321693)) (node (lf 8389599329) (lf 7305793448880598712356) (lf 8389599329) (lf 8389599329))) (node (node (lf 11879620745) (lf 1116991671687872540) (lf 11879620745) (lf 11879620745)) (node (lf 125908377215173) (lf 136352327729216) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 101164197019656) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 9002947965552190685254) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598025) (lf 3252619) (lf 598025) (lf 598025)) (node (lf 132503030849709) (lf 9298275992726942973982) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535523106831) (lf 666609718919331852) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268774) (lf 6493992582353198022670) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7748434236364146507923) (lf 11677491246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 7896071250339426730030) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1130534358420930582) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 8781695095570539806740) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 14227767363) (lf 12819095695) (lf 12819095695)) (node (lf 8389107757) (lf 9150449851752004452406) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 1071965573368102982) (lf 6510338127) (lf 6510338127)) (node (lf 3449251) (lf 7674674293757002055728) (lf 3449251) (lf 3449251))) (node (node (lf 3154485291) (lf 13422362652) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 1080976068271784012) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 6493893502061884063756) (lf 15638257863) (lf 15638257863)) (lf 3277117))))) (node (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 1135019264605519900) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 116561923440716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 78074720927756) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 7895990184446622285868) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465414) (lf 1130493675819008012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 7305658328797149446158) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 98961281540148) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 7527172397661583638574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 1130504672546062372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775538359) (lf 6493992586751244533782) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15033958558) (lf 15033172035) (lf 15033958558) (lf 15033958558)) (node (lf 16980123837) (lf 7896125297933001785398) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1071971070926241872) (lf 15101321431) (lf 15101321431)) (node (lf 3490059) (lf 7674728336952530599984) (lf 3490059) (lf 3490059)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 11879686309) (lf 16643981340) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147973) (lf 16107044942) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016103) (lf 6493992581253686394892) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552835723) (lf 112155286855708) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412517) (lf 100067101294636) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 738675560569667598) (lf 6510223433) (lf 6510223433)) (node (lf 132507191877809) (lf 127552879132686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836371475) (lf 13087719478) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526455) (lf 8855446057362144362542) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1071947981182058534) (lf 761931) (lf 761931)) (node (lf 8121147497) (lf 9076626829067826954262) (lf 8121147497) (lf 8121147497))) (node (node (lf 15369412773) (lf 783713199668314140) (lf 15369412773) (lf 15369412773)) (node (lf 12819292319) (lf 9298276005921082507318) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 5460866824533992112136) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 107764488110136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 91277957880799342247591950) (lf 7527091324072197799966) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7181279307) (lf 138552827412566) (lf 7181279307) (lf 7181279307)) (node (lf 16980517099) (lf 9076626823570268815372) (lf 16980517099) (lf 16980517099))) (node (node (lf 783713206178758790) (lf 918823944785068062) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 9150503889449974857772) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 1130537656418992142) (lf 14295916691) (lf 14295916691)) (node (lf 68727597867093) (lf 7231916391796985692180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3825393673) (lf 13422362691) (lf 3825393673) (lf 3825393673)) (node (lf 1007667) (lf 7527136372163099492404) (lf 1007667) (lf 1007667)) (node (lf 1826971) (lf 1130537658700693552) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 7305658340891777351716) (lf 2056315) (lf 2056315))) (node (node (lf 11879637157) (lf 11543085084) (lf 11879637157) (lf 11879637157)) (node (lf 1630403) (lf 12885540928) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 7305586267904576503816) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 114362363281476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 3288719405) (lf 1080950779504345118) (lf 3288719405) (lf 3288719405)) (node (lf 14027432139) (lf 828747552714588168) (lf 14027432139) (lf 14027432139)) (node (lf 1135039063198040268) (lf 6789068429939049660430) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 1225005487863463944) (lf 94563235029036) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93696104730989123407855638) (lf 136350985551916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 1130537656821645332) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641074869) (lf 7674737328758622568468) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164980977407000588) (lf 138549404860494) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056347) (lf 7896161325630509187124) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 16845930564) (lf 6241755165) (lf 6241755165)) (node (lf 8121098337) (lf 114360215797796) (lf 8121098337) (lf 8121098337))) (node (node (lf 12416589961) (lf 1008906378532012060) (lf 12416589961) (lf 12416589961)) (node (lf 7822338331541218279556) (lf 963880277192065096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 114358336749576) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 9003056051943247773766) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 639004) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9076437672385918910476) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 1130504670935449612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913457) (lf 96766553096206) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116558232961156) (lf 1116991674574110772) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515577) (lf 963865983540903982) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1130537657895387172) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 8560027923010472411158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 1135039055815114819) (lf 319523) (lf 319523)) (node (lf 1135012671898681516) (lf 1008906378532208694) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348688) (lf 15570526312) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408145) (lf 108863462883376) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3539277) (lf 2483134469) (lf 2483134469)) (node (lf 12684992653) (lf 8855211861385427648542) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147913) (lf 117661971955796) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 6789149493632830849036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891447050372) (lf 117653516083228) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 7896071249239915102252) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 828747553117241358) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367650955440) (lf 8781695092272004923406) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118209782145171) (lf 954868685058244672) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184565) (lf 9298239972726016966702) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007711) (lf 1130504673351368752) (lf 1007711) (lf 1007711)) (node (lf 8121131065) (lf 8560172038198548529174) (lf 8121131065) (lf 8121131065))) (node (node (lf 1368103) (lf 963857187447488540) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 900825483825446976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 8560181064089500958776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 97318524510351) (lf 7379562407478526738462) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772246155) (lf 138553498501216) (lf 15772246155) (lf 15772246155)) (node (lf 16980467885) (lf 7674737324360576057356) (lf 16980467885) (lf 16980467885))) (node (node (lf 95668115988614) (lf 1080953531370700830) (lf 95668115988614) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 8855392013067104190508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 1130493676355878932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389300) (lf 8781442893991406600212) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 153935386165268) (lf 954875276826345539) (lf 153935386165268) (lf 153935386165268)) (node (lf 1548459) (lf 105565196386356) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1130511270958104632) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 96768029491236) (lf 2056435) (lf 2056435))) (node (node (lf 12416589991) (lf 819754091852234780) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908965) (lf 90169080578056) (lf 1908965) (lf 1908965)) (node (lf 3309863) (lf 130855037943876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 9298113863140357341214) (lf 4362477613) (lf 4362477613)) (node (lf 114912724033677) (lf 16845438984) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135035764260307116) (lf 6124994650483552600078) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 1225023082331209736) (lf 1116987276527599660) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 105015777091751) (lf 7379517380278345973806) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 1130504671606538262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 8560226080294565445652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302559) (lf 1597518) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 117659824472116) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1130537660042870852) (lf 16980386013) (lf 16980386013)) (node (lf 1729450434685173824) (lf 96768163708966) (lf 1729450434685173824) (lf 1729450434685173824))) (node (node (lf 828759099600830600) (lf 963875879145439260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 130851011411976) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 135253889826896) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 11068316686594672508940) (lf 1135023662652096540) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 57729796874309) (lf 138552156323916) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 7231790286609372577804) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3211649) (lf 13624500363) (lf 13624500363)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 10403020812) (lf 5436465229) (lf 5436465229)) (node (lf 7584161841) (lf 7674728318260832927758) (lf 7584161841) (lf 7584161841))) (node (node (lf 116560313360516) (lf 13087703092) (lf 116560313360516) (lf 116560313360516)) (node (lf 4362543159) (lf 1135002771931119662) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951430) (lf 1130511269750145062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117028513516011702) (lf 6789194535126662774806) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1466531) (lf 1135043456478969976) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 9298113876334496874550) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 16846340214) (lf 843877) (lf 843877)) (node (lf 3358995) (lf 8781587024572645507120) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 9150368773764572102686) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035209) (lf 9298239993616737894484) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145161) (lf 96766418878476) (lf 16175145161) (lf 16175145161))) (node (node (lf 1171471) (lf 138546787147804) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 105564659515436) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734856) (lf 891797947900542990) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 7231862348601457147924) (lf 16443662515) (lf 16443662515))) (node (node (lf 819742003734659206) (lf 1135012670153392192) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516157) (lf 138550143057966) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130512369932877872) (lf 1827037) (lf 1827037)) (node (lf 136905775554745) (lf 8560226081394077073430) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10847144912192639614982) (lf 819749693805658140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559217) (lf 9150485886046581620800) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 7674485120582419595272) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 127555697705016) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 900806792127774750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 138555109113976) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175112365) (lf 8560226075896518934540) (lf 16175112365) (lf 16175112365))) (node (node (lf 5435940877) (lf 10603749406) (lf 5435940877) (lf 5435940877)) (node (lf 9002857884217955877012) (lf 8855401020266358947884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1130500273425743892) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 101165002326036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 237595) (lf 13691543628) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 8265042163909842763828) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (node (lf 16980549821) (lf 9076590807967389319204) (lf 16980549821) (lf 16980549821))) (node (node (lf 15637880999) (lf 954862082686615580) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115943859833552900) (lf 9298239982621621616704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2007269) (lf 96766150443016) (lf 2007269) (lf 2007269)) (node (lf 3457325) (lf 9076843027138708570180) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333678124) (lf 117658348077086) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832738445) (lf 698136016963354636) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143666995278) (lf 8559964868217642598414) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14161191059) (lf 1008901980485435427) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 7379562416274619760686) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 10403102742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 130851816718356) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960982613777399822) (lf 1135023665269669972) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 131953475846196) (lf 4094074909) (lf 4094074909)) (node (lf 1135030266232471756) (lf 13288824902) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3219847) (lf 114360350015526) (lf 3219847) (lf 3219847))) (node (node (lf 1044936280432230536) (lf 12885426204) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217785703672605851654) (lf 136352864600136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 5460875833932270125068) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 135255500439656) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 11879686315) (lf 15033171996) (lf 11879686315) (lf 11879686315)) (node (lf 12101424440460528091144) (lf 14362001486) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136905372803303) (lf 8781316788803793485836) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3020136461) (lf 107214463729692) (lf 3020136461) (lf 3020136461)) (node (lf 16308920467) (lf 7084369473998944649260) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 1130538755796418572) (lf 5436448841) (lf 5436448841)) (node (lf 16175194345) (lf 8560181040999756775438) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691241495) (lf 1116992774085738550) (lf 3691241495) (lf 3691241495)) (node (lf 8120705081) (lf 9298113871936450363438) (lf 8120705081) (lf 8120705081)) (node (lf 1108007568553853078) (lf 1130517866820010022) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 8781442895090918227990) (lf 2039929) (lf 2039929))) (node (node (lf 10773348927598900822020) (lf 16912769148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 8855446061760190873654) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 1130537662861443182) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 135251742343216) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 9150395795362336374814) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 138552693194836) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1958123) (lf 101164465455116) (lf 1958123) (lf 1958123))) (node (node (lf 43433863667727) (lf 774708756708950046) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 109962706092076) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 16845488142) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 6789149498030877360148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870386419851398) (lf 109956397858883) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516147) (lf 7896026217641687826484) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 16845766704) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933496) (lf 135249997512726) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15503646887) (lf 1008900880973791260) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 7674512142180183867400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 8781695115361749106744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 109961766567966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052440094493458444) (lf 2056219) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980418765) (lf 130851279847436) (lf 16980418765) (lf 16980418765))) (node (node (lf 3288440841) (lf 864785697394393132) (lf 3288440841) (lf 3288440841)) (node (lf 65424767508519) (lf 123156845821996) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 1130511268542185492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028053) (lf 7674728321559367811092) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302683) (lf 117653516173379) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 9298077846437966217268) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 891820488761327684) (lf 6241820749) (lf 6241820749)) (node (lf 8389599297) (lf 107763145932836) (lf 8389599297) (lf 8389599297))) (node (node (lf 15637815461) (lf 1135006070465789980) (lf 15637815461) (lf 15637815461)) (node (lf 117111478853765) (lf 138551351017536) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 127556637229126) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13490004103) (lf 3277175) (lf 13490004103) (lf 13490004103)) (node (lf 12953460911) (lf 136350046027806) (lf 12953460911) (lf 12953460911)) (node (lf 61028331806735) (lf 1130484879725854732) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 7231862345302922264590) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 819754099167117364) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8855301942174068244526) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672326) (lf 1130537656955863062) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440148023) (lf 9003056024455457079316) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 105565330604086) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 1130534361642156102) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 101166881374256) (lf 3482023) (lf 3482023))) (node (node (lf 11745468587) (lf 112155421147164) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 13690847308) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 6789041407241773760524) (lf 15638257831) (lf 15638257831)) (lf 3350935))))) (node (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 15771984011) (lf 13690830876) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 9150548943038434689100) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 8559928838321111941132) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (node (lf 132504104607917) (lf 8264925065921484406828) (lf 132504104607917) (lf 132504104607917)) (node (lf 100948774286038799349235726) (lf 1130494775330652172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 6789194530728616263694) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 954862087988478004) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 109962840309806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 882795697320525860) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440087) (lf 6789140491931134230550) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15033958558) (lf 15033983072) (lf 15033958558) (lf 15033958558)) (node (lf 12685058221) (lf 8265060179407863906358) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1130534362313244752) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 107763951239216) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1409359877) (lf 1409359877)) (node (lf 11879686285) (lf 16912449564) (lf 11879686285) (lf 11879686285)) (node (lf 110514274869385) (lf 1135043453861691470) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 6789140486433576091660) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835717) (lf 112163272884252) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 7379562415175108132908) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965257) (lf 747682759824424974) (lf 7583965257) (lf 7583965257)) (node (lf 16175145169) (lf 130851414065166) (lf 16175145169) (lf 16175145169))) (node (node (lf 47832447049751) (lf 900825489529700416) (lf 47832447049751) (lf 47832447049751)) (node (lf 136902151184567) (lf 9298167915131978907694) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007709) (lf 1130534359494672422) (lf 1007709) (lf 1007709)) (node (lf 8121147449) (lf 7305793441184017317910) (lf 8121147449) (lf 8121147449))) (node (node (lf 15369281669) (lf 810734797835190300) (lf 15369281669) (lf 15369281669)) (node (lf 12819226783) (lf 136351656640566) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 6493884492663606050824) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 8560172056890246201400) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 819741998834958366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996939) (lf 9150666047623862812768) (lf 5167996939) (lf 5167996939)) (node (lf 16175161549) (lf 7305793435686459179020) (lf 16175161549) (lf 16175161549))) (node (node (lf 86871016292486) (lf 918821190502998046) (lf 86871016292486) (lf 86871016292486)) (node (lf 103915996881045) (lf 9298077842039919706156) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 1130538755930636302) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867061) (lf 7305703368091958116372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3825377289) (lf 13423370312) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558540946620442) (lf 7822284277342989189172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1107982275759226928) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 91270471270436) (lf 1024123) (lf 1024123))) (node (node (lf 12416508069) (lf 1008901980485435420) (lf 12416508069) (lf 12416508069)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 7674521149379438624776) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 8560226106682844512324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3506539) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688749) (lf 1116979577060179998) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758980293) (lf 1130511267736879112) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063198040236) (lf 7674512145478718750734) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1225023080049508360) (lf 954857689941966892) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104703966975552176150) (lf 138550008840236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 738675561106538518) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 108861583835156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606868) (lf 138546787237955) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 9150539922645040398388) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1130531062973005892) (lf 8389369885) (lf 8389369885)) (node (lf 8121098305) (lf 127554355527716) (lf 8121098305) (lf 8121098305))) (node (node (lf 15637881009) (lf 12214255644) (lf 15637881009) (lf 15637881009)) (node (lf 8412634141899923931268) (lf 1008916274136858696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 8560226073697495678984) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 127557308317776) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1008922871206674460) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 131955086458956) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 6051198665889813790732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1130511268005314572) (lf 1712209) (lf 1712209)) (node (lf 7584211025) (lf 7674674275065304383502) (lf 7584211025) (lf 7584211025))) (node (node (lf 116560313360530) (lf 1135006073083625524) (lf 116560313360530) (lf 116560313360530)) (node (lf 35737953558581) (lf 1008901980485697582) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 792724804284579878) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805189939383) (lf 6494001593950499291158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 1135007169977630774) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 16846225512) (lf 15101321425) (lf 15101321425)) (node (lf 3457297) (lf 8560181059691454447664) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 94568603549726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 8855446078252865290324) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 91268860657676) (lf 16712016101) (lf 16712016101))) (node (node (lf 112161729912970) (lf 131948912074780) (lf 112161729912970) (lf 112161729912970)) (node (lf 93089501971846011145191444) (lf 8855301941074556616748) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178579145) (lf 1130504671069667342) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986913395) (lf 6789077440436839301140) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 963875884313002048) (lf 100615985488007) (lf 100615985488007)) (node (lf 16711622837) (lf 131953073193006) (lf 16711622837) (lf 16711622837)) (node (lf 680011) (lf 882802294390292528) (lf 680011) (lf 680011)) (node (lf 66528306077753) (lf 7674737329858134196246) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10846928735012479320070) (lf 1080950779503951900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575609) (lf 7822320312737077985344) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 5460875831733246869512) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 114361557975096) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 8855301933377975222302) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 9298276037806919712880) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772262573) (lf 108861046964236) (lf 15772262573) (lf 15772262573))) (node (node (lf 783713206178758790) (lf 1116982328389730334) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 9150539918246993887276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 747682760227078164) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 7231952420594004721684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 153935386165256) (lf 1080976068271767619) (lf 153935386165256) (lf 153935386165256)) (node (lf 1548443) (lf 7527172400960118521908) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1130512370469748792) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 8560081973902582349860) (lf 2056427) (lf 2056427))) (node (node (lf 11879637129) (lf 864790088797028380) (lf 11879637129) (lf 11879637129)) (node (lf 55531042086981) (lf 117660629778496) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 7305658325498614562824) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 134153572876356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446957) (lf 116558836432926) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432077) (lf 1130531058946473992) (lf 14027432077) (lf 14027432077)) (node (lf 1135039062795190444) (lf 6493929531958414721038) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 1543675923) (lf 11544059948) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 7896026214343152943150) (lf 135802505339063) (lf 135802505339063)) (node (lf 990909030104334484) (lf 882790749182656534) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 9002947938064399990804) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551816850382935736334) (lf 963886874261880899) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 8855446060660679245876) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1130538759554515012) (lf 14832804045) (lf 14832804045)) (node (lf 1729450434148171840) (lf 9076590809066900946982) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 1044936280432230564) (lf 1080969471201902620) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834058006599) (lf 117661166649416) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 134149546344456) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 9003056057440805912656) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 11068316684945203691532) (lf 14227767324) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 1117009263874179150) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 7674512144379207122956) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7453250302387237781643) (lf 89620801110044) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 5436465225) (lf 16845471756) (lf 5436465225) (lf 5436465225)) (node (lf 62129454063665) (lf 107761669537806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 864791194952532022) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 11677581358) (lf 8120639543) (lf 8120639543)) (node (lf 999917328870719638) (lf 891803996086911014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 7674638250666331865110) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1351717) (lf 16644333688) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 116560447045686) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 1130534363923857512) (lf 876645) (lf 876645)) (node (lf 3391763) (lf 9002947953457562779696) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060971) (lf 95668115193886) (lf 61026184060971) (lf 61026184060971)) (node (lf 1044949476249747652) (lf 131955623329876) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712016073) (lf 9002803818478277361676) (lf 16712016073) (lf 16712016073))) (node (node (lf 3154370575) (lf 1335324) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025331) (lf 7527172396562072010796) (lf 134702591025331) (lf 134702591025331)) (node (lf 131955422757064) (lf 1130512367651176462) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577880275) (lf 7305649324896429572116) (lf 16577880275) (lf 16577880275))) (node (node (lf 963857191810515078) (lf 12886237248) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499763) (lf 7084369478396991160372) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 936845489918836784) (lf 1810643) (lf 1810643)) (node (lf 136905775456441) (lf 127553416003606) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282355879) (lf 864785690750451740) (lf 12282355879) (lf 12282355879)) (node (lf 12953526449) (lf 109964048269376) (lf 12953526449) (lf 12953526449)) (node (lf 1925315) (lf 78074452492296) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 130854232637496) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651750) (lf 7822320294045380313118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249052440094493458500) (lf 85221681618958) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980517069) (lf 9002947933666353479692) (lf 16980517069) (lf 16980517069))) (node (node (lf 3288457225) (lf 13087522846) (lf 3288457225) (lf 3288457225)) (node (lf 9002857885867424645268) (lf 117659287601196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879364) (lf 828743703551475732) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576181) (lf 8560117993903508357140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 253979) (lf 13690830915) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 9298059832039456702516) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1130534360702631992) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054572732) (lf 7305739405685070168100) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15637733513) (lf 963869282075574300) (lf 15637733513) (lf 15637733513)) (node (lf 117111747322053) (lf 131954281152576) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876165) (lf 8560081958509419560968) (lf 1876165) (lf 1876165)) (node (lf 3506477) (lf 114362497499206) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3162487) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 9298239963929923944478) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 1130481581190922252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 8781325797102559870990) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 1008901980485607470) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 7527136368864564609070) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653250196) (lf 16845553686) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 134150351650836) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546511) (lf 1135023662652096579) (lf 10671546511) (lf 10671546511)) (node (lf 8389107765) (lf 136351522422836) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 16845946950) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443))) (node (node (lf 1044936280432214152) (lf 918844280247222300) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217821732469624815622) (lf 138551887888456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 6051171644292049518604) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 135256305746036) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 1117024657037197340) (lf 11611234469) (lf 11611234469)) (node (lf 99135754491495030974873608) (lf 1080987063388209230) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789404873) (lf 9002677717688710758412) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167620109) (lf 100066497314844) (lf 5167620109) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 7527091331768779194412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 698139315632504846) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 114358739402766) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838725143) (lf 1135007172595253302) (lf 5838725143) (lf 5838725143)) (node (lf 106115288719541) (lf 116559910174766) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 11141341222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147509) (lf 9076590800270807924758) (lf 8121147509) (lf 8121147509))) (node (node (lf 12148121765) (lf 16912449603) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 9150593966940080570422) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 1130538762373087342) (lf 942147) (lf 942147)) (node (lf 3490073) (lf 8781695110963702595632) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 9297969747952281223198) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747592) (lf 123159664394326) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925323) (lf 8560117989505461846028) (lf 1925323) (lf 1925323))) (node (node (lf 81605370723245044522893318) (lf 783715955963707422) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134702859493557) (lf 918828887218683948) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 1130531059349127182) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7674593213570546450452) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 954873077803057219) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 9150404814656219037748) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 1130531061630828592) (lf 1827027) (lf 1827027)) (node (lf 136905708437688) (lf 8781695096670051434518) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15503515783) (lf 1080958476085461020) (lf 15503515783) (lf 15503515783)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 7674737355146901635140) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 7896125284738862252062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249052438445024641036) (lf 1130485978969063432) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980418733) (lf 135249326424076) (lf 16980418733) (lf 16980418733))) (node (node (lf 5435924489) (lf 900814494413422636) (lf 5435924489) (lf 5435924489)) (node (lf 65424767508503) (lf 9150666019036560490540) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509764628) (lf 1130512368053829652) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028021) (lf 107762072190996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269907) (lf 131948912164931) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 112162266251316) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1130512371275055172) (lf 8389369941) (lf 8389369941)) (node (lf 8389533793) (lf 8560172045895129923620) (lf 8389533793) (lf 8389533793))) (node (node (lf 12416491657) (lf 12080021532) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 918844280381472840) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 107761266884616) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 130855172161606) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490004101) (lf 3342711) (lf 13490004101) (lf 13490004101)) (node (lf 16174686383) (lf 138549069316126) (lf 16174686383) (lf 16174686383)) (node (lf 61028197556295) (lf 698140415009931276) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080995317913796782) (lf 7305649321597894688782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3557007381) (lf 864790095440904244) (lf 3557007381) (lf 3557007381)) (node (lf 135801968320663) (lf 9150449847353957941294) (lf 135801968320663) (lf 135801968320663)) (node (lf 12617996332616565440534) (lf 1130538756467507222) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798705064518622167094) (lf 9076843000750429503508) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 15101075615) (lf 14362632278) (lf 15101075615) (lf 15101075615)) (node (lf 95509714830349899516968988) (lf 900819986267308086) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376054863) (lf 1130537660177088582) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 9002839867066505691184) (lf 3514795) (lf 3514795))) (node (node (lf 11611234443) (lf 954875276826345500) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 8265096220299510841420) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 7231763265011608305676) (lf 16577847527) (lf 16577847527)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p31679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd227bc2db225110061e285fb085a1002279c4f30a6e13da8a9c039010145461c1822e87d30f0c1f4514f8a8e150428a47e38fc61f128a6c34d04a9452e01b8080827f04fc062514385b606d215ec3c30086450a15ac2bd056a0d9a86dc18d21b545260bb80c6a28f16c42d98020a28b0ef417085f12252447e88f8816a28711cc1f351418a0e1542442c2310191216e126821d0122082217dc6b506cd0bde17b82fb06cd1686442885b0b4121de4418876a27f022c064421b807e023410d80a8a27b063402990db8be6436a89dc63d0cd144e61dd802b07a544de34e85f70cfd44d627c82d9027544ce3588712a2631474332512f8f221ec2896c20506cd44ae0c685f305c206d2894c18d0bea06d2893c88910a21632892c2390365448e40b911f0365448601f80b290cb21943e7511f909a1f3288ec22708e602b288dc5ff0e3644662da8684a22f185c1fa9115a17e2172889c23b036514762da86ee8a37146c29f851ca0bf01d482f511189821462887c6b10bb616f2805c3c32015443601f90e4a2030b8488048658ffa2194309510b876e06022f8c5f109f60fda184c60500d2100a183c30706a60c22859c18b2165442637782970cdd44060c69100a20f063416e81b5218a18623c4c87b0f11441600480050269440e0028136a20317a402e81b48e2f1ac439a871687fb0f141fe42d780de1002169c2d706960b4a54cc42f0ba218e2547c13d16960dec547413d86e20dac1b68a98827304f400881388df303cc08546f38d961b1c509466f8df2169c379466b8cde169433547d590e21f5287fc6c70d922f2a3ecc8090fb143f62f38616a1f707ec12350f98bbe06aa87bc2ff05ea07ba271c4e30aa143d61d18300a1db43b47f350f381e604da877c49b21dd43c63988ea4a1df02ec3398ea297f3126c25484a317f143b67f5872f1f5d43ae0798110a1d318f43364719811602b238ac7150b5e1c620e1c1910c0e070a230c39f08c1439e1e185690ad60faa3f8c8810fe1439604580aaa1c7058405550e189861af243ac88510e9437e04580c6a13b42747cc50dd832607fc01050db85ba06d286cc0130b79435e2fa83f5877a0fd286acff70e5e3eea869c3bd00c20fda868c29306cd433e3918fb4a19b011c08650cb8322180c2de50c99c5e03847ba50b180c642c23f2c87b0fc9431e30a81b3218b1a0442e47e391061f8a419d0bf106542460089090a18707f412a4ce59ab20a9c672488b911620e64408838a18316f43a686b70aa10f461dd83d09c2b00b401a8e14a17f220c409419b8316066a85ec065010142ee12a867ea17317dc31c50b58e9a42d285bc3bb0b8610541e850b58d661542859c2a70b8a00c40ce50b183fa024406250af8dd61d5a059c0f3021902be0578007016542b62b783d708ed42ae0ab8399023a05ca854c157073602f40ba50a78dce1b542de446183fa09e412d445b88b6149423050a58b02055c08f817121471404850c77b0f65427e5e88c490ec2313208ac74b0eae1ac42ea85bc821f043c00481148eeb011c1f2477380061dd43b9440580e610123cec8810f3910161e285130c0a101284ecf7d0e523e7284dc5d107c5426634685e30c31139e2e2819a89c313842738550a12f181c3a050958bc61a2430c509382ee04dc848c017018d423e14d8366a11b0f1421485fb0805422e1498302a10b05dc84280c4a113011c08850879f5e3f9c3948feca10b005c09b4ac5910621724e0cac5140602844e050838786063c0248020a10313042a8507f8bae11c41f5486990ba220c434507d998633042a8507b8f7a217a83cc42320d941de2ef804907cd203e426880ea0eb05dc09a801701891ef644287bca0e705dc06550718852418e2fd906c8f8705dc83147798ef21f0a04bc161012d41be04f80a1137d0ffe1e283fea0db0f14200505f878a417a835d039195504fe00b813ea0d32b943ad8ae6a0a70e7c1dc47afa0a61eba833c48720cb1df43da5063818e005c09a50618c7a19ea82fc609080141760c881c2a0b70e041dc505981ee04d282bc0f3026941560fe827704b5414e449884ea0a315bc277504f8c0a41361e28404a0970f143048404a093064430481c2a08f15ac2568476a08b0e0c1dc482f912620ba420c6b10ddd1fae2b584768f031e043f5480d910a203241ec893107920c63c888508efb1df441847d391121f4a3bdc77b1081410e13e83b8a083203c42687c0a07f1fa444087a6a07b0cc431b8740a0772034442885ea07305740b080c6a06f18f433350358fd22204445503388ca1542818c1fd04ad40be2fc8638a05b168c389502b8b5e16d433d50298b46169433d5027a002223a812c5ff0e2521be3be886ea047064c0ca8366a0431f14441880aa03f112c2a8501d869a095a806c3912019406e3be878f01d11e96400879191121e923bfc77f0f2140660cf8387045d1f9e44487e6a02f0f1c1e48550a02b0dec2b38ffea02712fc280501183fa0e1c1b3500f82aa159c0b347838f0620f4280500d851e0b92805c5db07d11a0e3dd868191061f12066c6810b5a1a0a065c0cb001e0332403c781100d1f7e43887de8fb7224c3ed5009898213c2443c889110d401e03180c6a00b1ffc801c8930f5d1ede42b87b6a0031dfc3d54fff82aa02740b48ffd81d23fee3d288890f192b1604e809f1589) (ReplayFast.packedGroup 6 0x39e475c880d006642da73cc4511c53089c0564e278b861cc40da4e239eca035471545ed9d023d942f681cf234937de2e0872f0c2d1156017845497cb1cc42ca45ed8bda3a025bfc39d0c370ee41a583008bdb17b430d8df71eca2dfc5f24be78b8e0f4a5f2c1eb17ca11ec7828be701b63d025f3c05b219e46747a44be59cfe39e25bfc1e90bd92d468b7911f07ed211e09083f68e2f1a048b745ed9d023a0c30d8df71eca2d442f6847b1ec117b65bf805703de036c7a78f4b1e82179c2f690d7232e211c7a882d9217e3d5442e85ff0e2e3d4c2e086930c292dfe784847b233d2d46741861b1bee3d940f28f0300ae2d4423d8f631e8a3d5c2f491430d02217406a849b232238a25a8c1e50c3637dc7b28e23006e02040078be502422dfc71383a5060205f4149858716a22f9c2548be905120a145d6887d06323adc86b8f429d6f3d5c0a18eb69c4f060414180a89c4703547118e29233a389a781c1e51eca3c247868f031e0e11ec8cb90d7217e217418b86930b29469e01e900d8ba20f9a30dce811eca186c80681e9234b036c7a6461b8c36468e01e91869e0b016c7828f02a3431a5c1fa91150b29467e78180591e123c168678f04a33b0b6c86b519b8a7e164a7ffc5f90e66455a30dcfff00d222247ae84151ecd18663dc85328b2b186c2ca86189eb713ac8054e8380d20ffa441c729110539fe03488889cfb112c04b4e258eee1f326fbc0651bee22247b281e91c4a39f423d8e809cfb39fc73cc0db1e9538966fb81d7217a0194004813b05b2389444480371eca39f486b8e231cf139f68ce8e7e9c4b01946fb8889217a00dc01e8f651cfa07a47124e7d9cfe102473e4e2581b603547124df7a17a00dc01e8023001201947b2813b05b23d6c8cd919f1d0639fc6fb8e7d0bce1154405880d0d02217c89491451cf21a5c0e78e7aa33f466c7b28065217a00f401b800902760b647ad919d08f6435c711c0db01aa38940e78e22a33b0354714519b80ca0ffa8c9d03b22893d7e86291449eb70ffc7af8f63082a3d6a8c8d145057a3d6a8c0c5e707e945b602c916ca2cf17a40d951458b86185286bd0d72247447c894445588aa42da887c7430d621d027afc40f08123d7a883d1931d023d347a390cf8bea08e440cc81921ad431e2eb83e6a173465c2fa8239103142be8158710a10b40a485c50758bee4182806cf61081e3d9a40cc8190f9e06ca7ffcf6108123d72449c609080522262fd840289d3405c27448838bd2441a440c3791ffd21f601f918090e317a4863486d8bd2459a2f6c5ed2245219e035907490af01ac84247c380d61f0a426c37b0429212e1e191908ffb01c43fe48498786443a423c061228917c61de85f089ef018427b48458e42433a273c18b09cd20ae3a590ae82cf05540b3416f82ae05ba0bac15702e91d4e3a38752833b062c0ce416982aa05a20b5c15502d5058e0aa816282cb05540b243d587760f52404c30f201905ce0ab817282e3055c0b841af831a06ba1fbc3bd07ed06ce0c681b2836306340d847b990121ee23d6c8090f591e8640487a08f2720243c9408990ae0222414c85710551e7e42b879e8eef21343bb4817909a205a412c8711051207e438881e8f1f21c43c7481d910220723f4c8810fd11e5644487948f0b22243c2477191121dc23fdc88910491e5e449879681e3224c07847ed91261fb21bfc86d06fd1fe6436887c8007220c001463b90ce18ea299c84b0a651fde42485328f2f21142994795908e14ca1bfc7fb06fd0d1e3fc83468f0b1fdc1a340f18f2a03c23b8c79701e102263c2808880071dc400147778eee000a8ccc5b50ccd465e2fa806108f60fd28cac60107f944a6030912886130f1418442d7878a0b5a87cc18f21f143863a690e0a1af018486b4e1580623852854c58321511dd61e18774a0ff0f0c83f509b8786426a07dc15f01f51af63a686bc8413064c104444f878e113a0d5c18f03550f961e183e487d70f0c1f547578e961d5a201c3c508050a7e0ca829e899b0f24266417d82ba05f21f3c3c307cd0f8e1e183e2a2bf18148af485b8326216a824c075209141de1e19076a327016c0308e78a32311b41f3518f86b60d54181518d898214528bac6870cf545660329158836b17a40c6917503690aee15d8366a317109c83651898c0a41b28c3c06901014616034906ca30708b41b35181821645fe00b80a8a26b01a4562c60120d9204e31e866485fb0bf40bc81348f8b179c3e28ac521f90af62eb82bc8f571eac1a388570ff11ff6079917e8f9f1ff43e747c5831a0ef43e28813036a44d41fb517f85fe04ea8bec03921790bae1758366a2f7018c0405179800e0322863c18d04761a3486351778d621c6a8bad0c50c2d424e0329092a2e7445430a5171888241b241bc889106d1e963d283ac89d342d42a880f90999138e27484e287a70eec1e9516f831a06d28a1c18d0bd2450a42dc64110b545561c48366a24706348aa82412245444e0c69112a2db17a4892516b80de41328b4c5c30bc61a3430a51678d2a1862893d127106d45962e0872b21f9458e31f8550a2c301d4825514186560622286c50d2281457e1e280730a26100a43dc3a903011e1e441878690d721ec435515d880e02028adc177026d456601e80808feb224c3fa8346a24b063489251578d621c428aac5ed0906)) (q (ReplayFast.packedGroup 6 0x95469b8cab1a66343c6a08d472526090427d8b0ca54300e4086529f806a4a768d088110ef2066a94dc04308da438a94cc15f02c2064403a80209e9f00dc05545ef8bde1a2c20a8f4ea52f34dc6c291131a354a5669b84791a654a4e23e847b1af54a4640083aca51f05740c0528d82ba060a229c4530f2d4a2e64a928b1a760374635528b9a764a240318c9501a632ea944cc951a76034c81c8cbaa503358c6c6840b1ae924a61d58928a4c3175c01e843124c131d604f80b918e9222e081888aa26f18f489b527b86c20d5c940434f869e14f431c927b03d94a1e81c907ca50b358c20b8d80830b0d3c1ab83b90a7a15142c9815d03094a0e3678756a503095c92b527f869e0d5c1dc527d8656043a93dc7390ead490e0229242a4f331ac93bcd63081a35d293ac4191ac549ce300867aa4d7175c9355271a0723292937c5b50cd949b602386f8a4d711ac89d526980aa0fda933c63d219549962eb9260a4c7170c2e28d2f0092340a930c46b07cd497e36e8756a28f057c0b091469a2f16b433649b99372027c55b40cf996a033c68b525d81fe338292dc16102ba033e12980cea4b30bc4882525782c2057406750b9a0720952471d0b909cd2266471809f1131495608f8170905715c41c4882aa4a7028c0b452518c8e194c2de524f87920f1428b524d8bae1754276524b8fe2200a924c74f0c861542923c55b23c9491609581310041490e1659228a483080c12d523f8aae483291ec6510c8a16f2374c6d70dd216f291dc579179d48e62d785a30de948de22084390bf6413291ac55b245d48ce3c98858a463187c1fc84368433151c2a085188427086419c8212a45f0de404e81689f8f3f1c6f3840d1fb144ee34f913a9117157c36587531116484a916c63f089d484e25f84da911b158c4469212a4570db41319226a45317740d5425d8c661d0212cc25d06aa0962913c1fb042948960db8306a447463c12b52218d960aca07dc4c901f5487e29b8518a43b099c0fd80a30429486e8af8893060548661ce8366a42f1d5c8dec5d5237a19a2123c7e1048d40d63c287ef05c51f863db87e0856340d41585215836e095a0b5c7d7200205aa909c5630ea5484619e82b2a41f18cc0fb520d88861172905c6df0ead482629484daa40f195432485bca40b18f42ea8664a407067c16652018e1614628ffc29305a147f63be848aa3f71b748fb51f98bae0fa28fbc38b23eb15b43ab51f38f5a20ea8f8c19f059d47be2608516a3db110c24551eba0ca122a8f4c5ff0e21479e30283fca3cb03fc0b351e38a5611728f0c39f04b50a9609082e4842f0a9410b51dfa3aa11628eec3730aba028c8edc10502d547668e68148a3af11748eac8250f51474e3029184a3a3113c2a8488d911a473e412845ca39b1e443cd51cb840219928e4c4f109da471e02390c6a38301148e04f11836e09526e7c07307fd37063c787b480a301446e7806100be37026e7c0511b9e01746e2405180a2014c02a8f109cff10b473f51c58bea06ca8aac6f50dde0a4c8aa51c38e3a16527aac06d1ea904fe0bb806b027d470607a810aa37f01bc5624be789aa2f9a5a8c4f905b22d428dec5b50de946be2ef91ae95331a8c54c51bb86ce1ad635a829ea3731a548a251b78b8a083a8dac5df00920faa5f2c68717c946ce07a84cca36316d42d286f4a35f01241f451ad88c61542425c423109546ae2e191aaa287178c34584792285452603591489eb7011c7ad484b8086212a8d5c3d307a2157425f91a988ba20943fb44258ba21092889c5ef2225467e154919ea34b01cc83151a18b960f428cbc5fb232d467e2e4819ca33b0a4c182519788520b5a212c42507cd464e2c58188a2f345e404051918d2e103c30a51738812388a8a1d17307e9083e016820f0335445e01982a70339441e02e82db22dd3d8e7b1885ea19f14d428c50b98f7a217c30a50af80760202825c5cb033641041e9440180d210027b1c7bd03393d7e21580809eb31fbc17248198bea018411d8479103122162fa80610d0222140d94f5584a6180c82e4f4fa32611527a4c3a506093a062f3885f10ba203485f90b7092a0fd22f6c6cf0b79015e740805703ae015c0e985ec8413088432082089e1b0e741dc45ed9e9217b47aa805b1eca11ec2038f0d1e9d3d5e14982cc9e933d247b04f55839e015a7a9c4eb07d53d3e7a68f4f1ecd3d462f385c3222d3d3e2f391a09e9716b43324f4980ae019c8254209811a08227a3c3810df1184681d86109e8b17fc8574f438dca13b27a0c4ed02213c367b387311eb13c262c385929e0f15ac2c94f058b16060a5c5ca63023a2e2a781c06521e53ae6300904c9d6f01748a14e798f2e1e8a02bc5ed080e015c21681e91e8e3d947408f4d1c463d8202bc0571ecd389e2b484ee9c47016485c40579d023d942f68057080e388c71385ed080e3d947a68e7922d9388e20384271c463d1a713cf4508f6441a711c5e91e9a3d748b686971ebd015e7b38e811c4617b47b28f4703ca3adc7ac8057080e0b6c7138f5c9d6f079420384271eb2015c8a18e798f9a205c8cb8f609c473a0478585ed1cf210dc73c8e230bda3d1c03e807f080e3d947b0847b21ae0b6409d8017223939e671181e50bda01f403f8407084e3d647b28f671e8e01642f48f5d0b86389c16c83170276185c00b80f310be) (ReplayFast.packedGroup 6 0x33be2c0811f02e5336e138888099a70a0480e83b899830e8c7884cbb8ace05a265cc4a301d132d62b2809f01d21e2c3c690030ff6478c0ba4cb180da070a655c58b030d11c604f816888cf010411581aa85d3119c238855085cf0ba419e82e6994f160c8338170994b014c8b34c9f808e3d4a62dcea90e563a92160c15f02c20b0240ac63d24e51de62ea91308cff1794390861688ff01848a14361800a41b20c2c2db0369033e2358664804b009463581852512057486f81852512327c33f80cf080e438c239847f02c202a410584511a1e1de40a98360830b01f4067d28b193e15142a581611a1e02a433f82bd0416033c8a3804d00d2019c03180650a2e015c0c292810bee17e440a8cab19e906160b080a90416438c228867f08fe054c62d40cf993e0af40c280cf0101054e2e5929e819f327c87181610152193c105867f02a6343c026806900ce018c94080cf102a11fa0c2cc9f1a1e07ac0c24ca18bfe1a1264fc005006e4a2262dcd5d1ac2344c7118cb088ff340c697803508fd205662d8161015208ac40a4c5b8a9e151429e854b1a4a35a46c28d7b22e641f240ac3610ef20d3c3dd868122264a5c06d8ca68ef3358406d8cb086c33d9406d8ca4869f00d42e5819a82a7058405480278cb602aa012d28b004a101c15e9285069e343a012c34f004a343c9454025804a34ec01380e31ae1033e1b083572175009e945802702a61de469d40279a7601bc3bc4025804e009464a834f004e00a40158815019e341a40ac34f0cff058440a4027869e4a2c6878027251634ec33f877902ba238e03690de8cff0d841ab815d04ae032c3bc4027a51634ec01385cd0c7a1a7447186650cce11bc1158c5b08de17dc34e863d0cfe08c464f82530ef3038c3bc4c9f88de114402a80e31a364ac48e290212341316e0718f6491c74a2c1a781610156178e33180a88903005486c447f82c202ac0548451041608ac68185cb253910be2179264869f34ec013834f08fe07542f18147000a4a2401f84808bc7035c656447f800a054c944434f869e009c62b800524f6035c653434f800a009c0d6834f08fe49ec06b8cba88ff1a9c83a434f800a4a24021847f24ee06b402080270b9a01dc2f184390c7a1a742fb834f11c5315e34e90748bc706b4002927b01ae32d465c8819198111fe01380770bc606b423f80e31b01238e33280a70ccd178e0138d1f0bc607540a38d509023172c88b45e3800a4a2401f8ce088ff17ec0029289008217340af85450a9605743538429211a18e40f68737065204d428c4027a516009c20382bd24ea3632160c18f00820082013c0271b19033e23990e2804f009c067928b08fe178c16088e3078a4a640218d6285834a2c067847f078a204494c8043007e01046978d690d1a0b02408d28b019e009c23f85e302be058462d908318ae3d946c28d371a3617144084c5ba07234bc06b8cb098af175c42545e3a5620014871447f804e033c945847f000a01bc68787791a6d11fe2f18027019e11fc471cc5711c640e43bc48e386c20d5c4714c5786c20d5c69b88e3a1724a9223fc5e30b86009c945807708fe34dc687804103e111fe81c80d7194e11fc408c05310e1178e06783c525164a6402085e300ea01dc1b0835702ba40e412d904903ee0c940c045e380ea496c2f1477981ae32e22f1ccbb01ae34ea240ccd301ae327a23fc54f0a8a14f42a59286858305746838cdb0b8a35a42f1861510be1ef485981411a964964677415382ba437a013c027000a038c06c906a804f009c945815302c2038c3bc4153a1c64a2a013c0cf078a4a2c03b8161004600ac01480272532054c23980b10456342a0a9cd0719b6176411581ab058207d2067d28b08fe054c06780230056038c95940cf82c2033c07180ab1a1e02a4471820b045620442408f6491c7114495592b0902b08ac05440cf800a00fc40a80af08a2033c40692ab01c64ac240ac041007e001410580cf0f7a139c06b9270819f033c0af815d102a035c47185e707ee13e481c8137193e050465048e3a07232d2067c16102ba0154029804f019d054e699805502c24abc0b0815301561de668780a908a211cc69b820b045634bc85b8d03102212063bc84e682a7179c62d809902a6010c02092631a5e340c24080af0416139c3dd87c1217e203c1fa83f707a2110c2bf8495235512060218d2f24c6179c228846f07a234dc4058e81217e451424d83f488ff4a2c03b88e31a66350402a8481004611fa240cd4102c202ac68780a908e64a5469b843b0cb6351a23fc5e718b602640a980430082498c6978d03228634dc23780af0416139c3dd87c1217e203c1fa83f7090211fc8d548e38a9e151429e854b01ae038c68488e320fa36149568d0e91c7179c3468c572562438c0578023008601041058d070b8a238a62bc5e700aa02640a9815d005645a42e1885f10ba203485f83d107ea0fdc228848108fe438c8d5800521be315a684cd7b1ae211bc687929b015e008c0208d5d041634248b4907b09cd4ace87192b188de11cc6b052af804600ac0148d2f1a0611cc11580b0a55b001481c48478d0242fc4239128a557170c1e852a984621a12953c42324c94a8e21192a2a54b18f4300869f0cfd4a8e2359076a527089c23780ae9a8f1a2c5f44d0f88de438a655c545022e152c28f835706c2))) (q (q (ReplayFast.packedGroup 6 0x3a7c72980d11bc9307e1688045059d2fe625c8e3317f2307c60540ad801e001405652c1873e410a828c01b001a02a2084c3e1021241428a0d1050101427e88290bc9c7f38fc8a0800304fe427a943c3f9087d450671f827d000538fe8a083cf065e38fa8a0c32b1c7d44b6260912587ae4142471c25b11c6095a87ac06321bd43562ec8666a17706ec12c4e3f9c7e0622840c74f2259093e12790f49cc302e424d87d724b539162d68666825f04bc09480209c7f000c6d9c38120a5369e6d38e450e5e39826d3c7230e4238fa5e8c0db1cad2c961c4920a963315bc84043cf879e3132587cda71b66034406c8e32961304047084ad9816a4b0a001d14100050a9637e82a48fb713242a84243a0061f6c0b78243022e06b41804a878c6e0202507c7b3138f1e740a648f7874a4b0247ac47d1bf920a616685dd05a11e1e35f874288b718cc39e43cfa1762f42109c29321a9048e0fd824681e31254892408783de07dc033905c8007000c50e404f90521172001d30b00062b641c489c710561d5c2b98a0f15b9000e9858a87161e2c94138809d06f223dc47a8ad90712271c150882b0eae2c642a985731a262c243d187a909461e3c3ea882519b61174076845b042a084c898852f010e013c01483cf0686065c16982cf01fa0a4c578819d0f761e1c00180bf024603c2587cad91056195c5879287141f0de404e826503f649ec5074b0f938e2b641c487570aa6195c415930b150e2c2404e8a0f0f5220948988b0e95b32b6450e53278bb240da992c13325c94c8e18a83ac95b32b640c4505b80d604d256ccb2920b64a1c56c8c4ca64317f482e531f8b1205f2280c52f0a014c463188742938f062450e89c70dd64c2c5948add262202741bc81fb04ca49ea26fc5610202137a98ec4a701d94c6e3d3879d0295271e50e8c4d138e416c9438ad9813a07ec9858ad9216e1ea43ea884ca0b70a2482d53198b1204cc0be505b83060e8482d53178c0a1c4a4e3c6bf2616271a98ac3971741091e3398246a627125444053119a2630c2507c3791a26283a943d30b15b92c9e303871295b309ac1328ad8938f2c9c4e392870ace0df496fc7ad25bd4b5e04e92d6a61f14a441b84daa61b125405d80e8a6174bf40c453098dfa4c1e25f8d078b02341a982cffb01d947368e68150a603158498053038ac20dbc980c10102cd4bfe031806704a94bf61c392fb85064be619586d38da60ee297bc56102a247340b252f58202484a979c39f04f20ee2978c5b10b6e19ea65ac4a319694bbe04f8164a5db0df423852e3a5c61eca975c37d201d4ba630e87408da70e840c14297898e1c0c3698296a4a702e49294de188163782973c32b07714b961498300a5c71e740a752e18946117296fc8910ea5009e013822e9b6736cc6fd80df1d15369e6d98da701aa374a96ec06502694b6e1ad822ea5b3001c06252d799763fec07252d5a3e6484a8ecc37d23b2403a15cc2b906cd4b4e3f687a2a5a3180428d52cf80ca04ea966c037045d4b2e41b879aa59338d46ea80d11d194b1e2038616838707dc0f7806703854b1601c82d2a0230e9c80852c3822e05f2960c70b02660c1295fc12105cd4af624b80eaa56b03f495a52bb8172160c68152b9852a0b3a95bc35b05a94ad604c8162a5671e940b152b1a2623082957c49b255d307e24a8c1ea55f456c05c87d6a55b44bc23852a5a02e045294fc09f1ff94a7624d80e8a5330dbc2385297872a456a94ac6370e85406e1a982cc84031d3c100836683530e1c0d486e3059d1f5e80d87b48eff1dfc3eb5287950e42dc4e35265a4ca2a82942c39b02e948fe061923ea50307ec132837b013a42dc93dc7a924ef1f5410a5117816e0e6c88b5275813a42dc915d22b24e31f543d45265a16e2792931c6ef05a1496e2c190aaa287158c8a15259807e043292ac1f906cd494e24d80eaa47f03040104297852e1af28f8c2950041091e854839b048d343e0338d0ea3cb06e40618258a38b459c002803d209a10fa8d5c0430881469e31886ac97ff0f0c1e28436941f283c2388bfea3430d9c81182010b79401680283aca323010c1f55173802e04ea35bc6b70b79459e220843700d241328adc0b90b0605d28a1c0a1226312549065125814203a288ec68322dd445e2c08174a1f302dc86cc11d02dd43561d28366a1771d7462550b9824e16040b950b78ace48ba851c7050e1216f2846c0a10429420e41487d6a0f718c43a04f4985263d22835c19f03ed412e33b86790b793a062048e8099a70e7c669447f881e11fa810c5e723213d462058f509a1309ec684467f8b8219fa445c37711154076248923e9f73160492a4f5386ea4792788c38723e1388e035915a9b0b00d48254d81808644723a4c059224903c60ac80f08c771d2431d477182b21dc2044c15b011135ee1bc8d4699770df465d4d7180c247125f3c03317cd17c602f85f09ad3435439087291f71119e2ec8466993f176c64f4d61878a4a626aec433234d224e03a88929a97012487c4d478aca494a6a0c5650f4a494a69dd077057a08ba69bc55f02020df40b34d33836e43d2697c7050e124942692c56b1a3f12c42c94d1b86da09b41d64d138ac248ba238c56508e1343e03182589a1734242de874d052e4042684c1bb0cf240c264bcc97192a1542683d0a302e5340e0ba8dc101d5) (ReplayFast.packedGroup 6 0x283c67753838d9245da9c0c11f25c54dfe18b814ea0834104408537d8bba1bc2754ce910e5a3aa2878d0f11d21403e192832b053d120680784810b794b6603192d90101463e19481b7231e33029bdc5d9035503de07b8366a0b7405c82d42f99a8e4dd207bc2f901ed20261c88808a6f300dc8725315800e4c529bbc007000a031a80bc0170022031235bd0170d6e154265ac39b016e32d2240c4810036031207bc0f726eb1ae414f51db86ea15848ed53738baa1bda5cfc11d173d4dc605b8d02a6df1624888536d8e1604da9b5c38516530e745945369851e45da9b3c38515414d961b582b2a6c70a649a045c98b92066a9b0d26103e14d76381935ca6bf1c0c2638514815b02b48a5535d8e0e49429adc23305c5430630290c0a6b31c243a05357893a03b29aac10324252e861cc8ba0a6a707ec1b98784a6a30ddc3a9534f8b5e44629a0c3291a651dfe3bf8214a67b1f9c159533586220aca958c6250e814ab685a86f6a537071c1174a1d83422872941d2ad22b5497e1c59282a44f0e2c1b3522186520c0a404c30f101145de1ba8b8d267140fe8979116a01f006400980c49c4b024c2274d47802e004406442e586220b9265cc6c9242530c60fc822e981b40fc7a94b7186ea03fc5b88f5296e700fc0854a1d814e08ba0ccc19903111dbe1ba9339207e4882298c6bb09920a7a0ccc76f033214c40018b73143a0dd43318c0d0aca027c23887a9104a4ac2298c00316e60e0c50e8c3117420c449a5853099130a6c18144cb89961af2626c74122ee1d0a543ca8703d9312e3a6829d06cd312600b80090155311e00b80aa98630e0c13b9344985f0e0c9a54c2184d632e2605d29b09dd1dbe0c1876f03112fe60c7819103dd2dbe385874096530c9c1dc4aa18ae2497a3b7caa10ede287254bc443092a122a3b7c19907060a0c5b783a10ede4d2454b820b06ea2fe45948ba118963084606828f01fe02ec2388565013e110c24a87a90f4e1e3c41287e901ce116415982af00f61b246c24bf98cc606625c6c10526692e1e272810e8edf000c3b78b7296df0664578c28315bb0e0c9a2476f943a06641418383268a0e841dc8331061a14c607f8375189a4d0481f900e8333066456e4345870a4d12151c3bd1891085e3c88162841b07bc57881f48333062450e8217244e000c5b782a316e60e14574830d013a0de499e87a70fd24d2c0cc8c4b01fe0cf41bc82b30d7e1b243ab8571186106661bc809d070a195c99e87a70fd21ea44128ae9061a1a1c1d487512696083429883450a4e3034625876f01fe225415982af101a117c22e85c90d92066424e83d2841b0a041c2934506f2027432b933d0f4e1fa43d488250f462ba418680ff013a0de40aa8b87051e08325c3cb87171a2e762b291308547085c5b78657015e489c0018b73013a0de499e82a3067e3892151c38515d20c34140809d06f2000c3d387e905460d0c07f82b31c221afc08785710ead0a8e3d487d50f4632241bc8155054608443fa4b6f86f2489c1cf8217070a000c9a78bf904c209c49a283b916de302c5ce934b061a351c1478c470f4e03fc3f482b30d7e1b243ab8571185d2fe610b9227269e02bc04e827d17f14d3e1cf8385013a0de400185730eae1afc5b9827d268a0ee45d0830d051e03fc99a8162a69b0e149a5c39f04fa4d2619883b8a68f0e143ab45ed8ae61d5c325865d0bd94d161ce832507714d0e36482b2a63317ec2de5315800a0322989c0b524cb0e9498c522981764c4a913d22715b90a8e1bc82a2a44f2874594809d000609945b981fb1c4b0de407f82a3a4f6058a108c2a3042131260308e251ae1271e4e38cc0973f0e643f6900305c605bc0d680b504a9279605c8fb8938f0d6c6994217842e060a4dec9c70f4d085e10b8188909b0e4468d4217842e3132106c2af041a1fd210bc217137a27944268a1c95e300ec91449e58742279256dc265244d213656e90b70f521f5404e8b2904ca07ec42649d9836e463c4ec922493cb09f41dc834b069a34cc4ecc1771981085e56e82170006276410b8adb06f62bc44f2926504ca07ec04e927a95b70a3c10b8b29262a07ec50e837b0e8e05543d590b6842f2b7410b8aa180062dca10bca1d042e0c445d04217954226f413e8217013a000c07f924b04e231223c3c20d068d085e85b87a90faa0274319878725be0d0c1bd82168f0f42dc3d387e906f603fc3c382b29543000c5b99343152f0c4418d8b9e937b0c3419883252686000c4de8aa1152e2b6c1ba933b01fe0a3c3639334a687000c5b98a1d06f642dc3d387e926832e84625828f0d8e03fc159533f8d7e1cf26d4c3ef1b51476614d86d121c1092e125918e849303fc8ec424584920cfc122533d81fe058a121c39b0485492e718887d1d8520269258808a4430414910533b8ace3d4a925d24b07591b863708742a6730dd42b0810502cd4a0601c810aa1730e6485c50538b461bc25b8c7a70fd20aba574c28120a527665b889d915d24a0454b5337851e159c07f8f53266b40fc159488f911e40047a953338dc216f296fc56706fa4b7c65d53318856145a997c019001602aa020c041007e0b32996c6030cf54cae2e2819ca6530db410a400383120cac0014dd79ba61a4c6eb5043a1be01bc031843a9c7f0014086400380060e7c71f838920854c2e02382cca587)) (q (ReplayFast.packedGroup 6 0x16e0f1805b0cfa06bc6bc467d80b6078ca0c868103be35540e48d2303b634fc33e8cf9217e01842fa8d712252434c889874904620b6466184f92236365a0d7c05b03c6506434081df1aaa072469181db1a7e19f467c874d10ae32fc11c80590e9206bc86d85e105b233446cd485783c607240ed81df00b634fca0c86811aaa348c33e8cf9080a349a33ec74f00ba441c16d91130bc206bc9548d9680b7506434081df03b61d3c69e805b15da17a467b805d220e44040d991131aae356c1188ca080b707240ed81df1a7a19f442f880d00b617842f4885717c9016e0ed94191a7a1a043a6805b15da45b40d9916f04620b646618cb70c0a3346289871a996f42fc340911322de0b640d9823122da15343a685430a76152465b871b0bfe219c83e4cb789f20fdc4338cb699870b640ef8cc310ce32ba661d4190d02436c4338cc695db0724690485783920f1401d874f0e9a14ec2a4818f22ea16f468a85dd034a34a45f38f4119a1016e0e481db283234f4340874d15da016c30285130e360b64690916d036208c442b8cbc80b7016c0308d7680b7072457681db06c60d6466182570bfe346402d8ca900ca1d3c3a6818f02ee031c33d801b0bb2412a661cd1900b641cc6544aed8392076c0ef94191a7a1a045768cc32842346402d8ca8a84345b40308cb699870d7c1ac8cc295db2bb4693c35f06b207240ef8cc386061f0a576caed0392076c0ef94191a7a1a0401d8cc322da331c16e8cae998732a406d8d1d085642f2576c35f06b207240ef830303b6506469e86810e9e0d8ca10825515da349c8b6823b283e330a693c74f195208f4a0f8d2695db06c45768ca90856036c68e5421878a0d7c1ac81c903be0c0c0ed874f06c61d340c7886704ae18042ec85bca83f1804342541983b6506469e541b8d1634d43008d42a83307240ef885d0cfa20627a0c0f31e8145d63a7874d031e0f0c2ef85bc9033078c6c7467d80761d3c2a6874d06ca150c29d818f0cfa0f1440c85df218216f43008d5322ea49ce3948d94a2eb165484c8697254e361a40cc74f103234446a685e922d245146ab868724e520661e2874f0a9a1d341b285430a76063c2ec90c10b7a178430088191ad635bc39490989033170c8b486170e52367a33ec74f103250645f2867d0462507ca108d15283645142ff9174a84350848dc8d5ea8431d340308d710f9a205c86984f923721a542ca88830e3a47a46b7541f97ca46e46a6467d97ca19f46a6941d22892f962f385e91a3119f63a7941f0bfe2f9433e541fa83e46e46b7541f8e521654a0ec6870199506e68c8d151a561ca4a0654198e9e1d340c783c30bbe16f42ff94191a2234ac394859524c21a5c68e54199aee01846a994171b2a1a5c44148199aee364484c916910321cc46a648199a422064a0bd2611b05359e6bc8d67081a31ba6b6c5c30b8235b28dad1af095a46d2a0ace4f0816392aa09c5db2499504641687ad1af5503e1968ae8a81b170c20590fca81717dc30181f0a81317a430b5407820226f49804123817a048a905c3890ada482aa02c11d21560c44507435d86ba0d5c18047e380c208ec88987e304e9500e34184f6a8031c2c09a50d38bea434a7d9cf651f664ffe1568ed2a7fb16148f753fb8ad2466c27653c787024f1c1dc53f98ade13b271fc0111c7d4fde1aa83b8a7eb0594418858ca24f15542bc9127242549362b49008a2c74934332874f22c54fce975912f02e54fc67a9912f19dd4fbe2fd83fca3d702f48f54247817a091a977c56525dd4f161b793c4a48f0dd492344cb853a132a014c0291ec91f1603087c4a42f15b490b4d4186f2350290dc0732435312e0af8c4aa7db1c2c28a53eba77a4e649f4cddf082a37aa9f3c37902d14f961a48304a78b0de49e253e39f0a374c2068f8aa7c3176c1f553df872a33ba9eec07121e54a1605b9284a7b72b9c97689c4a7b32c3c06b80d301b636aa9ebc0e301c2368a9eac07308054f4e007800501514f4630485bca79f038406d80e31b45010e02183e6a79b4f347c852c9a5924f269e48db701ba38128c8c47323214e3e9c793cd01c636da434c8690c254f369c78e9ea7974ef49dfcddf277e37aa9e4c0d301ae36b29e3c35306920b3a07ac0f502194f161be8ab2a78710647e2421382ba084a9e0c55b11014ef69de8fcb081a3f729dfc40b1bc54ef620984191f814eee2ec866ca773451481d92aa8eeb41dc1f187750bb60b4a28ec5d50a3a19b29dbc5cf0ba60b3a9dac0e11b594ece2e883e8a76327d404f8bbea75f0e741cf9048a75b156c2ab855513fd49be2d3926ea757194432b83eaa753063c0c881f2a73b063c9ce49a3813e268a46cc26d04d2236268bc5a31a2d4e9e01e83e6a74b15642ad855714094e8e926866ca743001c00280c4a3430e1c8d0539f8ab2156c2aa8a14a73b06440f6539b8f2235ea9cccfd71fce104c6f253978bae0f8a8c8c5d72321270e1b7836d06e2270a4d5c0a1013a26aa9cac5db0ddd01b6035806d25c926de04f89b6a727099457d5391828a37928f8d02323e20d9a9c7c0d701b637929c6c5af0b461bba9c5cf7d1baa051c765538985a21ac4931c82924c54e1e78c8dd502823b2a27ec57909f94cce7488ddb01a238f28b9c00f22e522361bd888c8da31b4499940f782ba03dc0be50a78ae2429c3ab5385823e) (q (ReplayFast.packedGroup 6 0x185434b941a80a31d3c2a683650a8614ec69c8d731b1243043008d8b1b0e1c843468612809f014c30b804903b2013c20c84131a7a444c33e404f8c2e01240ec874d0e9634f402782c326fa1c74044805110d9022601583d2809f014c02481d90c2e04fc69e911322da17a48b782d9194a08c43e28051009e367466281af1afe219c28f8cfc80a3014c02481d90c2e04fc69e80dd10ba444c8b68ca5046235ac6598c8f011601448808cf100d606bc4428d5e80a335ac3a78ca11add013e029804903b2185c09f8d3d0f8a218c06e885f101a21846b68ca5046645b42f4916f072e06341868745077600ac955913917ce134c268805101c609a4132804f0b420a4435786c10d860224223877302321dc47ac4089811211741a3882d06fe1eb40b2404f8092076430b813f1a7a1f1401580e310be20340298d6d2272134c95580dd194a08cc889804e81131e7c044814d02321dca027c445009e18ea3e2cd6d0bd218541358ca487a7170c3a6874b0586177437b937d099e1c741e9903b281104fe02481d91a7a014c88987c5027e038c6c3485788ce326209fc7c50c2e45d4024874d0e9617fc06e8857027e19fc3e584671926326c34b91c326f91f2e2ef874f0e960b0c0cf8c9b08e619b209fc617009217a4029916f22da1f148ba85ff0f96329411888572202037416c885d217e434c27c86fd027e0cbc0cf832b15ca098c5ed413f924a04fc2338c76924b119c640485781c6362a3e5d1750c02038c6b947c580a6444c8ba804903c21f142ff8d908f8b177c3a7874b0f8a1a7c06747c5a2ea4a8c3054617809207846c741598e9a1c4438984f905b21f12024c04902b2363a0add0911c4505666a981590c4a17e41af8359060636545768d2082b3063c2e9815903ba185c6a9805b0e9e1d348ba85bd1aee056c20688570f961d2c4c9899b0eb2268242bc637128d1f1689190d282b71d3468a85f502b635bc3e287110e2613e416c88192252447c93447c59a620d441ac863707722064494415b82b6345230bc0491aa6016c0c78c6f03ba174c3e291750c2d1f166308c6306c60d641af85f90bee0c0c6398257198631c230bc15918d231843a7874d0b7a185c63988190bea01843a687c50e222d4438947c598c60d441ac8637077224a230bcc6102b70d641af86fb05ba0c0c49241598e9e1d341e29318809301242f0405182b2056c62c818d0eed01260248d650f8a354c02885c30832215c577880d10be185ca048be5080a34aa577cd530e52170c20c9139099e014402280b290af10642e185e50c2e2174340913d1a411f163988d52830b0f1486040499aa6178442b80490e5e364a024cd53030a178442b80510e5203cc69080490f8a220e2e08d928f8b104c3e280d100d632f242bc72909d6215a024cd5300b618340fa81850bc21ca4690805101e6104c024854d0a8614ec2a488830f8a325c00782230151220e8ba874b0b82326c11184731a2d215e2ef874d0e961bdc423c2cb0e53051c67141858bbe0f0c02d860d1aa61d3c2a683650a860d6429d835f031e06146308c6921820c0c639872905ba150c2ef818f078614ec3a7854d06ca43043a08ba6830b45d402d860d03ea1d2c4238225030a345c35584731ae6037c64848479aa6016c30681f5196e45d42ef83cb07861d3c2a683650a8614ec3a5818f2182089468b847310ae211c6ca4857997e037c643484780a601ec44147cb8c6a251a028c0511aa5147e2f48053108e2172028c51f03ba1784577851f00a2061439485e50bc21a1c42b85950c26106c20c84130b3232fc16e913d0f961fe437f4cbf9a3a34549518d1890af2174340913d10ad32de34381858e9e1d2c0c2467d9aee35946c8860122e9178602d8c6c830b089486a40518a3e07741af83590602016c0288c6d10ae0614302867c830b014c1e2874f0e9a063c8ba85bd0b7e17742f08aef030a32dc38d418599fe36843978184996f014c3a685430a921464389871d030a33da577c14519f117866c784191ac9014628f81dd06be0d64180805b0bc245d440c8050836b104c20c8d5e80a301443a68aef196e31bc6308c7318ce0b6c38985c30e3a06d265bc14515df1d3467c8cff19e633c45f2871b0e2613e438e83f7222a50322f0c05b0bc2318442bc14519d1178602d85e10bfe31cc33ec14519fd178602d80510a3e07741af83590602182c2f082db19ed17862a185490a2e178402d8cf3028a31a22f0c7150e3a17848b7868110ba077402d8cb715de1a1c33e805b0b2a215a65bc71d18be33e467d841321292bbe577814518e12bbe5d1868910af0514637467d9b1e104c636451f86be0d64180805b06c6150c2a4818f03ea174c33e88570bee17ec12b851f15de356c6958d4919fe367c16d8cbe95df0d641af830115de32dc1b1835904ae34d468c8d7d19870b7465fc23b15e532de1b1835904ae32fc67482df196d32fe16e8cbf19f62bcc11d8cea997f0b7465bc4fb17352bbe1b1835904ae0d7c1808d2d1a2233b46a78d5705c213ec5774aed85ba1c9c5d34857831e016c0fa85d30e9e1d342de835f06b20c046a98d2119ee0b6c492481998da35dc2068d648cfb1d3c3a685430bf21c6c92785bc80b7206402d867d10ae2bb46bb4aef84762bba576c40f282d215e6bb840b1ac919f602d8069080e42ba0d7c74f283d) (ReplayFast.packedGroup 6 0x1f5e3eb81748be309e42f849298ae6199a492c09f05d524060a38eb291b709cc07548d78ab6218a453c3292449211e1c08846879312a41e443f5878a0f0c1fa8fc70816104c6ee43f5878a0f0c7df83f51fb122769808101239922169cd885091070ea48c948718b1a20c4980486d9202236c6bd889c90cf18d404048638b1a20c492348578f5e1632423c32d0771206609094068ffb03fc0a647cb8ab6155c45347c587364dc23cfd00325091dc61d783668e8b406c1dc472f84d63e72394c56119711c8699c91f309b51c669ef811f141d1b0e249920c8d83384c70782a90ea51a5e08584f28d1b0c7c786463b870218ea345c573164919fe2b884ee8c770a4c18f82d08c2b0a4c18f85e3873a0c02233c0b901cd0f2624c896085d704049fa40158cf60bac233867b095a18542f18015079240e40ae896d12b2235c63a88ba87931d2c1e445e38e96003487183c888cf0f0c30a856d078e119c23b801b001a178a233c467128e003400d80ab078a0f0c21c86150ada164c2c3863b0b6e16a4334838b030207a40f581e327ee08ba30ac467128e18ec4d086370c2918ee1e183c50cf610dc21e863b095a16dc2d4801500363d3c33f874b0792057494486690506060233fc3c3078a19ec21b84ad0c7616dc2d486648cfb161428a467b88ce251a31dc3c5078612cc21b46158c2a266a30bc6f70e8518563ac8992836b06d47c646118b0a145a2f8c39f218517862b685df8b0a164a2a6c4fb1c41134e34190b288cf119c203834688cf0f0c1e2854d277a134c35384668a9b153426945c1933616863ad89a08a9b119c35383c507864efa28fc9930ebe2682233c467080e12ec26944d188de38a2233c3c3078a206426884d307930f1c1e4846689a70f141e184d31bbe378c2048de489a70f141e184d30822105c7e044d3878a0f0c7e2840d1fad13461e283c324f1120e144934888cf16442c78550888f44a4222c683233d0fd620c8de087a70e1c0cf92b720310dfe149838724050d9615192ec868f0054006808085db0e04a0742eb878a0f0c2598635086d0a8e04f91de852315ec4b642338f4e20e426c41cb806e46aa0dacf9d09f63c62019c0330b9641041ea41b188aa105430841af85da0baa0d3c5a30b5a19a20d2c2dd047606c20acc03d201504fe2b6934682331c1c28a40cf9952328c1708cc68117145c38a40898c061a1203ac63117fd016e3a6860705e61c4a02ac7250e3e3662029c1b518d2102c6334049831a0a8a015c0490056101c82f808a8057014c02481c70396178404480551a9e35e40ac802b0bba069c0d28d7f027e033c2ca885f101a04645f384cf21d6337a015c0490396014c02a8d79038e353c2f080890056071402d874f0e9601d442f880d02324aac0a284cf08a2051c679866d19be41ac0d090ea80eb056403a805300aa35cc02481c51a6a072c6bc81c71a9e02243a5859522d204fc6be819f0d3e4c9a0acc05300aa01240e28d35039635e43a786870d1a4cb46be413f8e9a1d2c38e872f26fa35fa02ac18f0092176402a40cf8e5e165442f880d02322f9c0a284cf021e332a044cd6500a601240c7808880eb01240e5805b011618248ba848f0c1201d48b8408b80a635da044c5df1aee01563a7874d078a4f42029c05b18da014c02481cb1b1d014e02481c50e9e1d3420980530786177c8ba90cb0c0e015404492730e9e1d2c2ca8687011604fc84c80cf1b0d04fe3a7874b019e34e2045c6970d16350a044c0550092014c8ba8607037e06f420985e710ba42fc93484f9011204ec0798728811333dc2f88d9480ab01240e38d5280a7104c2f38049038e071402980891a5a35346ac80550346067c8dc802b10be2034955845101ba035c6468719195d02260298d651b26211c02ac5dd0e9a1d2c9be86f70e3a133ca06903b0231014e20985e700aa01240e381c500a635346fb885d217e49a41fa84f91a9a1d3c0a3814519ba33c43fe807101e643cc09d8e2313b206f46598685090635aa029c049038e014c2098055038a00ac08c92ab09a2459442e8e810826179c02a90bf07ea49a42bf855d0e8a317469e80dd088646a2029c5c10826179c3a6880b101a42fc42f92690cfe43f46fb84f91ab61c74028c6070e2101260248d20809f1d3498b40498bc2185c024804f0f8e2034045813f0c2e013c340885d00a2104c02481d90116022406e85e90e9e1d2c6b686150d0e014c33f81af1935014e30b804f0d02217402884130bd2185434390fd0e3a014c02481d90116022443887cd01ba205c86984f902b208cc38a85ff0642215a119c74f0e9632740d7c22b21a905663a7867b02b2367a044c4131a620224119408b8c2e0144209804f0d02217402481d9011606bc119d1651a8906be02481d90c2e013c3e6868110ba0144209808b102e434c27c80dd0a9a150c29d8549035e08cc2338c9684671c748ba83ed0c2e01240f08321033e1f2c38a85c10e42182c810926b1b1506be30b888321f9022e3a6874b05864df469e871d10d90146027868110ba185c2f4804903b21d343a5808b035e0f2c02882c326fa34f438e8d830cfa106c84c4051a2ea177c1e1818f11060142045c08b035f34f42f48d65083245148b486871b2220546bb413f8e9a1d2c16185dd0dee133c6b281198b86106489c408ba54635da028c0510836))))) (q (q (q (ReplayFast.packedGroup 6 0x15b436e84f1118a466a46fc35702da0074005810b1222249c455810311bd249e9b3818091bf1d2c0c9819519c206041c28367073a0ebc11f889e86af0d5c45b48c599ce24aa1abc01d0016042c4888cd906ae231446f817f124e027c66f48df99b2064c0c7818111be0e14141822e924f244400e800b021633a246fc30d0b7216ac0c88181027e19a43198289041923161ab818f19b2198c4628c830ada1d2c0c9819511be060418883852432230a46fc00b0026161c0bf8593095a020418c80ff124e01ec6d248c5813a0c6445e817f11b90d5e66c83750ada002c462835701fe384c04e809f12aa198c45e88df0b0e23362568592918b2334462892b8ada16ac00586dd09e2335c279853f07ce23862598592918b233466c83750e96064c0ca818f19de027404f88c511c2252c0ae838b26720d9c117879102fe0e3c1308801075a24aa677c0ff19b23862466ccd906ea15b43318657119a161c2c984ad19ce237c674c0ff1c31237e04e88df11ce01ec44e4ce78dba11ac27948cd917a233407f809d04e2442c7084cd9801600640548663265d335e2dc85ab15420e2c3344c8398f20a9c641492d91424ce44964ccf86520c021abc56d0dba13cc3a184f1085e466a11fcced122222dc0c982db032a00740058ced02160d5c07f8cd906ce0dd40aa828f0026339c667838f03223af466b83a702f623e4732823f04721e149484ce799ce0e8449b4ce780260074667c1351d5e04744694cc986220c5447f4357862233b448842db8016004c00e815d19da042c1ab813519d20b6c460811d19e90b6e00e801302ba0d5c09a8d510322063c66482a719ce0b6c6804cc9999e0b6c6644ce9803a0d5c0058ced0216227c92e88fc86af0d5c0ae8191002600740ca8ce899db002c00e8195031e0b3c16686e5021933a6180936d0605339648783191269337e18c892a99bb0d2418042e5851e0b92668c30f26d1124e24991ec999b06dc8454b0f961e4f649eb8db501ba380a665c0a1013e2712663ccc71b8e3c840a38eb0998f331c6de81451da5331e0a181411bb1264e12d899304a933162de8c710bee10da661c00f000a02aa65fc9bd25d532f62be88d68f2b1d1c2af8794997315fc24b83ef091932de2e78840996701ec0a84cafa46603aa654c6c909b53296264812b0a31328e9678009217932762be92849937027493d92348453484c1148cee99330c74a034c9389e249b42764c918ada16142c986dd249a147c8f78047254d283e5078172991f4b647394c8d87121d5a643d1eb21511c862b081050e41320608f9306845320e43d9421f843e08a41b34877a33e1abc3dd88770e010b7e16f82db1edd20ce78f82dd1e1d12ae20784ab1066460263bd25f0cbe19342de4c758bfe18f408a4c7380de0ffa638c63d0c0216f2637c0e51ff605a2634c6310e75319e31986ac98c702e42218495194d31862c2918c834b17ac0d24c5d8c7e023c227400d801a468262cc00d23e12ffe00690a68da30034368412f801a04ba5f3c00d26b917b600685ec96a3003491f49a1801a342a4cdc00d1a5d0b0600682c0932700349334987801a481a4bec00d209525b600690a292b300349224947801a48f2494c00d24a11ba600686e8924b003486e4915801a432a08ac00d022916f600685bc80430034010474587021d12212d071000a1092479c8f31d4e11ec7ef48f388f211f474d48e980d2462a45dc3232115229e01e83e48117150c2a4804f011522663a6853b0e961524378866f0bb613ba436c74f0e96173433242ab805621b46828d0d05563332436cce505520ab466c47cb80d2452a360c2ad18f9094e12986848b8330745918673188116c62d187108a3f130427643f5820205921e4c35b069a0b321e1c009220500565df87691825003600a800d031106c638588a6803f170c0d8400d8792007c0068015130e147c1e193670cc60fd21e4c01f002a0f244c345a9873a24921e2c31f21150a461cf82792061007e00a800d050e0e0c1e28015130e170432c800d801a22ea00dc2892689003600a89870036123c006801f0cae1f2c148858d10a21e44917889910c60bac436882b11d10a461488986803f00544c383c3002a261c45d801b091e007c2ad85b0803f00344948b24801b00544c3851f134200544c385c120a216a400f800d0ab222ec479922f013a0df43d6889105120cc436983810356042c48a80ff0d81249618f919c8cf70a24198920e8b6f09f49a243c7870a4d221e1c99b0eca264a00dc015130e0f0c2db9051124a0f1c23b85730cf6170400d863112770a243564925878e0f0c49484768b6f19ec49285b70b5219a2492c2890c6a1ab400dc01b002a261a352c35324c51a8e14483c586621b4a03ad00527bd006e03a8959001a006c45d809f01564bc403a86a30d3a256425083c5078639347248e55081610dc4a3468d87021a32351c69f25e116c64b688bb122a16862bd886287eb1f2c4ac896d117625f41a3c57b124901d697885b70b6201d435184af0d4a1a1432b893b0b42266c2d4800d06624d2c1c18381068e06ac0fb4075a5e2195c2d0899b16a218cc03a8947068e0fd203ac5a100ea266a5f2c0b704ca39ba49dc9a10ec624ea5a8c49912d924a62db85a9125219a2577c57b0b192bb6141906a93b30404977405380a6359a4b0c3850771) (ReplayFast.packedGroup 6 0x24dc48c8cd911fa23bc48e88ff0b6616ac0058013120e12b431c8081275124760c9874b070a065466c88fd07620d9c2a2891b8ada164a48cccd912320a2447e4919819e24da477c3b711f9033e477865911fe033c2b688ef0d563c2443d4911899a4742477c8ff11dd243e251890da53e4a62483c5b90b560a0c33448ffa416031a47ec193031e0e1411780b0915705743a588aa91df263c3b3899691db0dbc2b2816691cf06540c78387059923761d29324916321344ce80c711ba33b41c388ef11ba22c445b48dd909a236619780c691a7487c2c948cf8d5608ba461d03f216d230603d8420917f12fc39048bd86423332458c8e70c662fe413f927511f1226e0908f24909b26743ae89968bc715f4855426384c60eb2093c1272611085e10b879a818b031406780b1065e031c0c4442d8ec62672067c0c5019e10b42f188ef12420db407e830d109a20043c888b7112f02740b145e391fe225c3a585e30712408c0ca818f05aa1bac21680b103020e9c46c800b003202a445b897911de02745844897933a031418680cf085a225c476891d109a20043c890b71161225e3ae842c906720cc4ca8767131520ce3ae876113111b062d985ab0322002c009818f010218e40f845e3819e03140588332819f033c216c0b1126d0b7e44d8897120d033e062832105be002c00e801911de244405488b702160274067435789322bba16fc26d11dd044e46980b711f1033e07f8e10818b02c449b8113019e4e745fc80b103220b7c18a831d128218d421684351312031436083570bc63daa360cf8b0bc7126c4b14357a1ae126c7c842dfa73a2fe4058800b0026020431a80c51ef9044e9ce800b00264572062c5e3126209c446e40b1847e03140588357073e0e741d085b3002600742dd871311de23e4132813503220cac08982df10663c5216fc2e105be3da2089cf8105be3c7a062c357073a2482058c357074203141cf88bf117a02c4460839d003a004c09a826507420e74461831103220ebc7b485b317f23c547bf82e11f021ccc89940c586ae0e7c477839d12420e84009801d026a047447c8013003203145f240b1816226740898357073e0e741c787470d82055c48888ef124223e41bb81fb051e1e143d88c9c8d830d5c1d088d282271b04063898281631afc360800b00320d5c1a487570ae602c400e936702260e7c1ce83a1071e23bc488892111a623e44aa88b712f20dcc147815703f6477405181050f4631ec3fa46c18d820d5c4cb86bf06921d5c2b889110d9225e2465c91d0d8e23f2459c8cf0d8e2302360c99d132e1b1c488466793061d6c4cb435791de232c333800b00320d5c05488b31222063c45b809d25be1b0464248b38e96243c459809d01fe31f2484c3510771232e333835125cd199e0c981950cce0e144654903886213ca433c867132a243c364897490cf219c48386c51219219e36386cb12e5199e01290230cce0ecc9ce4667876616e42d586670016004c4338bf891ff002c009801901524a22475c193032a0e0c465c02506cd22ae1d08385204522861989294913f16e42d58664804f0e0c0058193031e00641438026912f03fc455476f91ce26722f1c26d04e623aa1abc00b003a042a16dc0b925390aae0b68180818f0d5c2d5800b032600742dd81950ede042c06386f70bc60edc1da83b105b60d9c15589108bc71dbc11fc331019f06440058013031e2a1c5fc40c7803a002c3b7810b02fe0d5c0c88013032a228409b88ff018e225c46580cf11860c9c2f140cf81fe0c4409083311d5d031e00e801302fe228409b80c7076e0ed41d88909047e0b6c44f902301fe338a063c013003205fc0638903114215a44938b291236033c2a289190b25246e1c783af047e227c48f891b0ace4fc2067c0130032031c00e88a1026e033a493c00b0026020400c838301524b22067c00b002602042d981910b762ca4811871b1242047406749198a96302c9454903803a004c0bf88a1026e240a067c0cf19d6035c62f49178966469a484c191032a178a481c5b3032216ec0ca8637066240f45fc83b106021c6a47fc01d0026228409b80191182242408f80c7120602e473948a18ad2161426089170b2623fc277476f922222843b783570016007449b836b0632060448c810b12f215a480486bf116e267499b8920922f1614009801d23de500463048ff8b66004c83c48c58d7e0aca450c357133a22dc0c0876f126e161c4bc856911ce164c4bf85b30016004c00c8d25096602ac4aa904d12d202044a1809f00f636a23b7c3570b56002c00e85bb099e1bdc088889b03021dbc45083a511fe244418c86cb118923fe0c88195121e33944598375280e045c66748a186ae226c0c0876f114223fc365891091ff0d5c44d81810ede161c4878ce51166247c1ba856126060e443d48791104a20041d68273131634944b28951013e44c2450c9111242334445b476f899e23fc4508935125a158436587a71072484c4978919122e3324147876e923306440ca83a502661c2c18548e78ec2263a46fc5690b2523161948ed891370404081889a86af2444005801d02160d5c0b688c511be249c07f874b0326065466c88e718f206041c28367073a0ebc11f891891cf027404f88e70cc6252a493c16d0e96064c0ca810519c206041c28367073a0ebc11f8920918b)) (q (ReplayFast.packedGroup 6 0x181416b42a38682251415188b88fef02e43fb48f99056242a151c49d054510761dd83bd00f61072473c8af126a25c2468c341128921ee2c088e721424f7a41ac16d10f520261b783190f4a3d4a1a0c341117114ce37d8808868314cc1a084b3095a23e2404c12110110d061a088d511fa234441a88b491a323f429983a906822474468856d128d24762c3891b123923e647c82a312ad24762c388fd0b2615ac2b48953123a25da4a7c1e703ca11024a3c9510b2524de3648720926b0eec1e089338ac2040411993029253201c3c0891fa4220eb247ec8b911fa159c29983bb077e255c04f929908bf117c3d448fd868215ac78488d491d70a4c47b445f904a117a456d1f3260120d62c3891a8f2b20f441a4533868224e40bf88d4868314cc256848f02ae22b44ab88eb06821e5445c45338a6615b41de83bf0b2625ac2c280b91302047c63188fd194d0a8e1dd83bf2532159415147f7877a0efc2c187f691fb255c24d8657132122b61de83bf091e23ac4b580b90fef419c8ad479587820efc2b2809f235114ce4cf8533091e12b447587f68a67267c2998567117114ce48f899f0f2a15a42c9898112d615dc3a3815707820efc29987b913c91e563a3815707820efc3ca896f115a157c69b87a30f2e160c4ae479592f616040ab83c1077e1e5447e491f8b0a164c2a985df133e1d1c0ab83c1077e23ac3cb87a312f634dc45c491d8202154c1dd83bf013e4bbc3d4882508b212544b348fd907e239a47cc8f9092a126c4a748f99292128c4af48cd8ad62332475c58312d51fde3fb88e98ace158c45247f78e8e055c1e083bf0a661fdc3d6877d11d2252497688a891d30ef41df80b9090d239e1e083bd023e13fa46cc58923dd097e1c090d0849706dc19483a3231e092c12f48b7916e02ec05b8a64916f2c4405c8a32913f181447443cf879e227c3b1876918a9227e1e7889f17b922ce932871091630b7c0be489f8eb62f6a43bc285033e070a433c38309050b967a992d305c921363258026909318c4257844090670c4418a8b488edf01bc444403f807e311c08646e984ee3302368c46b272d1b0613281fb2286420c48346b780062d5234bcbf10ebe2fda333c203012d17b62f680ff020627e22f6c9d102022d4a2dec5d50c7e009a005c00b131116ee00589788b73002c4aa45b3801631c22d5c00b198913d60058c748903002c63b447580161ada216c00b17fd0ed600586d0830b002c0c2412f801604ba1d7c00b17cd0bee00585ec85bf002c5a8423f8016247a0cac00b1239064e005899a8323002c4c3418f801625f20a9c00b12d9045600589588227002c4a340c7801624a2062c00b0dd102c6005884880bb002c08a4027801616f2010c00b00410076391887680330174895401385f61d5a005c013076a002c00c823f08590066333800b876a03140c9818f00160e2c66c822e80170ed4062800b004e22c2005c0c7076a031410585b30b560644005801d0b76063c058811303da07c431c840702a61bc400c41538322063c1da8113032a07b2089c11302a60656195876e82a716ac2dd80c70de20ed405886c1080e044c062820b0016007400cc0190156042c228856b0ede0ebc47584730a9213d416f40b1876a03140c980b12032219a089c0c7076a16cc2d58191031e07bc31c8433022602c44194113818e16cc2d583b50322063c0f78639080e044c99785ab0b761bc41da80c50416002c00e84510d2e0b7a089c0c70b6616ac1da8191031e07bc31c840708ea031410585b90b761994228876f02fe36cc24081131cf6054c74440c7876a03140c9801d032a031a23ac3b5018a064c00e819508ea2134063c0c711b23c4447390190dca4962426c84d076a0314499842d109b11d41da823e88eb0ed4062884d0162199c66c8027113e11d423788b311d6150c2c948b3876a031442683830162199c66c8027113e11bc23a88b702fe02649a2818f073e0ebc47c88fd25be32ec2c986bf0f4615dc9e390031165199e0098667133921361da80c5109a24ce32c876e90cf031c41942df8b5616ec378800b003a042c0c782df10ce3aec0a98ee281630ed40c9818f22a202c2498c0a3245635ea465c5851a4922ce45990ab11951dbe009876e906720cc49889350eb224ca216c42d13050ed6009899d126e0ed40cc875f131d24de1448936876b24dc1db83b5132a265c3ac8289131d24de009842d1162260a426c84d126d22c6458893691c315a4470499599da031a4c5c3a711dd10b6216893693130e142f6497f8c7a1ab24bcc0c301820084097936292eb18cc13f897383ea00ec0f74969853203ea4b2c5f71531258e2a0853f215a4ad489249558ae21b7432886450eae1cec1a5861d21c216f2370c62f0dc125462c3818092970024002813a92873b540a08dda91571264455421f8056087a093c399024d1f2e21587ca87eb15841fa4729820a1ca24a0c15d2021048e13381228bbf15a42ef492f8b123292496c38325e50f161ce83c48a3f15a428f492b807e1be2493c46918b924862159134923f1d2c952491d8caa268248cc385242d20261b58808854b0c5c152490786f6423247fc29b0d7923f6013826b131523be3a592268edf1dbc49b48eb91d602c2009c01311dd22ae13280bb2781004e00988ab030523be0098188819f0dd42384013819e) (ReplayFast.packedGroup 6 0x23965cd8b23073243e23fbc8a30fee286c4728c0918824bb43d488250f46400c04f856725c229d429590ab17360c9c496866a8fef286c4728c09013e1fdc53a48e78abe1b2c9a848e582fe167a46dc3a702f9235613281fb120d234603d935691930e6408e810127e522e603d931c914731043ac8c42909302dc05c8b0c8fef310460484a318822c8c604826b0ac618623b6c4370c0a459a30cc0b701d21e2c3c690030ff6478c94245a187ae21222cfcc3f188a1db461f8c450b3e18621ddc2790775167e3fb8c450b3e168424c8c1c8b43286c1768b6d0ab2168460e4895895e0f5c356867922cd21de1958aec8fef31140c187f710eb167c62247f78c321fdc413c3a110cd1fde5918a1b15ae22ac60e47a1850e211a3c2c26d27251db63b18bce8d9b311430cc75f1881167e3ad8c428b3716a49ee83c489bb1ec43d987850fe24d6a216c5830859135e31988770e81115e99f8752885b19cc05e90a920ca124a1dfc38109050ef619f927126510eee1968db286830a1c59442a38bb60f8a10bc2a3077a195c4ab88b9042e156c1dd83bf0cb22322151c3410546085a1dec99f06820ef21f0c38508590d0646d833111b60f8410b845712f6267c3af899109ae0e841a088f107060a1c1dc44d78e8e22e410b855b11aa15f43d0861901fa03fc48983c18dca18ea1a0c3e1133e085c3a388b90ab605541e083bf216e1e8c1a0879688af0f8445c899f0fee20ec3d68d3687c3236c45c82170ab60e149b384570f521e9c412883912f6135c1f089570ae62c943ab89130d7e13721f0c8b9042e127c1f044d791b64d9c22b897b0f4e20e43a888a30e3a22e410b855b0b3e0eec1e0859b0eda225443a88270d9a135a413c8d112f5115e46d936712f622e410b855b07760efc99c8913164a15cc4ab8d7b11e219644c8849f08ae209c41c87f79172085c08087f691b7228c49c4629876a1cf431491d9004d228e10b876b0ec6228a468c21711724ce408287a710721fda464c8f10146117c6bd48a3914622e410b855b07760efc4cf89911056195c32c891312ae23c492380a308bd228e451897a916b1c1c3818026914724d445c4843840604ba3d0c8b902aa0f041df87a086270a3c189938289bb22e41dd83c1020a137226fd1f309bd20862c4811502f9207631883af875e1d0240dcddd1d2a035c7c2461987820efc46a892302ae186485547f787760f042aa84d8883b0a2434643bd842e1d6c4cc43418af625aa151c9910eca266210bc985042e24e4151834107820ef44c0894502fe23542c0811f09fe210c40f841d092e25aa20fc2790d190f861dd83bf013e159422c4365816e3082151c2a3042e24e2151c3e106820a8c24e894485470f841b2845105460eec1df88b91322159432c8457282223c21b2c34107760ef41df8945117201ec2b2809f08ae209c416881d0f26107c34a80ec85470a8c4cf88b907760efc1b243e192ae16142b585931a4a0d043fb84c11146206c82f8077116a146403991a520da2b14410846307c2451c2a8802b115120861dd8fcb10423f3245ac4c111460eec302906d002200142358d6509de358c276810b0aa21bb43588449004d22a60f983b703e11fde2c2856b0b2634941a083bb077a1fdc40d88a90a0e11ac7e048a98fee0d041dd83bd11523f046f191590a3522a61a085850ad634942c987f71036132482f85091152468c8668df11b9237446df82e10286248c457c3251bb522a61dd8f711fa23cac1708923064a0c1a40dc3bb1146206c8d1892100d23f348388fcb10431a244c8481b98da377c63591ac8fef16142b585930682206c45187f7080a20823fbc3410b0a15ac45488a320be05fc1dd8519078a01cc82b87f691530eec08787f691470eec1de8d771aea46b47e048218776146428b860520da0044002810d0fef1fdc6718edf19c246b240dc34107760ef440d8fc120be14242838f711e563f4417089230b52043c3fb8ede903716142b5846b0b251fde03d88a3020224fa3d0d2eb0ace39e2151c8e9116a15944a9421791a2085c24b82a310361fdc18e841d10421e8465987670eba22bc4c680ff11f10a8e40d88a90b0e236c151834112ae01ec46448db8ad2123c2c9481b9152161c151881b0ad6347c3fb876711cd22a641a88d4842f22a43fb893512b60c741b782a31292085c3ae8966842f20ac331890511ca03fc04e8217196522962c2911090f71dec27f481b929a24d445247f7903621ec3fb48c78ad213049058c910dba324a43dc2a30b0e34944ab47f790360d044a282a3068201ec43d84970fee231c464c4b111b521ee1518949119234942c2887b12b9236e1dd83bd12bd206e4c8881b068224f4485481b868224f446d896b1332161c1a089451172248c1d2881b130204cc385936f126a25ea46dc96b0682251418a83910b0e05741a0893d04e60a8c03d896f1302255c45c856b06de0eb440088050f221e3c98180ed11b625ec04e80b50176130447888fb074e07f413b905504aa40a48159249122925be03d8121083a053c3d08820903715fc40d493d894e126c49e481b87820ef41df841d103620bc41e848715b213fa4b6c74b2065257e6f28fd723463f124acc3fd07fe168c00283e692ab0f9c28f495180e641b248ec5690b2614fc36e93fb238e13c2485c8d512d61fde1ca87f691fb))) (q (q (ReplayFast.packedGroup 6 0x2fca648cde51ca603747c84c47988e04d2642c49909523092641c70712cd31f621b843f007a4f82605cc0b186d31e68d2851498ef168c7a54c75830605dc9b74c719986452a631c06322f1317e19892b098bb1ab44bf868490af0cc48c9457d8afa215c64e4617a21e185a61fc75f175130be7658f7d02863c62605c75f18792ffe3af826b16692fee141919297f33bac6f281411e652fa645a87408a93176411745318a9214c41b34be781722c5a5f2c4c70a6208040134a67817602dc5334bc186ee0dd44f942b185624d42438c28f01fe4cd21a3d3ad16be2d8c5b5834713bd21662ad887089af0cbc26b478182061634157878110b12dee5bd876b0ec6314a5dcc57b05d52dee5eb875f17b92d965eb876517b52d56095829e96a727d45ee93b119752d4621b803d087d2d26356861d03212cfe88280b2966f18142fc843e9643041c892499b8dda266a588c4c10a2a01cc8884b0d8202301211fc63f047d2c262ac855b13e52676383899c931f0e2c29b84c7131e1d5a4c5c1fd13152bee24c84a509522fa2576c6f70e752b765dd809f13e10dc61b8836f144d2b5601e90c68fb7057c3ed4999933202940104ac3887e10e42e883ea853b0a7407d4aad8c863892419cac310662ab45bd4987930e29aa561c833063a0c6459f4aad86362cda550caa116922f643658bc8954343fc5a586c5168d23ae19188ea953314dc8674833862e20ca185c29306152a1e330864f004d26664cc8020950b07f413b822e88ff171423f4a3d978a02ec5814a33895212642508bfa857300ac15c4a01924a23ba4fcc4a509322faa4f6d089007210f2316c6230c5a009a4ebc49909422ff2458c3a711612746263851893770c5418c8b40934316bc2d186f6933f119410e8b0e933b13041da88b513370f7c9fc4999924a39f24cbc4a5093212845ef4995a0be46fc81841bf87f606fc30546bd898e1af24c8c017099247424c7c65f0de926360348f5e931307f413d822e930f1b2c3628a3c930b29e43af8a7e930724941b34981845e17348e5497d80de00824bdc97b0cb2119a4bdc9451e0a041423383a10f0906be0d7893f031e095a4bbc1bb03e125b60088005022125166218765188123467298f9101a63a7a3c2c283078d04160c08467031215b4082878509623c223c2c18108ce04143c2865912da196449c8bb9155a27b45e08565124635ea3c2c1890b0e119c0828659015e1e14233856d0b26119c32c84b3181224e450d92990f521e3c4a2478592722ee455689ed17821e146bd84950f521e3c4688bb1096625c613f8e3289ab395c72484d51c2d1e163c28bb9155a27b457d8bc10aca48a24b6c26d15ad251660488d117dd04160828c40927b0c6407f92b2820b2f3c4bb8467020a198c49e827314362b5c04e8c1d255e29d245cc09d255d04165e7897b08ce06244bb8bcf020a161c0ae82730ada482c32e86dd1542198c4b889470692192c50d8ad7091e25b4235809d098a13cc07e810b02c61ea43c8878f0faa20040749329016a0cfc0be83ad12960c340a9873e820b25ec139920b0cc625c40878c2d1436158456b809d12fa1ea43c78c1d16da126c0828319101222e44a28bef065212b4769497d813a344c0b180ff16c925de6208977179e25ee3b38c4292ef31042338189179e3024905897104e625dc19f833d14362db494c80ff06321ea43d387d50fd242349b28ad70d7e47da4bbc273143625dc5b6497987162a824bbc565101108463e9836b072607ec108935292e30dbc1b589d692df040c0a6496b8ce643ea4b3c65f0c9a009a4afc673092525761d1921492af181c38d47858f0a255a4adc95b164209c4542495b84d6099456a4957950a09a4556416986ea05a24a9c5a72331253666190de8d77154435d84cc9293072c87249399272028404f89ba92732b0c04e8a0091e31d7c0cc477784fe25fa2cfc19f0e89119e622846706e2167c4a689390eba254c3fb893d15ae29d4621826d183a252405c87b520061e3c3ff8777075a2fbc18683150c6223c45cd49538b0e34943fb494d88ce24e432d87f6929329d48ad8c1c928b0e445cd493f8e9a423a49ec39514e924e62338c09183a286c2b18935a532027c491c7a9104a44c2478c1930e81228e2c38d248eef01ec95e4217842e1dda3b9c2170ee521260ff812e8fef1d846204619813e1862233c59f179e286c1be87f7109205fc451828108ce196c49a8a7515ae42dc3d187a720061fa462188f10d1a30745b6892322b603fc18d9210926b0a0431889170ca6063c198910e88cf21242cf87f702fe286c32d8a7515ae42dc04e87a90f1e2fbc60e807b092e119a491c6c716d923e60db8d331982424c0fa48e5a2fe04da22bc19308ad228e3fb859f109205fc50d837d02aa1d1c32d8a7515ae2c8c85b839b016e07ec13287a30fea400c14688e5073a0c9412148498b3e286c42488f91145244e08b890b84fa24161929345069634ca47cc17f14ea310460e80b9093630bc2b38cdb15ad21262cf817f019603342e08a7510923a9a474c11d17351fde60487f70b3e286c474828125da1e8c3d4882502fe29d447c900315ba23c2474cc0925da1e8c801817f11d229d44828ad691d34bb43d487d511d1241647288fb87060a1c9a248f9983a450c56b48f19736496c60e48e991aa2c8a1a0c3830681) (ReplayFast.packedGroup 6 0x1b8c01344bb84e609a41368a888973270c5e08a8e896b00f40f8431383de42bc0fa42df8bf6145214fcd691fe50a4601e83ea84eb0fe4311805483734dd44c140c18f361e7441b88532412163202dc70d19110156383860a80a7014c32d858b0306464c1c18055125a0cac13c934503fa0e7c2c5928d0a62014c6848ca50b12016c06081770c920644227874d06ce15441898a9880b724b413c84610be2074c34f89d72799014e029919300aa24b413c81fd194a0e0c2c59345143a0cac946805b03060e0c0fe839f0a6216240bb82df189614648128b270521016e1c1827903fa2874330839f08c217c40dc8603189618f401340538b1612e48c9805504f20094496838304ea014c14f80c100b63d3c1a1c1df15090a7e1cf81fd0706424414f908106ce23bc015886d0cca2a142eb9042853f24b4195838304f24d1414f405ba3260e0c02a81fd04f24d14496832b04ea1f0c012839f0a6232941a1831306ce087c436805b03e10d0e2c4851880a7464c1c18055073e09e40fe805325fe33c40404053a3260e0c02a81fd04f24d1449682750f860e7c4ca8025194a146c69d831306ce23bc43680530d2d0c4e19583830d724dd46248a85038e4094148427588c217c43019060846f3a3406c8dd4834319cc62840a78eca1d6c629405580aa196c2c5818300aa464c33182370b160e0c97d83a110420a0c0539315021644b49a28ca51a3a0c4a053c58902ba05f40988999143a029c0d0807f07b20d8c4cf804b1632043a11bcf0500aa196c8c9858b194a01541a1838325f60a0c9a2866309762bec11b82750f8631d213ac055194a198c8c9828307064d142c592fb068612ec57d82370ade13041d088210b1205f40988999014e33a45874237a73e14b47f48f91046e09d21a1c65b01990b9603f83d9087509d65968bff165508f66098c5525da289202ac58b0306464c2c5838325f62fec9a2805514660e841dc830d19a2329498a90e504ea18d43568659091e4e9429681f9068608bc0cb823c84eb464c51980550742162c1c192fb262a43945fd9345077233446528997096a196435693a503c230c4296423d9a2a1d6c5bc8b71144d01568c983a10b1205f4098926514661a1c1c18bfb077200946688ca50752082c2c592fb047a18d4356865900aa074c215807f19ca35dc6908d3d0fc6364202ad3a5091e18d41d0858902fa04c4095811724ca0e0c1dc805509820e842c4817d025649941c1852d259207e4495822b113222a427890490a76337a02ad3a5091e14b41a1833f067207e42c585750cde0c341c1834704ea065c45488cf20ba0264533862b0eb6015451382e5175118ae6148a25177230ea13acb71141a285c2bd8780847b464c2c5838325f60e842c4817d24ca1a1c5fd83b9004a33441d4820b132e12d4356862b03c218840f591a50c9219647b28be5004e2c3c3a68927057a15d440d84cf069e36143df93e300f61f946f48db5047a09d2519d193074220842c584b9194a3344519838317f60ee497d8d1f262a41cc872810b1a1a33646918f9503d61a247c94d23946634346e98f1702823b2263ac8d911fa31d268fd1930b160e0c97d8bfb268a0e8441084b9194a33445198589004a05f40988d1f1a4613049e6807f124a042c44c8c9309e614ec2138ce49a470c4c3b28c2921de2cca68fd193074216240be81310b1612e45198bfb1a3e020401b88d09a3f162c5fd84b914664f32686ca3319b21d946864cd99442303c66c8b749a3b1d9468cc75f18a934565bb8b7114490c4e5108c51186e2e8c1898b7494cf16bc91c900f0eae299a686c26b1665299e92a852c946b299c58980b914693346668919301960a0c1c183a1268a1f0c1dc815d1a8e3294686934f201e080496886849a1b0e0c14193451a19218e31580268f5730543ad8c128a5b34543ad8b791752289c59a8863248e0a3c1cb815506ea14b43d54d1598aa289459981550e8e2ddc5d38a25248e0a3c1bb83970f55336604f80ff1c2d334689b8bfb23260e0c9a28bfb194a162c66880cd0cb2343468a818323260e0c2c586d325f600942c483a1104205f408b81311a32088466c4d19a74a077c03b830d070608bc492807f132e053c3cd879d0f22214c2c6857b16c6491c5064cd1a326162c1c18bfb0da600949a78183070616241d0882102fa403c0988cd1005606844c14d15924234463008c5c9a1b40942ff91189a17027c72440ef873a24fa024c0ef00912cb63ad876516590aa615493fe99df0704677429f873e09e40fe8383053e40ac682c29111c64a6a0dcc5f103722662680c6c914d90bae2ad82ea8cff130433f4cff87f217e428d4cfd9d1e034c71d4cfb812648b267cc5a7205933de05c8ea4924f1624493855099e73e4c6f380d71d4133c60d092cc99df1c3c1834ced833e0f2480c4ce7898233a4673808099d730540678b78913322648dd4ce9807a00e42774ce780ca01a48f748ff898e23fa672c5890256249466f4ce38a6e14d454c91d30a2d337e07b8cd98a6214524b4c12d12d1335e2fd81f491ff1c3447f4cd183e2502c82e4ccfa16208ba623d1051986311a666c38306620a0c3694c838e06320a664ccc917cf02dc5f34cc994d202ec51b4821802e00246a38820998b31e428c4ca5a326215e1c18bfb0b16215c3694c9d98fa1d0a34bc58b0d2e)) (q (ReplayFast.packedGroup 6 0x304c586841d0e2a2e2409086fd1e7a3be43c2c94b01651b7e2ab8201140e15e45af89d711ad1b3604e8a9e8aaf08040298c088a9303fc18d89bc89430c641b583ac8403220c100426386da0e4c131449f86321ff2229c315103108061009192867720f4809420180a608042a485570676114c9b384a1093e1b3466585790b1a2bec42887910ff640746bd8a0c89434d9c3668a210af2155c250858d110a26fa366c55714362cac61644538aae25142f88a890af2114a19dc2010a923c141d08557113215e419d849f0eca163442887910f0a155c2c592fd15590cee1d08785113215e42ab84a10b1a213c4288791106e2a247a9833b14ce20ac61b45498402155c029858b014e1b342bc84a10b1a21443c885490ebe12446bd8ccd15cd152610084a100a61b342bc8a210a92155c2c688510f2235ec46a45498402215c053450181fe26f2248ca210ebe289a19bcc250ebe30aa15cc121023e290a100c201066e3c148c982b90742223215cc3a100a6119c1df85790aae0ae451389c50942163442887fb2286283215cc5790aae0ae42a4445b8dbe0c8c328864502a6116a19bc0530402212443a85790922014c424858b070a0cdc2bc8b5319960e142ab8bb9094216344278851107a1fec00d850113cd2ee62bc85570a921e4442889d70b192d4e2ab8ae508a6289243ac55715ae2ee450d4849a0d221d42bc85571332114e6bd82b98f222144250858c854b0d341dc42018cb2014c1528453247627d45a98791094221443f141a9870e05741d28323052647fc60f82cf040206a415c81531091114e2c583830d450a9632c855700a6162c1e7828708ce15e4250858d109e21443f68791133208f4229868d054933460808b6a997b1b943a14cb786424b92652c32123fd326e1388ab098eb0c7c7ab4c4b866a11c2280c45d024214024b7c12112dd0cee0aa84bf26020fd4080833a95df0db41b58a9a955b28947a98b7692eb0d6c1a682d09247067c542484990923d22421c32904fe06dc4ba85bb1982210c4e3488d870a120a19bc28925f10a9623892ed066a0cdc1528ba888a74bb4675433b89b20cec22947e58206449a280c6fd0a0118ae37e8a4a8ae3048408f8a4a8adf15e42bd8c1c868f0e545304053a32615c4029856f068e303c3af934d182915c6029834718261d94607405393ae15bc1a3805305da2d7c1408a07248e1e9c3f48cbd14c2312c5c48c9b058d014e1a380531592304c3ad8c151e0a15c45038c0506f221642bd8bfc868f275c8c9856f0c564d341a380530cd518ae1a380530be22a246658d7b0f52209480e8c250eca30a21a3c347232514c655a876315cd0d1e0298f050ade0a041d38923199614c42b8838507720f1c1c285570c561f945068a170af6163442887e7268a0cac4f38aad068d1f962ab8d7b0fca1e4460c885115dd14c60298ccb18ea14c45068a270886223464dc6bf0c660cc43a145318aae14c263ac5570a622662491cf0500a6155c56589c5199615ec1758ad30ae2248c9ed496f862225ba0d8c133036126fe4df906f05d62b32556c31706e60a3c0819342931f068c0fb4205955a081422745718e9616240ae8571131e19144c84c4b864e2ca41a588f698630e0419592c097ff27d43b18a2696cb09fc33c90ba91ab162c46a49b5a122403a050c0a11369187e33c861e840b081412b476996ca1da43b58c5097f711046a581f08923155c5ff882b17f612446bd8ab526062b4a5ffc55717f61524248c79110a216342488c290ed22f125fdc9f50ed228922a4cf531af62a6a0d7c1fd131200942a4802b035d2f961c2801a97832cd43af8b2e8adf15bc58585570ade014c54689cb17730284250853096e32ccc3b28b2e965b2ccc3ad8b348adf15bc2ab855b140d2cae250809f0fcb0bac59583f48adf014c2b78ac903f609943f28a0695f72b4c4e28ccb15f60baa360c317280d17c6570876515c915be8c986c1165a15bc50684a10af617c2596c56f164f099454745319af61ea43c8882510a214c22b7c05309420e142be8a2f07422714665856f164e09841dc832b15363d4c46b8b2b8f5214ac8e74b27a61a2b2a360c6c1140e1b040298afd959222ac5fe4a8f83f61f9246acae711e22b82360c8d5151e289c3608a0c951f014c4e248d580a6332c54787a90faa2bf445588d518552bf602989d719962a3c3c888510fc62bee2bd8aca953305b40c14a8f997635ec5734a8994421d945124a8197461d945d34a6796ea1d945bb4a33981e1d7c60a4a1d9af6028c93d49c38af6235a053c0a71a3231424d1cc551a6e30ea4cfcb770eb62de24ccca250eb6289a4cbc16d1e09263e1c2874b0b120e840ae84c1105615c43ab85510c8a113c049809524ca46ea4c1c0a1134525ee3ad8c2a9257283485489b28c3f187c356492786361ff2460c265145d22f6132826b15c122a625288c090e313044c7452d84e2423225dc4bb0a590b1e1ba887085730b1c15c425f873a097a44cc05312f521b621391a28dd307f437448218e6632da40dc3a3117916ae31e85aa832b09fc0ca47e586f2326a3f1c55b0b1919d62f586748f7f1d8c61540c5871203143ab46e396f223ac5d445f18b1a48cc0508265261915d60808b468adf155c3c6878f0ff62154298c45d0a561632296c52d15fa09c4540452d84d609945574297852e) (q (ReplayFast.packedGroup 6 0x2b4c6498ae6894b15e425242f98cae266459686570cb62c9c83441938c8e064c974862881ef0be407b4ceb823e39ba672c0b919bf03a46e0817082d33ff40b44cdd80ca04da185c57911ad028618580a099b309ec8184caf9eee3dc420c8dd0987f30fc5d1475f96ea1d7c5bc4cab8ab6155a649c6cb117d321e1a593e4983f0c14183834b037a0bea44ac631112915d64f5857497d32f6c37e8b7c8ec71d8c5a649eb81fe040c4f545578242155a590c76916992ab651286fd13cd28ae99c8c04943b15542524769955a1da24f6c3a3244527862c18c86847f150411f491d8cae24724d5c56125e921262d3884890af196442b490f84e6243a4c5c15d131502960528a1c8f0315543c0499193da0442060c555018108fe29c823e9307057c4c84831869a478230ec61d146d188e005865d0c96188c5f440a1814227823f1cf711f963adc79546f18baa1bc23dfc6cb0d9230423d7c0b917f91e668ee92710f311b36302916a8d17126450643cf87963d0a164c983135628aa15dc2c905750c2e04f86cc8383070418542eb86f249ec9f3418785d60a843d7858b1862061a1ddc4c516410bae17583bb0cb600521ddc2eb079e0a843d7801507762ab2175c01505d620ac1e782a10f5e1a2c17685310c9215ec24c8bff10621f8a345c3cf0d160a843d7827d15591a2e1e782a10f5e0e9c4238aac85d700542c58189079e1a2c15087af05da0bac2bd83368c931efc5e242eb879e1a2c2488c0b11aa027464282ea832b19240ca4bfb837618940fa4bb988223f725c7c97b0e752e366f88dc909f6378a11bd38f046e4f3258ad3911f5d068e0d192c4879f005415087af162a162c32b8c31079d2dee79984fb1fad2c960e482ce85870b0c0f84b1585421ebc618876895173f4427d8f2a9393080c73e4109898204224bdc5a70b461c6a480c9011b912206132888092d725ec614475b987a1d6c61d47af877e3c1230eca690ce629e22f1c6ad0c3a031a191c32316dd137602892e484732bac3d7896b077e08e426e8a370702006c2ac8af30bc6400c4278b248f431e844f2423984721eba26ec4dd178125ae1df8caa8f5f2dc400a865716591e863d78356877f0efc57587a1077e00545b8868b178120c641892348f430efc4b58aeb002a195c59686570f422dec4e48a8b0ab648d43c8885106ae2c525bdc7a10ab2272c54692350f222144592c357162d25ae1df88831605099e133896a952716bc82949d5a64207b2413c09f013a2a4a1dfc827077e299c41383bf16b6267a478c6c513a9209e1df858b104e2c944788663002923c65ba88f116f1209e44183bf169a209c5924b5b8cae0052595c1ef12e64dea592c3bf16c62a6c45589de86770cec98042d186560b42556cb7b0ae62ab21dfc3bf165600545ad85730cae2c945444b5b8742162c513899911e2211c1448a2096a7283424c80bb195e0d5a595c883077e27d2586c6fd17211a8e3398bc48be31bf45d443bf91061a8c00a88ab077e198c34586570be10efe4558b0d16560efc32d8ab49657162c1e792fd20d12c362c58b7b25fa2352351c8830d4600521dfc3a1077d1296252858c951f089c85646a38d4615cc3318657164a22f62f888bd151d1a8e2c58337178a30ac1c0875b0d4630a257ec07b094a03b23d0c3a10f412bee3b58b74955b2c945bd4a9f95ae1bf45524a4598121bf45c44a338af628320d0c1a1185128760ff8e7c93af42dc50b49bf89322e3a3b1c76316f113765928573002908e600a868b166908d60ab811d09ba05bc11c8235206901d61ca8074937b4fa46f249b5808e0f9a4afd1c527c1251e8b081f2928b3edc77a81471bd924de07990cc924717fc013488d92961be2442c005021521d6080856125a9190e32189148fc30d2c66e452386f22872280c0ff029a148c280479986f24872360c4c11925148e29187988a4f047436042118f224f9c0b1852704211e1e3f090fa855f05541b680ff0aca028c9f387a70fd24004187828f055e1e1c6a0472986ea476c3648b8c850f476c8f98728817b160c05e895e835f12fc49b41918c6a2fea077c287004a07f41cf8383035e03bc47186790321215e09f86cf022618749058331051208343038c5e90930e8c0db832902a6322202ac633032206ec02a44f18ad213c240cc6c50ea51ff625989468ff74ddc8bd47ab8dae044a361c565014635ec8ea86c2802704fc2ea83850ada1d2c1cf827903fa24b401288ef002605fc4da89928f0718940e990968ecb417c12c46198aca18621c3c38712451b7e08f85008aaf0c44280c5011ea515262a48f528a47148c3c1445b8242047c52242018402274c08189fe840303fc0808b5a802b080400a8c0f08b61dac5df445b840200540298c0908b62e245198c0f0eca304c9b38c05070a04842bc858b140e155c5af84a905d6027497d8ac88aaf0dd4188940688b7080400a8a33181e1d946099367180a014c60485790b16281c586818309520bac46b9127013a2d7c35f81a91591107604e8214802b10741d4820100a61d8c00a8c09140e30541b7855716be20ac22d8c0508a62e222abc319248e03fc3d387910e321e744008a61093e04845c486591592098c4218b0a883b155c78282010dbe10745df433b86761e8a20ec201083a281c1d087a105da2bf4585441d8402014c3d58a071056) (ReplayFast.packedGroup 6 0x2b9a0b5c37902d608523b1c0ed1ff6058a3afc1990e4309f4390817f146d1d6e41b89aa8e9b192c09f85d5070a0bec45a8c5e8e4309f43a6872104c2272c1bc809d162e4abc16dc2db067e1dfa3a6c28304fa2a3239ec5a31c891c8613e8289165d1c061cd80b70f0e445a37fcf351f62050c77646d392023c8a24cc4ff09311ade665809d140d1abe13e80248d2f047c0908a488ceb0d7c01582cc8bd7027c2b284a302d1167613587c48b330d2c96d459787fa224c66b42dd807a0fa200ec5eb003a1bfc2ce859910d219d200ec5eb10f21fe443588610cea165c309400185ba1abc00e8701000221fc3e790da83830e8c38781c0802b005435b44ab802a12aa345c015174119ee00a8b808cf3005452c464986f2225a323c3290e81188e0398065087517f62c689f4890b12141dfc457077d1636513858b8eba28922becbf50eba2fda280c31b0a0115ee28b91890a3115e671f90f2845332041148723270915ce2b2809f18dd15be2e688128ab71d343a780268ab30dbc3d29302890315b4240455580d2100a298c3fd23ce17ec3a044ff89fe28e43628a3e89ff1b1c680429f853e1afc4228d691fe90ebe1d78c9b17a513f64de84fd1fce105c7e544fd88364f0a257c2d70ec912a600a8bf08933261c53d43a187422de2248c72b1fe9121662a848397b61d8462844578eba1d645eb43bf97ba1d9c62943af84e609b456f43a18eba2dda001c01500050dce3ae8c3a86af1d8453c4199802a066219bcc25094e2faa185c09f182508e61368ae0832709f419289c6831342a46154187938a048c506418384e609b456640238d922e5200ac023030e060c00a876b15f628843b4855b06de303c238809f0f5220948988c24802b008c0c38183164200520c3c0150cae060c01181870ec5060e0c3830b032606240c18023070a4d2c1df418983260c2c1c2934b03260c2c9b38023047206242548b6b0aaa15f20c4c18900462dd2185c1890046299a0c9c18900461d7a0c4cb5b030e008c4cf899703060e840c4886715350626011818913be156c91a879110a20d5a0c4c02316c5060e0118a4081830c6449440238b16008c0c440a78bfa0c1a011c0a70b16333406089c5014e060c9b3858b199a03045698385002a15cc3ab86bf0662008c1ba9247117e1c843c88ad70a5221443118859143a12a455d40c183060e1400a85730eae1afc053800b26ce0a04198934b0616265c0c989b307420cdc25487e50182286c383862313f632cc03d83110296279c08b8c1e866f008c5104193814e060c9b383852696005418585730eae1afc2c583310da6098404e9235164e22fc3d481930f1e2bf2185ca17164e2c7a140c0ff0206285a0c1c023002a029c2c58491248e1e9c3d687e91122265c4c2815d0662333446a818317824d2c1a8833706160a042338589036230fc16386bf06e609c460588e718a50dce58c873f0892267219bc02319090a0605380230922491c3d4878f0b16333446a809d15fa1a5c31b8183178209f419880ed00ee07dc9c592431141060e01184910b16029c66688d511560cda053c0231512060c01180a7070a00542b987570d7e491c3d387e904fa0b1c9a28a808307008c053801516e2060c5444193960e188c59141838046198c45e4053936e2aa2011cb5b0046192401184990af6235c5ff402386e6064c2c583af0662060c421802300a6119c2b78281093230644458a0b195626fa140d39f0502163442888530f221e74923896f13cd0a061858a1680a72074029402383260ebc9a5858b0306210c1b4837313f2120c01181970502279c519828f06221e02140c9f911ae12142bd807b17d5008e1b983af03264d2c1a682810b16060c198884313f2120c08182a10c66115c0298451021e0da41cf86870cf607bc03b92ff0102417c011803d090a279c1888ed11dae3b3c2f3840b2771121646b889d0af60c445c844839832270c50b44578c2e25ec3a043af86e61d6c2aa899926721e44428848486e7220c1b98899090622642c58ccd095d0dce1b98bff161214c491a879110a2115a1b9c37308ce014c27e83af133113f602984fd075f0cc431983ae89fb25ac923879110a2156c1ab437386e60052242c35712d50dce27c8193050212bc3238373112a27ea1b9c579144e1564345858d10aa207c4288887109e20f43f6882f141a1e844d983ef115218341b986710cee19e424283b50a5e13f427f86fb02421cf419389e686e727141b987530d7e0cc44218cd30e7a279c0d686fb06224afa323c19309f222544fc830a895f2664185849912d512965f18beb22862fda241cbff06161264324445786ae19220c9d1930326005217ccaad1435064e22b89cb1e0a195c0c9846708ae22641d082f905120cc4241834b11ee279c18889c504ca3df222bcf050cae064c233889907420be492387a70f3a12941988483103a0d2c58388f715e603fc22b44a5a48e1e9c3ce83a10662120c40e834b11ee03fc5938aa5157a115e1888cb28327064c4e582f90b16333417c81930cae0a8451389c504ca0a24198863308ae27ec25786530d5a25fc595910f1229115e2ac807b16a5064e0c9855b05f2491c3c887ad10a222442528b070c620dd42ad8657166a32ac198845715e5064e17c865b032518a69e9914a8327195c1988b270c5232ac0c98aa48c53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af432c8bf28c8f182c254856d06de0e24415875717da1afc2b092d52601182e07f810117da20ac5ac455393f62fbc5fa84a90aa62d6407f83750636181c52e811f270a249c65f833d0f362fdc3f38609918a04fa303c17f0951154e25485530b7305fc52e455393f614445f7451593ca2faa288c11f0b0212a46188b07222e1ec43c8851117ee04fc41586bf0eb62fb2288cc31160e0e6c19590b727e62af407e82830b3d143e52e836f072a06fc5fb83e717c62fac94b87b10f2242dc32d8abc87cf4a0c5f542f19a362af2174c53723350b9e2c288d2839b332c4e941bf8332215c1f381990cb2482c2b68633037e195c17381cd118e24742dc91c90d56130c262895705d213cc8e0810b007207c2174cd4b26c10b9e0cc856d0ff907360cc920b039a196432b82011996191432880af0c660f8c2f682e7116a479c47b42e7837e18cc39d41cd833206fc32286510cae18cc39d88b5039a0f8c9d5829109660b8659b91c4839b0f9c0cc81bf0ca2191490582e90c661cec45a810f05e215b43ab8369061a0734259894f122d07368f388bd13f60b9ca038bec837f066490582e90c66196417886dd021e06fc0e681d318ce245c32b86d120be02bc9e5850e837f1b3c08983e703320bc417487350ada482c36e810f0d9e1b6c31986590e9616b4305818102ba161c6928593015e12cc1f18511037e14540408007089e154428485531c32028477c8eb305c23b022c4cccb13fe02745604553815e17b41008ccb1cbe38847178e4b05c20f345cb4515833215b42c385ad0e96260c35a865902ba182c28a81790a12154422780950eaa0d9a28ac515015e01ec6578df11b5a372417080a08a2b02bc087850f8bda143a288c3ff001e004448842e98c660ba43a0910f0e0e044a174c2e907ce066490586590c661d04887874312ae1aac10642e985d206621f3c63307cd143e0ea8e1885e30bc40cc43e78ca219140a98646875b257c8b342f18d3e0ba62b685930b0e215c0c042e79706048408241d592d626e203ac0750ec22fda03ac19904e61a1c1d487cf24162d641b5831900ea041425b85e0835b2ecc5538bad0d862eaa055cc6116222b1200fc26d013a0b8c428401583a6075430380150882007c2eb855a803f07540e98015087e007c05582f1220a066428784410b26177c83f40ab83320bc40ea81d3002a10fc0d6801f0a12143c22082e905ce072c055808f0aa215a483f42e783a607340bb8b0e835b05748828d60802b074c0ea83ad002905ce1f3941307c9005682f84a9003e00542c481730a2a14dc2c94173802a007c2c489fb035a045c18686fb02e60b9c3f787910b26154c2b685691ea61444195832f11cd14462f692eb16ad05ce1788b82802b27ec1788071003e06b408b80150df614442548b83061a0b9c3f787f30f221edc304839902e619e62c18bea8c13164c2b6856914b634dc52b460783a6007c0ea82f100e206b494386090c0e220c00a85890a2a14dc2c4859309510b8e1c88b82802b045c186813501f214542bb85850cf219ec34590ab0f661fc4171828f00290eb682f8882803f45840ea899d03a610fc254899f0b0e007c4ce81d503a610fc178830d170627ec0bf8bb707220dbc13983ad10021e442388f0717c5007e0ea81d3087e2674254899303aa074c03882f1027604e44a58587087e237c2c981770ad631241f292c3003e3a6c72780d11bc5007e00f8ea501aa396a00fc01f1c0a03646d6401f8bce007c74b80d11bbd264e0ea81d3087e2674178871d13261c540e98df11fda07340718f9c933f0bc409c499d83aa074c441499397de1bf45c1486590ca3ada44ac38118e91fd60fe82770cbe264a037c06f1d711af65bb8c3b0d9631521adcb750d7a313c3658c32858f19540c78b4881ef03dc1b341f9981a0b1a0abc39902ae1fd40fc8b9e842305541b5809d0421093e1ad824e88b3110c24a84588c87080c920809704aa40a4815864291074e6444188951bc526663488f3e932f047c0908a4690d321a422d8b84930f29fc3ac8a7c930b288c3648a148b63169c2d8496f9526455a35ec6c70d9230d2265c6bd099604da35bc20b0d6d25ae1058ccb013a27da4aac74b090924f6494895480a7332c029809d13d115d62ba89eb139d24a628f8047249924062b2809f23ae4bba427cb7501fe213a45ecee7117a3bca3d2c7a50f9e2ed2166c32b059923dea0a8e5a91cf15f45db48d783e207dc1798cb091ab09cc1348b2e8be71a4434a8efa800317cc00048bd88163b7a431c62110c522ae7988fab028a378a454cccb040122660998b5485ef07bc17b81c2909b1974426437f86420dfa44bc42d141122562078dea9107106c5dc487f90ce303a351c6a317ad21e67b98f7909f63c4a435c11f179d21a622d811d14bd219e585867317f921862168bac90b346bc98591f88d471a8c581485589e61d0c09c8d5d0da5214e18d93848f2b1e54809485186de24f2427cb7502062842422c32f1979044626084c9022120be2ef813f0daa13042c2856d0e96154423285bd0e1e31841fc84b6860b0c94182481d8ada32323fcc6e524991fb619787408fcb2fa45e747cf8ece2fd23d2c767176d1e863ac8c2a8f0f1d9c599478186de32623bfc4ad12351dae15b885b06cd1c6618c81030e311da61cd8c808ecb2b8410acae50eb2) (ReplayFast.packedGroup 6 0x9fc30f4503a2e6252c05444ef9ea603fc8e644a991460662252c4b10331127e67e80db01c237f2124c311049112460bf8198890f10fc441801a887701cc75c441f88764fac00d43cfa796006a1e6c3cd00350bc628285290a050b3e339875e82e7024c4be401f866607ba00dc01f00362eda0aac13324ca236447e936e80b7177c235867e803712a40bf84a902e6006c02d86590cc60bc40aa405b93f6016c52e82cf157a0de404e922f15b614843cf87d0803705cc00d805b13f617b49778649090e0f3a167c1730036016c4fd82cf0bda192420f84878cc62ae499c8a90859f05cc00d89fb059e107c07f8b58883f016c25489fb25de19245828013156d0ea607f8852859f05cc0aa84a90e9616142ef846516321c84012417382e6006c5ac417393f6016c99d8bf68037006c02d89fb02e62fb40808d1325de2af43318be282e7006c4fd805b17ee34dc5f6401b870205cc149831f0d1a006c37280558e860774167401b97ea05cc4158381003601520b9c9fb00b605cc07e92eb10562fda0b9c1550952493437586e517ea15a426084ef249a16141d491330c0a05cc8f743a98ad213042778585114a05ce88281731a4a0152055c585204a02aa0d6d28b076e38f463280d121e1016e25485b90952016c09f86bf0f4e20e43d1900313f606b44158bed0202158426d852921562e0c34692850e4109761358cb480b709745fa8055090e181c02d87a9104a1e8c80184a902aa29745ac85df09620ea45f584a5170642a455e841f160d121e5f68bf704ba2fd44fd837d0c0e016c02a8a5d16b2149c1c0801b17050f9e9c6841c84bb097427c815485670a0c0cf93c684bb09742dc84a884bb1e8c801846704ba0ea45c1425d864e1c2c3a081ad0d1a07560e883c4835b2d6402dc1550952016c5c187a3200605fc1d48a5c80b712a42c2825d05420acc193870b0e7e1d042e7805b0ad612442a3854b09821d34956405b864e0e7415089fb01fe016c193870b0e8207449a2838303aa02bc0d6810f1c3106b682f8c6080b71c2c3a0873f0b9e016c0d682f1896e177a0d6c01f035a1bda159cbf5095205fc52e8beb04ba27ec1ba87a70fd21e8c80184a917e61d6407f831b22b62fdc19e860884bb27ec1ba87a70fd212a4178848704ba05542c2817f0982349407f849117ea1b1c18d8be305660cf41f38a5c89230c9c3858cc50e8109760aa82f109220c9c385825c89230a8408785ed090e1d445fa866f0d8e3bda243c2f117ca2fda178c2f1170612a43d1900302fe121c5ef925b14a5121e465815485e32e0c25487a9104a1e8c801817f05e20ea633c90aa85e327ec0d48a5484cf31245b9405580aa2fca131c73d12a61c6a108c15b1d3d033e260916280ab1d645fb401f80aa1a1c00f84a9075209cc0aa8b070b0a0e4c3d2876117ee246c9058b5917d612dc05d8663157a099c3ee821113f501565f984a902aa16146928be3003e2c1c13489fb2532027c3d4878f261a2faa00fc83513f6007c5fb815514ba01543ae8bf5019e0c540d88b82819f42dc3c888010f521f5413684a902aa161410582f10ec20cfc5f9890704c5007e02a826d13f6007c5f981bf17ea0c7403a865717c501d66a0833f0a45007e02a84a914ba27ec0aa87cf24162d640d8801e80ab033c52e8abd00aa2fcc3b080750cc62fda02acbeb095205542c283a9157a19644738d2517c602e494b8583088612543da877d152e121c33883ed26be0152067cabd13f612a42c380cf17ee159c3b08bf31a4a2fac49a8be2819f12a432c838b0cc62fcc8fa87cf0dba033a20ec41d0e3e124220ecff30e4a3fda171c2e30e3e1cac77f42e39dfa1c94780428d837e2bb20d6c0cf17da27ec0df81ad051a0b8c5d98bab149a218457a42e38ac206fc09f86bf03f22e0c9b5826117e629745838cb517c50a369058b58835b06b40098bb6835b27ec9a681bf0359033e4fd920b02fe17b408782e316862ebc5d5855d019e027c3d38839083a2bd414680af1c310a360bf920b168647dc240898b0d7e0a340fc935522ee2e0c5d8830d026633ba20ec1bf02fe482c5a180cf0f4e20e43d4878f013e15745d9879918422a9c05a91f70d7e07e49aa8b8324ca2ec2171c2e3037e2fca171d20b13f62fb40aa8be316b215744878273101202d493282e2879f2d3c99c8be082ab05544fd42639a4a2f8a0aac41d17de12a40aa8bf7037e15b49058bf316b20dd41e78bed0ac24c0445f85570f4e1e4435f8b830f3a200409f91f70eae2edc55e834b0632127c131811726822c1a1e7c4a924162d641ba80ff26ce47ec5db8abd04de02741dec163077a21420aacbef02aa2edc1e7850f16b11446080931b2601143e254817f0a2229721e7c4a926761e8c801817f0a2a29720aac41d17de12a43b08bf302aa2d6499d87a30f52400c41293df14ba161c6928beb17c606a604f8b9c82ab1d845f9837d02aa2fb498087a30f4e400c41c93df1356297435f8453170606a455e927510862c1a0aac5670e8e055425485690a1e2fac2c3857f1a4a2f8c976809f08861e8c3d48797104a12f41e78458883b154c5db857d17de2fd44fd8553176e182c1b7841d11da058c5f18663013a2af220ec64716b2182c254856d06de0c743d487a70f221f543f488010cf60cfc19e93650d7e1d5c1c58abd04da107233dcd1b0ece)) (q (ReplayFast.packedGroup 6 0x27425886490f521e3c0b49265016a03a4072849700ee06dc13f819082d303fc32487a70f3a066404e8587050e119a09ec4910332161c1d28ccb092a04f45a58bd913e615940b48ad90a9104f61c9849508a202bc6658b3512e2123c259807b027a289c5bc867911790e4e2488a2715ce02745ee839310a20e82143c31b01fe0a1c0a88bcb11c201ea3bfc09d0416492a060c0c1117e222c51344078ec22ea2060c1990b0e040c45f8319099e26fc13980c11076484c3f3815100f61dfc20347e786d61e6c3ce87e71006247a4dfc1bf144126f6449890689cb13948d949b99c623dec06a8e8689c7118c02384e3276526de16291bc826f330c6248136936b15a40408ce71295269e253849d181d1f1603d87c4933f02dc24c499d9ef63e8c7d481e9081a37624ccc0350889264e1e190bc930b0c545c9497d9f9e3f842068dee91b3236496049739f8a37942068fd691cf239c7c640018e4600024b5c497066d1c7e20d8ef302823cda280cf35082e3cb21d4c11f0b020ea407f831b124e140419e879b0e3e4cf24afc40522c20c0a1abc35714fd254e2068f2e928729f449ac76714a1248e35f8396923b26144ee40299eca00a401a8ddc922f15d40878aa11db1244618a831d15450db61b7836d13891dd60808103134d154e50a80ff0a4f2da408089dc83ab149c4e24003800614d429b81810266499428b85190e1e0b5a001c0030ad215ac18f87750aa604b4346859103aa1104446c1db254222520eac39d000614dc0ea888d20be22ea0eac31f07020a4c9db8289205e07522a9c31f0702000c2b48553052616a448893891c7e454c30a868d03a2164422049118a6a14dc90046078c0e27c22c5d2df0b1627d2487cf871f22105c6ea48bb8e1622ea483c61522be0f121f3d06307ce41b247bc3a305e1053e03d814e91db3ec47d1840b1f511e6625991a68b7709e41cf81fd070634121c6c46309c503de0ae838d01ed09de13b85ba8dd30e0c59445bb86521ba43cc81b70b7625cc3128a8691cf37542068f8691cb3e647c3840b1f1923661a4914c91a73ab43498ea2918b0a1405748bd81fe1d8a127c325036e093a259c4b30331228e07c92dc911b16149f648858746378a441c4fb01b621ae5bd8fec89f73aac73984fb1d35219659b873722d6121a153c2a71ddd21862eb80428cef06fc48b86312622187c33b8c4d221e0a5c1da937290b30f346ef48579d2e3a6c2058ea490a73a5c20c840d1d4a418c74d48499cb61eae725840b1c9d16663d58396806f00dc01d859890873fd42058fd084d3210c13682691505210e555826515f105ce2b484c123de05cc2a843f7a2460fda41ac5851631209e1748610903b1d9c5df48179e463eac27d8fba8fef31143fb8bce8ffb12cc2f047f38aae327c22047f187864f4c47247ef81aa037c6d847d5876e155a3cfc0b701ca31bc3c585210f3d135e198832517490d063a187410faa1ab2176c2ed0682135a3f4c917262218f43ea907a8fbb18049ea41b39fce121c34a8f91039e3dd47eb8fe70bce121c3438061283a08c40d9868110ba1a547c881db1eca171496387251fda033411880610bce06cc3e68681102e21741fb92c709f21c747a244f1895a42b2108c2111e6502c671380b109e11f563588922816317fc05847d1813e02e424a80e70f161e3480187910f9f312c8ad47b79fc23fac2048fce8f4b103c2058fc88b2b2a2c7e04407942e157450343d1880e0f421fbc40707ed108620385948037108400d44198832006a24ec49d0035125e24b801a894f129c00d4417882e006a20ac4150035104e209801a8823104400d440f881e006a206c40d0035102e205801a8813102400d43f387e6006a1f8c3f10035106e20d801a8c1f183c00d47218b063392060c36b01811c063908fdc8cf3332c33c46098e3a1822163c5e910c909ee13d82c68a9f0e2442c448384ca1c02159c32b05650b361c082cc88af115c241423f8a9e08fa2b7c69d0add1e662da8848818b154c062467586a219d21cbc81d00050ac69058002846b0e5c11a42af86ee0ac2102c391055d024e0498204801b156c00644758ab611d23cbcc130eba30523c3cb330eba2cd23adcc290eba30aa3abce8327de11023a8c5d113691d3600888848a570f0c37c448d820a4d9c2334489891a14ac244473da222130463c470381fe04742a4852128091b4e38189d08d831b4c36087219e6e13ec7fa46d39fba1b0634a81b48d6f07f41c1839f06cd19fe1948b6e82ff03cc31b817f06624a0465e92a082ff19fc0bf868b887a121c2568c9e82ff03cc20280730e820c9c0bf81348cff1d0c193832d021e22342b486c080f701ec00d467b9972006a055d02b0155191e9c5864701c6037472946798d6e2b22323d3b51921073641381cc8c1736e46de80db1b5d17b600880050217042c2abc5ed0aae1b4a304c787160516e62dc89f48c0f04045e441a183422cca2f6c9430da513f630e811f0b81110627e84410035165e74185968b9f1d9c4358a508b7304045e6457d8ece28922abc143028a36fa22fc28113bd05962b2845f02c9154e2b6800287df0fbc34a899887df3c743448f1a87470fbc00d424f8746095c12c82032292093a294c26525ad149e07f81011529148e2918c3b0d962dda291c6c50d8e2daa28ac5d707d5143e2c381988a0b) (ReplayFast.packedGroup 6 0x3f3252cc121023a26b21d4cc29183a28341d48b6294af1d8461546658cd2199410e88ee8b93172452b841508123f9252bcfc3081e3f4a52acf851f12103c7c1499993323bb2529cdc71b8610546e547a59f16102c7c245c99fde1e947ed4029805217247b244139be23fd42098fe2949b12ec14588e48d071a0c7d54915922a3e62524cf311e56102c79b49d3839e0c0a4cccee508163b724c4ce4b082a396a4acc989069233620d1ce4f081e396a004c49712e60024354810503460f960408065104d068e174897313a213240f589d30c2219f41f280390b0a078c7b281eb0b2615b40c088210266068c1538b39062a2d121f2c67d0c2225cc01c89d10b0a13240f18f6503d6274c29b85930ada0604410813303460a9c59d8315168d0f8e1b085df12b10d8684d83e3114e0f942d18361090d14de1e68fc4801323442c2899912e613240f581e303d2274c7b289d10b2614dc2b68ce30cfa31c4032917d1042020416982a700120bf41dc8383039a394a4e8c58513a126662c28999090e229c4e8c56919cd26662ef909a91a3124446890c7238e2b541e18bf891a312444b984c918e21fec0f488d08d530e8c7eb444792e62664319856b0b26143c2c286a921ea28dc52484471fae3e3406d8e9a933315ac23b85410b25111e228897307e607a44e88999081225cc0f581d703c6274c7ba8f65006a172c2238fed21b61f1c40687bd07aa083c40884cf1ca6448477544478e2a3ffc16c84470f6d26661f8840912e621ac7998fff0f6e07ac0eb81e313a63dd47b28999220d29264b9856b0b26150428786a90fd643d47c38fc501b63a5a51bc65708cd25ce4b98a371bbe10246f14a47881a37b251cc5f903d237c47f18a39081a3f443108a3f88d612da51cc5f914723f8c20881e91be128e62fc8fec946f25cc20884171f811a0e7da840b1f490aa6a01819c834b3e347b98fab1ec23b9c7ef8fe310221a0c0d242a785520a9a519c585144527de4fb8c0e944714e42c949f793ee305250ecee71dbe102c779423984721d9c505c271156908e611c89ef955e02744f749ff8b0a164a4fecf3102863b9a4fdcf3702863bca4fcce5b0e6238f24fbc761177d208e24d8c0e82c315ac0b0901e8f9f06a4411882d20061eb43e740cf8b0a033a4f4c58513d10b7e2c28311068a0b7a4f9c91b0ef121062ea884093d713044e149e98ad6164a4eec58913821b240e640cf8ad2033a4e9cfab1f5e10247d249d19f1a3e442048f86899313247e28fc1081e3f2a264c4c91fae102c7f344c9881210547ee4199899206622c3c587033106460c88198816302c40cc49cfa7fa0662413c82703311ff63fe81988fd31fa40cc46118c220662278c4f10331270e7138198906b20d40cc417382e6066233bc677033102ae055819882ff05fc0cc468b8d1606623fcc7f90331232e46581988fd71fac0cc49bfa3ea066202dc05b03312336466819885d30ba40cc49299252066249ec93d03310b9e173819891bf237c0cc48c7918e06622f0c5e1033120be41781989237246c0cc448189020662009c01303312296452819891c323840cc49b998c2066228fc51f033126d69268198827f04fc0cc4995a36a06624b8cd25033124ce8fb8198923324640cc492ba1ce066248fd047033116162c281988ad315a40cc44ad895a06622c9c593033116462c881988b1f163c0cc456d8ada06622b5c56b033124567c384191ba9177e2ef8198895f17ec257467d8cfa066245fc25504b640a448a48bda0e2453a45dc40b1e611d1e0348eb886af0d5c528443d887a0f3a31cc1990b0a05ca188c5cd0c71055e1be874706220a3c0ab933a8e0b1c14644489187463cc2447c5d70881222e444800520192146965815084a7094c595449f893e26e241dc4091b89200e4c38a788fcf1f9c06b80d91d911f9e73380e31cc51e5e03d8d028f174c1465d475399761eb4448837d0ace1cb43a94729897e24ca264c4c90c21161e1c591f512ce1ac44e844b182c2057c01043938f2e2efa053c345014e18e21a2c5cd205d044e089884d096d015619383810dca0a4c02a868c8683223c3a9432387022ca41ce88bb03a20c8a176c58120250a1e71f9152847b25fc1a0416f99962afc04e89fc82d30a240b480b517ce05bc11ac69f23c209641a681d315d105be54c84b102de02bc0b480b505124b220b7c169050e2f9a077c0ef125905a61448a99096212cc03d848f02de039c3c5900303120e4c0b4869f049d06261cc90d882df05a454c84b1050e19e20b4c28902d2161c1a284b300f605b4247816f01ce1e2c3c690030f2208d465d8189166908d649589ca82df2a640b48587096223ec33c416989662a64258807b091e0e6408e816f0f621ed43d987910f1e1e7407580e702d21ca433c823d05da1f9c51389cb13be1d1c11a47e7813e305499d8b5e8e5319640df89c0846b0ddc11a458789662a64258807b0727279c5c487d117210cf60a08e20850f0e0c0b68ae90d3e16ea0abc1570f4508d614783110469064603289b482d304749bf41638b06047497190aa827b07f44ca825481cb30ac09e80e518aa124425c81990b0e05a40c88163013a12a45644191895228120b4c4a916b9058e18e80ff10a2058c19e87a70e521e740a8807b11c230f2072c491072606645808b4b17b22acc4f98bbd01fe))) (q (q (ReplayFast.packedGroup 6 0x36c702408381a6038474f40498f3218c4259876d0e3a1a1c84886cd1eaa219484490070106012486482411ae21a0442e84211cb603847f342419c9e03847eb40499e9a38d4765802d1f1a3c640248f6c81ab3e4471a80d51d19072e0088015013625ec13f863109661db40df8799004a25fc30f866d031e156c8e286b912561adc2c980f78a1e060204dc631096631a43a0809b01ee47140e593e10eee0ed20e5c1bf08ce12cc239827f0f32072c037886b036a03840ffce5f0a9a393a0e5cb0f084e220c0da40f78966141204dc631096611048b381e50c3d0056008863109661f0c00a81390a1e25c446f809b18d22d941d6409b92f60b843b640158f8618c425989ff002a101402bcb51086e00c62eb892a802b12cc17486310e8231a433e83f900ae110401885d5002900c64e38180802b12cc00a89ff0a7a177c46581bf074e00c437b827f00fe16d412a811503fe19b202bc4b318d218c42ef88cb0bb60a449f081cb04fe2c3a018c297057e0adc84040118c6206fc2598057002231a407b85db0482121c04d803105c2232c2ef87ed0dee1156142926e806312cc07b801118d2176c16382e700610b1e0659315058d0b864a58139058f24ac2878592806306fc31884b300ae004407b8241090e026c63485db006247141ee85af0fda1bda04dc631096634443cc40318966004463480f70bb624ac2c9850f037e119c318805704820764197809b00623d943f782e10b424644715409b9bd63f9c06c8ea4806306fc23386310966015c00880f70482121c63485db0e3a1a1c2e2842110be0b842d086f70b5e4134026896d232212cc96182c70f7a062c018833d0236066c04d877285c3327c5fc82c71336125422d42c79b920364739403180f200c46df424198d2176c25982e9037e109c01e867d1256119c2c9850f0272032c44181e5036903de02b8631096610dc07b8601129e1e6207dce4b1cb638bc7108e5f0b96006207bc6310966015c4a78c5c8023015c31884b300221c1c62e894f0bae004446584b30bbe18c43838c5d05220fac24381cb008e101414280c98cf20cf2008c631096625ec3b680110a1e25c446f829105c20faa008d11b0f3212cc318876d12f606fc02b8139019633240f28487166e1c6c82685b5001e00446c0805f0b420cbc8448bf91b6e037c70240919b5e037c6fa405f850a19b202bc631037e1c7425986870e82443c04889ff0b2631344bd911b12ae143c59b8605047a04e406581db00ae0a1468b845119923a7c0648e9100be3a7474285c5058d017e02f88f309563a92064ce711cee39d423f8e6c812318c43a084b30ad215ac64e860518ba231429c86310e8212cc2b4856b193a10143028c5d0512060498883ad0a6a14ec048931f06aa025c1a987f300d2412435f807f050a008407d810f054219e472981bf051219e435080c91c0a28f418a86e325be279a064cdfd1c8238b423e8241162d02461448181096618c464e93110e8210143f9806903b6109c30283ad209206fc38e86871a8e44fc064817b050a4a8404880f705420a5c37f84550c7a17ba22acef30842217c40687bd1566383c22a8eb49567385499546ff8dfe3d942108e150b8a3d8a2f7cab302863ce47958e211e6e17bc7894ab39f6a108442f880d1c7a11547d2433d9c320cf46d6496392c6344c60c44119ca6393c2088dac931326247294aab893a0f34685457b8b0a15ea554c9eb139e45f421e4aa79196327c9884823904630945538823892a208a553c4a317f91796607849b17f900662f28613218a0062549c50f02f92a4642785270ec215d2119c4bf02020fd42b0823294e307a40eb87fb04b11a5e34b8b99023a29c23fbc83b0fed266e08f8a6892a73b4476b840b1d9d241e24b849d17f90a9e1538fb29077047c1ab4417882e3ca44a98dc6882f20ec20884171e4d1d3e08790cd07024ae236cc0691cfe224c18945538502334422f45278a4e0a84081855287f737ac3988dda830b11042568419087a27ac0c2851f098215a42c2846507f5112e14584bb12290fee2a8874b15261d3483641858a3e1b6426085691e86041c4cd81090b0a12b42528ce705be10f482f844b083215443a7855b12aa12440c283fb120e415c452441998d6363420c8d6288971124225802707f60082471c673139517de06586af073e2a4413c81fd11c617dc2e6855b0d6e42449bb90e5125a403c32d902a95230e0c065827903fa08bc0f0892c94a7125c3ad49999df61a5476645019522266200ec6890039106e52985010832106c794483b9076370a476c6570cb202ba207c40f11d91d4620484151f1d103e2078409082a3eb2207cfa7081e3e822f8c5f118a909be2ba884f04de0752271c4e30ea12a8e2b58cc29543118c2ef4a9580d2452c2008a949533038470c4a959dda39ac06a8e1a95232a4420784151db52a4677484091dc1296676284091d8d1d6e3ad8bc48827104c421c8431fc5104e2098ff51fc6103c9308fec938f0cc43a047a58f4a3e4a044c9c7194202220d1c1a31ca502264e38089060d278e52c89e2816302c433e40f5898203d2545ce971d36102474f4a899ca6392c2048e4e950738fc5fc4a8186e630f253dc8e7234a4e1a533c9450d224e2a02ec56d00b929762d1862f062104f682f813c948f1a448308a4694b71a44523cfdf148e) (ReplayFast.packedGroup 6 0x49c15e83cb141a2ff460e83e70cb220ac5658c19014608ca1f3cc1d1856049c0448bfd141a0af41e5809f25da08cc3d18c19200623842878a69030242e41448424824f0af4044813d047a15ac4b883d713fe143c1f382890cae119c5348c1908fe049c212447f941a30640d78b6287cf08f438e86570eb50af615e808903020f9c21bc13d0ad625c432d89ff0a82247c9e992370c6a10dc3a3893a87cf04f415e818105120224174823d07ce177c4e188e101fa15dc5068a6917fa30742b292ef023e1e8c2a4900316c642ac212c68d17210f9e50682bd0302022409e823d18322ff4080809f25de1e9c3ce8635086e110449d80770e8e05442f0875318550af609e823d0e3a143c248891b0eb5022609e83e7092202242f082bc87cf08f4044858512e204f42ef83610b26178438e81810512068c1f183b5121e17ec83184ab05ae2a8c9e743e38e3a01a48e983e6834706042ef82e9104e19f42648973217a45f441081eb03c631c488282d30f6e2a2457889dc811302240d182bd847a1c743ad41a3827a03dc48d408981124fbc09e81a30cae241c46841a3847a1244144808908ce068c1f182bd064a4d1457887f1190d0f8e11e8b0d0272265c79e42bd827a12441448089073a0c949a2834b190e0c0c1e18f4703ae191a0d1c49105121c742fc869d0e2a455c192824f12ba032c6648ea8811304f411e871d07be143c1f18289127625fc8ca84c9090e00f43fd8ad50cae42f423381a30e2a0c9404441a3827a121c264803d217a0af40d181b501c221aa1f1c0f707bf04f42c989710ad20ed41b08e83099108f609e8c2900220a34227823d27de46541f1893b01ee25c211ecc29051a113c319813d090e11fc2b488df094a143c1ef818105120cc411e428d802204f42c285df11960d844838425064e12ac1da918523a6168c3f6828c895704f48318401234a2a0a212c011027a10921c8d3ef1d06479c8ca8dcf17f21c7c1c844a5827a0ba40088ce9218d11fe09e8011090e11f601e91f8889f004409e8757084b18cc26443d99c7e0f621fdc50f11990d8e158810e86ab124409c42a58922441485e81390b0a25c403d80cb167e299c45b8db6849f0d54152423b8b1e124409e91ef1bda12346e484fd049e15c211ac4b7027b12cc03d86ab027906fe8c28e8313a248e20bec2850cf105a611a8ccb013a281209ec6a702d205f409e850f02ba1294259843d1bc637ac2f38687057a4e5c6f590771b9a17146ea8c6d1b5a46dc86387bd000e217c916861309c21cac6f7416982fa05a40df84b3094a31c411d86a724c24ec442442c383a6143c0ae87410f0611d211dc4b3094a08ec34f86a724c2212447283ab0d06074c4ac8c6301a6215a11dd07703be078c47283ab0d0508d66658ac6837f05f435384b3094a31c49308679109105f62c8813d0a1e057425284b320be08d46388401230a3a0c21091d3131a16b4003803b089e08ec2a8850902fa0d241aa88cf037d05f62598e83027a143c252898d000e46142d6844f02ba31c401d8401124208ec2a8850923a6108482f817d18c625640dfcd17037e129434380fb0cf2396c3928e5e81f7270407d8e2a847712943a5835106c6233c68b42358966417c252823520ee10940f842358d4e12cc48a905f02d204f425286871ba237ac6ef85c3046a08ec0bb88fd1b9237c43928018847737ac6e885e9027a1a1c6db926522da1a0442e86130e3a0fec3958333058637ba11acc7307fe36dc66180d31b5905a6248813d894a12cc11d8181051205a4353807b027a1fec11a413d873e11f40fe8383027a34ec21e447d815e0b246d644738e2a1c042ca85711175116e02680651e5622447988f511e6d0f6682b857a847733240c080cb07b238140b483d90196129411d8a31013e269211dc169047510864e888a687b312cc2528c7100f6032c6db423b8d3e0f6425984a500f608ec202ca61013e26ca11dc4b31b4638241428dfb047637e40eb905f1c0e3804930840b1bfd0f6625282c9015e060414488c11bf50ed622083e3090d0eb63fb807b1b92056c11b43a1987a30dc3b08bcc8723417c6e78ded1b9a37446f58dc91be217141a0c68900310c9e2d789510da50b868d286d307f90afe260818585be061215ac3a101fe163214bcbc5156a27d45eb86c3177d0a465f48729155909ee68b926f0e2109465098bc9159e30044988b1a8483386c3958e1e839724445588317153902460488e66831f471483f91668193159c1a04011802203241448327262217543f440c9819212cc06ac0f711bd0326008863109660ca4988874116de1c240c0850f12e20eb204dc3912645012653f8583185500562b38563140d004631884b300220054024858511961b4c13d80af0136110406484b30bbe043c1978aa68137026c00a84b30092232c00885850da609ec05786310cf2396a04dc0150966012446580110b0a1b4c13d80af04fe1e640c785d901363d347b280e11c55026e2598011002a012446585850da609ec13f86770cf212cc4138427066212cc3cc88cb0b0a1b4c13d89ff015e14f429d85df0e3a1a1c0c083a7263e09440418e351c2a0cbc210885f0f7a139c13685751c31020e15a810e80930054008809b12f6072c13f89710a1e18c4259809b0eda0f641eb8231047a196c239832f26f6012406a80831ca6)) (q (ReplayFast.packedGroup 6 0x102c795402d887a0794341917d0316454c0078039027a00b426887aa805b1f3421e915300c6215c033804d010a00b47e08f73005e063408d8216805b02143e487890f8e1ef420583a31ee23d740c685c5005a1dcc0cd8125041602fc1188a4c831710f48a9806310ae019c0268f671fba3f2c79b8f770316172c01a84f70f8e1f3440687bd069e067410582a112da133c1ea8451015a046c4248085042d137e26289c280b31054082843d11ca07940ed81cf0d06139c26f8993217a05dc4a5885705b20164269cedf08163b9a02cc4d31f823d847b988110bd2016488e44d38816179c1f98f5d1ee2134c8b744e7887a3f747b38fcb1de63ddc40881430f763cdc34090bd22520b644a54415887a23940f28683082a12444c989fb09bf137c20589fc89bf3cac0a18ede882b10f4472917d0922454c0f286830506073c1d886290e9a38fc424882b196e119c20a8f370e62116a25aca550ea21e9224cc94314f110e621c8c0f013e288221cc41115ba0c2c2be44118ece4ec2021c0430821028e60780a316e9105608f8121145202744d444119c9a394420a8e46805304f41f68029093210e42338c710cb224e456a8a88808739542058e48805312641f6813d005212d42e8804307da04f4208843908ce196449c44d7820a04fc23344b587da04f42434499946e10e61d1808887f712b44f443d1a35e3d6c3a743b3817212621a1ccc909f50abe1be8bd4851f0fec0c041f5827a24ea0efc9ff23cd071e2eb85b283130ecc3b840e38b0202e44f290a50f6a14bc8fe40e189220a2409e8ecb1dd6038407180db1c3236fc87a8e6880f3124424c402384d6098413883e7064a01e409b86c9004612445364137861a135c61c8ae316620a3c99c839f03fa1e8c2488b9f093101e6365875917262c6c1cf8157092229aa011c703004500a621c8972802b04dc2a68029002a303c0c4866b0ade09e424888230bee219c6648ea2805300a403c8137802a303c273854d026e0e0c248934b002a303c0c480cb019a332443388d2826f0054335402980520054607854d031204dc2738331049e19ac1c18d3b19e2461c26441378052153400a81e318e219ac077c383130100a600a8c0f031200a44d3807b1ba603bc34c86910ade37a2014c02900f30054607863709cd00a600a8c0f031203bc03c81370bca062400a8c0f09be19ac902881304163e5c2df85d70bb200a47c287c1101e0f4209bc0ef0d321a5406e8cf312923952077cdd70d321a546f34015826e00446098c150a9a0a240c48343127603bc09b8015038e07dc1928f5503bd071e21f85d9038e4ebc82290e8802b07c40fa8197061a0cac1928b5f17121b1c1478015055d0d0e31a813684a74e1c5fc80e1067908de3f3860a83bf0a2411b40ef826e18d407781df026e00440448c130a9a1244530872519ed03be077854d03be1244530808901723aaa077c54d0512062449d8491026e00442ff82530bbe1c5413d80ef18b9094e1298c15140e301400a837d1a6e409c40c4253826e004460941df80c604dc2a682890312077c2b4849105d2032c86f863512fe4e8c1c183431259077e2a681df0922043c9508c31202d077e2a69379031204dc00886351276068c100866f04a60c940ef84b521d233e41718c1114061af44e092de896b0a241c18491199d094e09b854d031218d449d828912fe1244129892d0195094e68b825283470a241958ced0ac504de2a681a3026e12443fd4137834606242a68289026e177c9cb8c71096a0cac1279019050e158e144838107720d4c3a2882903c643a449d44b598e20a240878201083612d43068a951532296225ac28912761404300858c8837385c73380d31d91068e2a68189026e177c0d1832b0402043c03d89071b79068e20d86210c6606242a68289026e177c9cb849100f612d416b81a2896b2c3c01f80af0c16167c100441b831204dc2ef93970881105e0048088826f06242a6841b05121244233813718e21fec04489070746393474c80d31f1504de2a68189092204dc20b9377218d105e20d8972826f124420d8289161e2184057813711f621a420b441b851212d420d88890ede39fc2b1441b91260a2449d86010fba155424881f508360c9443444b5912641dc863888b096916368c291bf158a158e6618b0e8a9b12941c945499d423a542058e98894b129400889f6894b06244fb84a5051a0412252c07b09f20cb46f2849701110cb6319832d0ad21294227432d914e132418485550fda268439d4189827a27dc0c4849114c1062660a8549027a303c2478015140e0cb45af818917121ebc5788cdb1591062699d87a320061ebc0c4432d865a160c5fe432d865a281c2a680550d1a301469b87a320064a143af454d82da2e241cc88c9023a4fcc60280fd0ff21b9442a4549827a139c60745059cea1a5473744e798261d6460a44df89be1a3c3498f9e89bf3e4c3448f948947128c04f930525dd12ce2fd8310847b3ef411e87271ff112ae572809d14490f8632083e088ff291460944259992214c6db43e7923a1bcc47889da857b28844718a0c847b124451a8eac801b31dc006866a824f265c5c540a38aca13ba044c2bd079604f411e80890bbe17845068c1918561b1426f8d368113049c044823d014628345fe8c1d16c6159423f831b0dbe23842878a688147) (q (ReplayFast.packedGroup 6 0x1a341c08a4b172e279c5d48ae90772157c69b810115e60e3c3d187a7016e400c41c920902e9051609e85df0ffa195c09f88ed0546051459d89cd15562ce20a2c6510c8a04fc2cc86d710c604f449d85ff0b66104a028c051028a0c5c5d1414580a21d64001831706362ea45a08491105630c452589e7172e2bcc080856104d604945528663196a2e22092c1fb013a05aa028c71d024a000c248831b00a2261c4d98a4115e21a344158a2f04c21d7c0a28a6e80a3000c092831b00a2277c3468af1030e1d7a028c02900060494186839d06361d6438e818b16f22bc4346829300a21d920c5c30d073a0e141dc826103160fec03d84a7031a4aec1cd875e831b1d7c05b866300f6129c2ce852111022b2a0c5c39d061a0e141dc818b04c217842478bfd0c321d7a0c5c39d061a0e141dc87cf15e21d7c097c1231591049618e830d17ae12441ce831b14f22dd45108af10d1a0a4c570805184c21d7c0fd809d06f202dc3cf8243028e1e8c324402980a200a43968727062e0c6c092812f09221d640c5818d13be26cc513868d10561d7c3b48a16831b1c74578818d042a2a6c517882b0b02047c0908ad2831b1d6438e83790142066c4c38b79013a09c42c0811f0d1a1d7c0c6848283370e149a282610ebe0674415819b14810676537819b813a120c2c0811f031b02dc3478cde8317119c5b68a1b10561a34578875f185a098456b81458ac207ec04e82ea825f2dd462084910d1a1c740978c371056200c5108c5315e21d7c4618764825f04bc2c0811f02422882097c9af01422bc41bc8a2c824b2e8c3ac8b9b16822ea4618849110562bcc5258769172d028645689aa8053000c050871d0e2a1cc439681250e4e0c341448491073a0c6c34683b9070604bc2338b791482277c54d811f216e18d43d18029107a0bc2097c2890e2a0e741dc834b049e04f449d85ff11f23172092c71d0cae049431a813d1fce3fcc04486b122ae47a43028ff108f23f72092c56d027a00a40ef89071fad028639381250006196418682890cae0e1418b83b9015e0e740508e5e824b000c3938731061a0a24097839d07720d2c64381250052486c7f1412f862e119c248872706aa292c08f8f3c824b18d47fa400386360c5c18e872d0e4e1cc41868b7d169a0144092812f028a04f42ef871d000621047f94003827a161400141458e621c9c18e831716fa0c6c5a68051024a04f42c28ff5000718d40018592825f04f42ef8bcd05261ff432b85990a9e2efc310870f079a3f52092c71d077e2f5c092870f1fea206c31384b314721cbc5814125872e1b5c2ea87550e96009c32082130301014618e831716fa0c6c5a6872d179e014441f8837025e20ac0928bdc825f2f344d589f480a30c745e7831716fa0c6c5a6872d0e4e1cc438e830d00a20efc5eb83970dae20ac5e68145025e27d408b81210afe2f120a2c9350b9e0bb2097c3a509ba3d22028cbcf16fa0a4c186812f1a662c0c0c58145023e29441d28f4913ea2a4c97280b500a206f42da86b1018a3c445ee85291569062e5e782f1005218d479b412f827a2f3c08b82f1005218d41f68fe7090e2f14849847b1d49049641f879113ea4bac85b80fd06fe2ad2090c7951355046e3c38afe815b3a448a98e69028639ca053c065010f39cc74881431cd100de0eb81c90f06271c3858086806b00d4053804d006e42140f489930ff629c405685c108ce3e6c331895a815b01341a28342806f00d402681d703d607a44c98625006e02b400584670ff613ec46c8cc8815b00d4053c9a7096e234201bc04d006a1ccc053813f006e098a053c035009a07ac0f181e9049e0e0c496822f25b231c42378cc9151500de02681d703d607a44c987e1268a00d64c9804d0b9a075c0f181eb020a00dc05383070fc200d439989bf107500d616c80a7060e3cc47958f231e163c4c39980352252111479d4037820a01340eb81e303d607a409c80371e623cac78c8f0b1e2610241f885cb1e66046c3e387bd041e0d3c710820b08de02b208dcd710e9208c46474037820a0ae401b8f4d1efa3e347c38f6d0b960c6401a82a8814b3cc46e4840d1e55021603d8dbe809b10f400c8105005a09842338385268a328c248804d143a29240a189e30d0603fc1958a3b023a2cf200cc43d0032264c0268a1d149202140a18683064a0cc42394085899210f400c89931492013450e802d04c204f408f8037010a126201bc11f0242290c13986968033013450e84c9005a124421e804d027a00dc6518019014a12da00cc43d1492050c34181d304c21c7419780190e6a13cc05fc57504e6213a00cca4910861c042ca88790d82170c00c40a5887a132424880bf0c52029442440bf827a198c24240a589921244016813d017d00de248843d04c204f404280a5006e18a442480bf84720eba052c43d18e210e44244085887a1c7419486830e82050c524845b05fe0c4a01bc37f074a12442c8813d0cc62a4427989c30a8e130c0428c63014a2a4c097803b006e198487b864f0de20b0c910408584ee1bc2026c43d0992454c71f874d027a20ac026884509090136016843d22a6019c026917d04c2124430a832b03de067c921874308e50136233874d105638fa016c4c911ca10f420a810500b2076c21e915300ce45f40f28683031601340168eb70fc6102c7b9404d9e62) (ReplayFast.packedGroup 6 0x286a0dac0b901ce126c2c281b5038a2b5c2468cdb0ac230b20e2c0e70df6126c00dc9e50f6a207c07b903d138e01ec1d1860d003506d607380f707060cbc141858501ee27943da877d01721bec2878b29027206d481e867a836b047c24d86710d220fbc78b81d3232e06d2073c34f038a07b419789e50f6a1e3c28780f70b0a0d3c1da81c5070607b41978343027227943d88791023e126c073807b0f9e0e4433184ad0be23c5c06e8cba872303dc2c2834108fd0cbe2c284670cc60be63e78c0881cf07b40e283b5069e02e424d85850aee16743e880e701320be4233866318110be63e880f7070602e42c289e50f621e441a1847f0cc617c4975933b01fa0be41978ced073e2baa17cc30d030d07b607b81c507060ed407b858506820be20e2c3b5069e02e437d849b0b0a03dc2bb85410722286c4f2811f0f6a1e3c4e282710246337c92980f1013201dc03d8a0705f2272c48f81c5064a06dc6a581ec87230d3c37d8585072209c45728ad7153e0d840e28a9a87230ed41a786fb0936161407b8391075a07141c9832501fe0c6c1b0877f15ad0eb624d858507590ed61a780b9093603dc167c27d059d0eb654f809d1cc21c8408f8b9a8723161462184ab07210e4e2c28a9b16da02741c8c11f0e410b3e34380f70a1e032c06682cf071f163c751436193ca047c3d9879d124d0d3e37d858501ee143c53a8a7d0dfa292c0e28a4106360d641a78261136603fc1ba8361050628ba1b0c49b01ee143c361809d14c21d8c03d84ad064a3eba1acc68701ee143c1c28802869f143c53e858514ea1bf4525834381ee0d061ce8337864a0cbe1dc80f6838b03dc1ce85850a1e166c1c0831f078a3d5c0e283b88627304c25282b112f228ac5af42f18b1e3f5a176c27111710bae08782c5858a0e5a173c82317f10b8624b86a885bf04f421484b285a3001429842c3827a246a120c57504810ae665484db12462dd215ac31900e90ab609e8ba28547123c2488b9117122df42b2809f0886475c94c428d800a1d0a137c38105a10956107825511d229d212ac571041f04e438a8f3c832300441468191089d07f63378917021e04f415a8ed312e204420f8c9c10222394a0f0c971076907666e78c731525074e05c8cea8323001484d82a30e85044624a839281ab0f5c21b40c3827a43a434e888e8097040497b400582220014025848709920cc4061832901aa00f41f4900b171d030e08880050096121c264803d07c902fe4fa820f1441012e0028111009607640e981e502220014198832f0652060409e850f074e02fc5498255032245f485e81fd007a23941378a1c817f030c8bd9153007a287402688e5155202fa0ecc1e118c607620f0c331027a07640f29261065e0014088804d11ca215c5268aa901a621248a58e3f00ca287428d8c83152107660028111009704f425b846b08790016088804b000a224c6e78e83232a479c38e807b1bbe37ac6e88ded1b9237c42e18340800b00142358235000b07c4025811103c211041ff800523f20ab48f3856b0e3a164c39d850f1eb61b741c881d906620eb2156c04b07fa16bc8f3919502220784220871d0bc61cec0ec8f5b072107c608883b503c33a0c025c1110b0a0cc402581e103e221b44e8806922961fac4c4891b0a9a127404f8537142d07c60258111076a012c4f441e18b0a288c025c585027a12dc193832f0662044402581e513a2474c8c2806912421f2c8a9873b0b461bdc33181e104de17cc07041e19d9638d40ea809d08bd0216947813d096e15ac2c285092065012e2c2813d096e15ac198928f0096142403d846518da1542025c111027a12dc2c2833103020cbc0f0873b125e14644528b8703e222c4156846b00962454137808480970764237804a83e3417c09e833102220ab4225828b132a07c2156c1110e7604f425b8585064e0cbc331937283c304f425b856b06624a3c47e84650a1a06041ac931e822307840f38633065e0cc40f587370b0a04442ef82e70302246c0bb810f152208da088c73906621734312855b00f64a3c15682350e72147c319832f03d60444087884f1b7d0ab62c284e3136a1b420f0c33103021cdc39c81eb065e07841948633066204149f782ad0c4a079c28782b9096e11ac52388e68573237c2c989730ad60d82156cb7500f62e346f78dcd12960ab437c8dbe8223079c0f583310d0e1614088907514b617ec17084af150e12ea088c5850e6e239c8d290630a32001453d832f02210abe3438915087a1a54348807b102a37ca154ccc91d4d09de814903684870ee41c28847045216442c7813d14ba12440eb86250472339c8c2935f0dee1cfc385909f09221fec46c8cc9014f029c05642398aaa00d2117c359121108a609e8a3e804301fc03e8020842f130403d860f13a20b7c6f542138b02047c080856104520cd405094070e460cea107c761144d07ee25f84d883df08248c141bd81ea18420cec5f507ed066e190810e831b0dbc157418b986e2f5c9818a20830f4e047dc4175984a1d9c5e24145828a1c741df856d0bbe04142c9850f0932264c741811f11220cdc799414580f625ac6f240e195c209b45eb4051894e125c61140298afa028461d400380521cb4393830d00a20c5c18d8003051203841c28f0d0289038609e85df02ea277c0878b6b020203820bac4910512))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4c49680cd0549048602a80370016029c24883550c5e4e2c11780ef0b2203dc03593c881f3311c9e440f7803604d43ed88bd116a112425b40ef8036015424885930ad6311c32340a780ca12448a0403780360164005855703d2078c6178745014e164c2b5801518e203bc66580371c31029e005855703d21244121839f25b23324053855680b3002c09f873318be006c09f86cf00b100de0ea8271109d002e00d874101f2246c36880f70902002c01b40f78e0e18140264037803601543a1812101f20e14960891b0da201cc36d82b1092215b43a58741034e02bc3348c4d047e19043ed9375006e0ec41b38419213e338445480f718fd00de3a0874324fe083428680370879048600d89710321044e88793730e8503e63a0874300aa124407c813923ce01347ad81590aad03e602a8491221e1d043a180f90ff6474c0ac849110ae4dcc6188cc881f303e42ab83d91eb6141c21e40f9a20a144c805843c80ab006c02a870b0e8240f439e801b00aa1c2c3a0903d064618bc39f80f903a24dac37b832726bd03e600d80550e161d0481e83230c5e317c39f839d0e0a1bdc02cc1131235015600d849100aa0164466897101f21fec0c980cd024103e600d849100aa01644b880f904fa0334065812199923a9c27e8e7281f3006c24880550aae0164466856b0b2625c4346927f045e24142cb874d021e0e3406680cb1992214c11d40598036124402a839d01f2016409e891b0512004446f8633065a186c9cb8893079d03e657880ae80b32bc402c40f7828638f202cc0590cd601ce9b3836280b3006c24880550aae19ac09f891b26ce0ac49b586db227607a433c8e19109e396c3448e5c80ab015407b863700b1015600d807301ee2334008805519ba10c421a8af1207a4a540af80f926b2270c335874b0ada0e1411f84e880e7006c07b88cd11be01cc032903d0c6e4a548278c7c80e7006c48d88df01ee233400883c3158601cc63b904c81ef12444c9815b01ce09f40db88d881cf332403d8db680b30f0c02c80e70e820bfc0f940e781ce174c2ee874281cf2bc40d5405980aa0f0c00d8293070220a41e0868d073a016446683eb0c6e257c21e405984c222544de83e903ba016202ac3c30a56015405940e3a69609f441840d98d1a073c30a40d58b7624b200dc01b016e161428780d508ce286c6208a750cae0be206ac01b016e1614287858f01aa29e408f80b901b2208c10840d981aa006c2878a79016e28844f287b1106e1e442c780d90a7e039c04c83f5197630dc62980e32249039e2a0853508ee13c41e58c370ac204040fd40d5803602dc06c80f70a1e04844d980e7086e035432d83cb14de28bc04e823281cf143c2c781211366039c00d80b701b218d45308405092a3f9c729872b11da4b7c53f412181ce03dc144858f003602dc06c86350d5a19c400885850a1e15dc08f80b913ca1ed43be8a970242281c1b08b5f07021a341c8820e824303dc00d80b713ca1ec4443879101ce036432b80d50cb6048456989d71879048610989c5144e0dec2af881881cf03dc00d80b701b200442878a7d144a27943e787b118261e4432b80d5134503662c784970b0a01ec1708e831bc902de0448c248037161407b850f00363074534811f016e09c41358acb162e0e0c578934b041e2c3461440b7803603dc2c28c1d141a163c2878a69023e02dc06c80e7038a0f0c09c868d16c61be407f8ec881cf006c50686870a8214d429f8823094e13c489283d7013213b435f92df1856038e331882b10f903662c28c1d141a143c534811f1832040478c85791d9502de00d8585183a28342c7850f14d21a1c2a080b71046129c06c8fb90f621e440718acb0cc62a3c6158d371831038e506858f06f2258a06cc0f70b0a30741d88a0d0a1e29a408f85450a86150429a853f1992036413c8acb06f2144460c84f1224a0f5c10d887d057613b205bc01b01ee143c53480e3016e1d7a071c01b01ee161460e8a0d0a1e29a408f857719be02741418aca803703dc24d80e70172038c090811f00360a0c2c2850f038a056c2c78e8a824316141978a1a8037161407b80e7023e006c4f287b30ef623dc13080e3070602e4287816504c203dc1c185850a1e1ba409c80f70a1e4d2c31b80cb0a09038e073858501ee038c090826104e209ac56b8a8d13ca0e7c61889c50f620f1c54d879126762b9a090c0e70936161428781b3027204840da811f038b163c78b41b581ce161456b8a1b17360e6417641b381c6039c05c849b01ee0b3c2c280f70a1e4dac2c784671d16047c0ad8f1681c7039c00d849b0b0a03dc28785770a82095409081b3069a0e1423389e5023e1ecc3bd88f72026038c3388673036a1c844ae80990cf213c458f41b584e2257454641b3824203dc2878585003605961a08254824303dc07380b909360b3a073c01b09361a1c2c280f70a1e048411880e704aa0d643af80f70d0e04841cf83368243143c06580cd0c3a33241c740e78b1e03dc19880e70b0a143c53a801b093615dc4d981b50c6e22843b686bf02ca29bc09081b3113e2c520b2c3cb0a1e26cc65e83d71482298420280ff088605920d9cfe703661a247f441b58a6a077c35440e78036126c2c78fec8037126c2c280f70a1e1bec073801b14ea317c81e83a307fa0bc200dc0e70df6126c2c281b50036) (ReplayFast.packedGroup 6 0xfe43fe83fb0c6a008c055814724de1adc0c083a71526250410f8f55003d002600d8001027a209c04483f907f60ba428c87fd11c218d401187130012051c48580150bfa014c088844302022402004c01b0046000409e882707f20ba428c87130086009c4ff83fb0ffa238431a8261050a0a2413f81811166175405a8d47262a00c49dd810d0882253c16980770011010e00d813d0002209c1fc83fb05d214643fe8635004616d42d280ef0e260984142828904fe060445980b5058e11044a78077039e2374004c0150bfa12e42b94001803625c40528103001202bc57884911892330c09a801518e204f403d849d1b8e00042b884668003040c00480af15e21244000813d0bbe29bc08e8b968013006c09e88df0206124400487fb00f60004052813d002a12746d5809f142d00260818009272e029409e8b0f002a0a1c24e81a3028602ac89a84b50086034c2a4414380460294337813d00122c3c143800103c607ac7b2849f0286000c5b34103803604f448d85930ad200040294063874a076202cc06300ca2a4a029c02300772a045e6400985120024082801b011204f41ef93ef05c1002600d8285001225c40574009827a177c004801b011209fc14482850002008c09e891b12e2125c128807b0b120f8c6d5400981120a1400480530842125c000813d00f636ac2ef85888013016409e80088003040c01d8001027a111c20b410380a6000431084cf027a02248319185234a0b5c24b8e3f1986331c0f38b0e80a7006c4b8403b80360004267897121350006267817508fa02242678175050e04f424b8eeb003604f448d800100a600ec26780230a39014e01d8175099e0a1c01186590caa19bc884819f059a063a01dc0010202040c0ba8c710112125c2678287004604f401d82850cb20f4c10083e7079a3f2201dc4cf027a0224000849702ea31c414384d5039a0e5c0d180528003133c0ba80230cae196c0c8918500d2474c82f8e830c024e3404081f5007613e42678175050e01dc011813d0bfa05fc0c793c51eca3bbc75f8ef1000222720c8c13d02ea195c04484cf050e008c280818f03ea12443fd81910cde125c2e483b30a9106461448023065630c41c083b9269e1a920c7c023020217f20b4c13d0346117a029c02302d227043ae805282ff008c483865714a505d600d813d03c105ce3438a4682cb15a40c740e5804603920adc99d081d051e09e8c5c824b09940924143832e0a9a09bc00b1231049e005825480c301840ce4121811205d2089c4ad05c9042e1b7845281f304f430f40f780161c52077c13d12fd039e2b684f481c715b492f40c981122992055c13d0d59029e35984e48047006c4b88022814b006c16140878baa199203cc56909d901ce09e80aa80d7125c95d401d8e4a007202cc13d088e132202acfc109e63ffc0d24037974e1d745d44023803604f446f8190803326d428f83dd08461be40de40118542002c087866f0022149c00c83e71ded006600c82a10022149c005866f021e4ce43d4878f1dee1b243df835b00f2002c1508527013e043c1b2875f004602bc57182711c21008e00582a10ebe2cc410581371259006615080110a4e002c337810f1872300c61a8a150636159400c81f91db20c945ca40198542149c6018a15001630e418d810f004617ac00c875f0922267a011c00b054209c4135802315a224b458e4019813e128c7618e1100ee0c942488c47270d004600880190ace3d4c3d4882506ee002c06480150d8e06a460b40198022002c509875914210046365810300160a84337810f1ded002e198801b00aa124400880190016233484f801b119a032c073400b8036002c46f813d0022015400c8355019a12440659367096e311c0bf89eb0862251400a8cc9057a36dc04f80371d21006600d80110016124406588df027a4d9c00c88cd00b2273c066842b0852155c65e80151992099c75380ef05790166005936708ce006c00588df027a00440668019119a1244065936700aa005466485711cee021c30e82bd01fa3ee489792ee80330044005849101964d9c039846700321d0466493ef09f50066039800b26ce119c02c80110922032c39991e7003213ac03540738016016437284c113a217b42bd40598036002c46f874300b2147c494842e80b3006c005873f0dc21d0c2fc855b0922237c9b3805508ce479c02c855711560e8c4cb8cf509c6029202cc01b00161cfc3a185f911be04f42488229047100462488055002242443e1937700b21fec618810a80b3006c357892d0016015481e8637252a09f461886b1045e08340b989568023006c496800b11be04f49b3827701c5002e02a800b002201648878073014e0e7c13e8c31049e0f1c30b87c30b4a22fa053c0a7003601cc00588cd002201542488c4720b6033475382bd10fe03be04f8e0480e701cc24880ef0196029c04340ef80b20e7c13e8c31078e044a053c491199101ce02c87410e86002c02a810f059630c40e18283003601cc46680110cd501ae664808680b318dc0054037828e37d2005c00b00b218cc01b8287021e38fc1e883810922015482b8625258201ac2338403115602941d1812680d71894836805520ae06f49d08424806f00dc0358055014e12443e1827d01cd01ae005862f006e0154053849106aa08bc9c580ef0b2203dc03580f90242)) (q (ReplayFast.packedGroup 6 0xefa0c1c00103050616000861c82ff0004830417d800212ea0bac01b116105a600d8982817f000405f41658002069a0b0c01b09c1046600d8118829b006c23a414780364d7a0a1c0010ef104f600d8c968277006c9244137800204da09cc01b216904a60009028824b00045eb411b8002314a089c001186d04460008c50821b0004334410b800219aa081c001174503ee0008bc681f300045cc40ef800229da072c001149d036e0008bd281a700045ba40cd80361542063c001155d030e0008ae08167000451040ab800226ba052c001143d0286000828a812f000406640918002303a044c00117a901c600d859280a7002c5b38c311635010e0008c0f04d62bda01dc00111a900de0809407029a0cd43cd930f141d00c600d84c122224c5c28b402b95520132011c001098227440c2401f800212ec14588e6803b000400589d10bbe11ac15f400980362332000c0010c6a04f4004801d04fe02ac07c80250056166401883a702ee065400f83fb13fe04ac06180af0a72199c010401f803600ec00e800104fe02240158c31020a15fc0188009004a0e9c0ca801f0a0605dc07c8599022e2384011813d093e17f40018043278a00dc19d403b8036000400e827f0012008c012802b00620e9c0ca80f90b3223846188117061a17f402993c5280d007e004803102ee00ac00f801d000209fc07c802310360c840998cc122ae25d2018c01d005630c40c0402b8036007413f8001004a00244708635004604f401587c300760604882813907f61ff44ff8c470a2a19bc29d80310c46144c82c841d0d6e270435e8e3717a2382a01dc009003a09fc01587c3004604f42488833066600ec25480af093d00ee00d802300560ccc41980010112238432c81fc80570074000827f0c6a02ac004813d005606040bb81330252330421d8203004210fa015c01d036e000413f8635064a2bc4595401f80360004470810f00360024079800111c2448400e827f01f218d405583870b32007c190878507f64a84061401f80360024079801d04fe0004470863501664a844c7401d814a01c404b801d00360264004818102ee045c00088e1004604f42fe809f00a61534080865b00764f14288807701a2024200ec01b014a025c23380710002238401185fd00a608cc1e5801b0012007404b80010142196c281856b027a18d43118071030205e4947801f0b4e16bc2da829b209a051c234841f08ea07944e9401f803600240388181003a025c00080a10cb6140c094856b014a008c4709121251e18d426680c7015611a4130801f0aa2194c1a8802b0dde0b5407285230b15031e00d800900e2060400e80970002028432d85030252029401185fd278a15ac4709121251e045c31a813d08764924089841f0d0a02a403b938d08d21a840b08511003e0d44015826915020b542ba8cd4814304f400480010c6a188c04b8071003a06040bc928f015e31241428655027602ac104822d127e16aa00ec01b12e2007201dc01b001200044708635027a24dc3c280f301664a84022819b128e107a00ec01b001200044708635027a007449b80f32542110200ec01b014a025c23380710002238400e86bf018e008c2fe93c5014200ea063c01b0046000447080a5003a4e3404b91570cde0024038818102ee04f4142837f0bfa00dc7068e5901b638e200ec0a500e2007414283d3004617f406381011c31031e00d80230002238431a8a8104822f2200ec01b014a01c4004811700022384011801d0bfa4f14a03803a803b000c00d80a5000223840118071003a094204bc01b001201c40c08177014a00044708023027a0fec4ff9265025614e404480c7050a115405780ef0e2603ec0f292a10042076c04b820707921a14337883301a6390447a8e3a81f7006c09e800100460024038818102ee27fc1fd80a5018e115493280ef0e260a14057808911c218d42209395083a07c2077c0010c6a04f42d183f924622d4449540c7827a00044ff8635018d01c60008635027a0a2403889ff018f00c41fc814680e3006c00082890c6a07d424880a500122384011835507860c943468af1268a3d1c3378b2b0fe20d2c17f80710c06132c06380d301de369c0018e4281df006c004835515e20c94000863505121a3459582ff268a12441e18f4711c2008c052866f03ea180c038834b0996031c069937b03ee01dc1b487f1022e30ec35e851102d2387a069c01b0002238431a8023138222a4171406f8036236a02fc3a51525015e9a791e8808726145e44037820a008c2f887e506e6042c01b401f80360d7c35d401d804600542fe811b0aca04040928ae48013006c00480010c6a008c09e8687119a246c233801f003a1c540218285051209fc0be80af03fe412402b8441129e076c4fc80fa80af006c09e8001119a02bc48d88e10c6a008c1e59395083a09441488e5e8087006c0008009003e04f42c986350085007600d801f027a164c00480010c6a0074021c0ab0062071c30091668063000431a813d00ad007600d82d9003e04f4004891b0002233431a8023050a0a240be80af03020e94549803104f639747298e5b1cbe044400e4031803604f448d8467004647a403781fe803f006c2d7813d0b260004004863502c9002600083fb0ffa010c00485a700be006c09e800105d2146400486b90e1a27fc29e853b104e) (q (ReplayFast.packedGroup 6 0x3c01a81d703d2189417d8349069a0164040803115264c5462b82568063000427c800905a215ac03886d1009a003c31282fb06920d2c0eb865d000a328c181864b02a5003e00084f900120b44158810f00f636fc6f1828107462d8a000c00f0016000400480310cc601d408288c70562043c2ba808500f636fc02980490d221a5404c408583be01ec6df86291c3101d601880010cc6003c004800b020a231c158807504e60eac136818301a627142b0807b09dd01d600780010012001401886630016041446382b10302043c03d8049014206c402989bb0aa636ea029c009000a07a488787410e0e2132024c00f0016041400080090062001415888c7021e074c3a5938b185e07ec024808511c901262008625028e2132000c00f0062074c158800b020a08d40298001009202f41398bfd141a2b2c5b18075061e08045c840bd816e0126007800b020a00c41588053000200ec05781d3046a231c0c0810f017a0a0433c86371c361a2402440bd821e02bc24780910346332c63d80b301c2030c102890d26260ab201dc0d313be2a6c3618b5e8003003c00581050062074c11a848107f21d2c2b6864d02d20ac4071865f116a146c01d854b12660604100889902f208240bb8131000207bc500809b80fe4b22035c1ff0165016e1ba81fe80a701ac007800b020a00c40e9823500a619c40ce81f1090206ec13a4053801e002c0f8800f0016041401881d3046a1d2c2b6864d0902038c0b4803b0a960604007800b020a00c40e9823509020fe415888c70c9a18b4383851b132224cc099889902f215d41048001012e2662024ce1d025244ea01dc3f9023100c6007800b007600c405f8049002a07fc1be8bdc8093003c0058105028602fc004805300921a4434a805b13a20a1c0f6810101333bd462b8ef280b7003c0a180cf00a601241308009000a15ac0388bfb08d605fc0b982af23ca418a029c00f001201ec005803b0062025c581819d0176014c7534049801e002c0828143007600c4067849b001201ec00580bf17ba1e2c04c80490f521e9c3c7879d01d602d493289c900de2df408a811700b607b4084824916990126005933b25d62d3407e87f90b7100ee0a1800f001609cc3b08c2b093600ec0e68049072a4a5c05c87d70f2e1ed4801809900121e3c3be87ff002a03c405e84a115ce2cd41c38b788077050c007800b020a1d84615849b04e602fc0a480150076026c48641498ec207f40058009000a0dc40a4414380d6003c0058105028600240c08005001602fc0c6814906320c5406988eb0415052605f807b0292274444e81ec829301ec6ed4143801e002c05b8015017e06340ff409b816a02e40e6926500de02fc1058117013e159494c83150f521e9c3c888250f3a200422c809b0796035c0a480fd020227ac0f640cf8016060201dc00f0016041401d801503aa4a644868791016a332440092650136082a035c00f00160492029cc631bd900c6007801180162f12007c00f08ce00c408881570022066c0298c2918aa126c05c901514490046008839b00a6033c1fd807b00d630a2067c1d5002a186444b4011832e0a0c0a58283004a065c1cc8053093602e42c1879707f6005406787cf0286004415989da832f2bc45d3405384c209c4029819b07064d145d3405380a6055e24881c680a709ac13080530297309c589839f18622d840ab8a0880a70474348826b0d32496c05c85830f621ed43d987910efa1e74249848b002a14941fd8a251ea6016c02985df08d6008a02dc07b0202052a018c191001f065c082818100b6083441585df046a0064003c6d50dce15b43a5815d0982033431f8cfb0b7a48b4086816924ca0fe4003800f00621ad433e82fd14010836076805b035330a41068c1302ab07fc0d4836f105a2f343d683f481b72f0c06d8bbb0d862ac204dc36f013503b605289f080b7016c0528211016a198c0c0805b06da064c1fd84ab00f631bc076856102aa30ea108c21100b70fec0288663032627c4558807b06f202743b180fd00b6181a108c66303020db49328193014a12ac076c3fb00f6014407687630f1e03f4080880500b6026c5c941978ada065c24789ff1885065e088819718860fec3318491003a2894572809d06f209c410b820f042229ba10bcc17042301ec0808762841f09c41bc809d05b60bb20cbc13f0baa12443a5856d041e065c009810d0c7e1abc06684c1186204da107cc1b143229cc3e78c06832f025c0cb8491146a032c753420d95ba0c2c052c57d0149082e2038102841324cc35a898a840f0cfc2964203889a0332100c6370cfd07fe23891d5035107f618c83150dc507ee2189158810f228c33e40018002021a008c001002107e600082e683eb000415c40e1800203820f9c001042d028e00080a283e3000414b418b8002062a0f6c00107410036000800c831b00040c64051800201420a2c001028900d6000803483c30004259401b80360e32067c001019d077e00089ee83bb000484241d98002006c4f941d58002208a0e9c01b1235074600d8586839b00041ab41c78002200a0e2c0010621070e00089b6836b006c99841b38002098a0d5c0010689069e0008642834b00044aa41a38002213a0d0c001105d067600086a2833700043b24197800206820cac00108ad064e00083ae83230004242418f8002) (ReplayFast.packedGroup 6 0x62c01880c30ab21ea404e833f24ed004e092836f0026002404881ff016d005600281908027004c0008125063a01ec0c0928f002a0414011802b1bb600040028105016e063c1d1882b1bc6018c199402b9d0600ac0f58fab074602da011c56908d601c200ac005034a20d455080050045004e11a8145000100462b48070801f003c0048012801f004400780350f9e0242009c00102da004400987fb00f6000c0b1800f0302376c1928102802701ec00880b91b6e0004002803500f6004405c8003030e058c007816d03023a44192832b03d603e40698c5b1d4a274407f8159037e0a1c269400f800200440b6875900260aac0298037001e19c433980d51669003e0248013002a003c004800100260aac02980370706000c008807b02c600041358759166a16dc5d4400f8002012400980150022126c02a8873001e183c34d400f802601240074055802202e43dc879313ca03ac23383fb00f5014e008820f006900de00282150027000400180110b0600dc855811d0f661e740a78009000200d40018037002202e4381804902da0aac02a8b5f00260cac0658867012e3a4a01bc053006e015602480350022083c5644037800200140298055000600d400880b9055604fc32586bf041e2a94004807b030e2b5c0f98ad30ac200dc277811715360704062405582da032c02a8059006a00441078a8c80b300040018011093602e42c1816d04d61f142568e8f22163a2a02ac049002204bc5854053800200d40248011093602e42c1866300262c2c1cd867304d642a42ce89e10f8a091c3d887b50a4a14bc19c87910fbe1df44378167048a122434d814100c21c9468340138cc6004c00e40518ece0002024c0350f9e004201ac0b300020aac00880b909361d645138035140e198c4e2827100921ed43c780eb001201ea024c001055600443ac8a27006a281c33189c50246272c05c858324b605c448989e6806b004424d80b90b0610b44e58013138a332c13887d701d20cfc19a878d0fa614b2008c011141900ce03d8858803f00045e6876702250076000881d0121004600e80110001007600280330556007c4158035001200745658379075100fe94583b71aa100d6155801f006604fc36a874b015e05bc0b283e10b7a00040018569192a38f409e8189098a403a019c0b700021e84155801f027e306401a8033013a2b2a019c001000604041fa87a700661e741fd803b80f6054201ac001000605bc00280af020238640e18e3c806700041098c1c806303841398a0a805f1abc92b40298002028c18d80d2803f000400880b70002007c0908bfd0026097458b401f8002198c008c7a1016d002e0cf82cc800b1c74000c0051852002c248800514fa00040048005144a1f3c6094001800215fc00280510746004408f80b913ca329c3d9852f10f500460058005092229f2007c0090029002e0028191000a074c0078029003e0044303800b06f22ac433181a8801700a42478005001630a2014c00501d9007e002800f091e007c5ed400b8052064c25580db00161d8a014c0050cc607fc5dd401f90560014614836f16ee03fc00f866303fe304a00fc36f04e6001461484ab15ca1d8c361807b051e304a008c005000209cc052836f187600a408085610d7e26fc1cb838b16ee12ac5728809067e05aa007c0050221002e256807a800b003c002800b177e007c1588b4d0022016c4fa40118022003e00f82b1001e00bc05b8b6304e600c456582b5141900c6007801f05622d8c000893312f21afc60c80c10e3229a2017c00f000a2ff2007c01f05620014000800f012209cc5af8a0706d600bc07f80310cf20ef4564403185622d7c49989790d7e0304602402f800a003c0488a07001629841a3929705da1ec456487910625003e00f82b1000a00bc01886dd12f22bbc01d81ff04e600140078071046a000431b929506521cec29989e6806300bc1398443003e0ac400281d5006224cc5778ccb007607fc50b89c50aba117441688070fb2081c25040318d7e007c158800b00020604018809f02a900c64ef80c1142d00be00f82b101a60dac035401f803e002c0178005002a02fc1b881fe803f002c05f8005002a002c017801f06fa07fa00fc00b17b9003e007856d001615a40f680bf000a075408085911dd5003e002856d002a002c05f809f0ad2075401f85911ca500160198005001e000427c800905a2002c05f81ed003e01ec08083a3006100ce0008009001e001400581ed178a0e8c27c82d1017e01ec08080319bc60a1c7734005800213e400482d10ad601c4002846b00990016312856b00e21194002402f978a007e52b80b6800b002c2b5928f0c5e156c0668009000a18bc2618027098a000427c800f099e0b442b5807108a2002c237846b0c7a2a1c017873f0dca029c00f81d703d2078c02a80bf07462b2c04e8e2b1c9638640198e3c803f0024002800109f201ec168800b003e155c6f18ddb1c460e8c5e2824b137500be2b5807108d611bc000800909f2003c03d84cf05a21144005873309e600c400f897d1bc636b46ef85c707e20fcc01781b307aa0b640db880b0e2e3742018c56b00e211ac007800109f20024168803522a606cc1d28058801f0024002856b00e2002c32e928f001e1b74325828d0e7e11942fc814c801f15ac00084f900120b4403886d1009a)))) (q (q (ReplayFast.packedGroup 6 0x1a015c005002a001c2f085d50856146c33e812d0d664a8437a889503b61a3200ac005003a001c018828303ca073c0f4802b073a005484583071912264c4e880350cde48e44268136806b0a7c0004015800a003c015803103b6001c00e801513a21c3c1438895006a00b6002866f23620e1402e4015800a003c003802b073a0074018827d03d2073c0f282611326015c2d8830906ba0c04016835f007a4e9c1f48185002a00dc0b084631fd100de0078005003a001c01ac13f038d005600780148057003c00380310ebe007413e92d903ca00ac0348081220a02b405d8a688057003c0028001000e00c400e827d03d24b640f2802b0826061404b8725047900ae0028007003a00cc4e88cf905ba003c0008007003a00c40f4803313a20a1c53781e500560404001895280630074003803113a200cc00e803113a2264c00383250db22dfc03381d7010200f40264033824e003c000862b14e900c6007801d14de0a1c0158001001e158400e8077000e000c44e84ef14820de41958745033e28ba015c00f1365007e0078001003a01dc05580ef06fa00d200ec491000d005625384970191004e0018000800f004c00389f48027000400387670165001e00980070012014c00040078002001c00a8663003a07fc0904007800e041400a836906ea0dbc1bc89bf169a2ad435f86eb0cc62f3400e887513b1004e0028001000e0414009860f00f6007c6f581e1024201ec442401f8026005400f802b0cc600c2015c0050066001c009818103ae07ac0f481ab03ba3e6c028819d1a1e27b4015914b0fca027471c4033800a000400380130302075c0f581e903560774139826b04e21824015c005020a0e9c12c89ed206205dc54e87e50396226a00fcc71003e07a40f58005003e07740008003008e39043488e30803f00043078036800f0004009801f000e183c0198c71005600de0238e5a805700040028013000e07cc0198287003e31c42538015038a07a40f1802b0202059411a838b150a318c20d403380020014009800703e601ec307801f1bd61d9c84d8bbf00662f32015c0050002007c0038421002607cc25381e103d62f3411a831d04e6056a003c005000e007c0c0802b006e05e40bb8131026604ac1998015071200943a58397056e17541b38641021a2804110809a806f0004003801f002a004c01b8039270e09ac023833d015e01540e8860919fe25da01cc0370056001c00f801500b2001401c83f9030200943a5856d08520744162810f0666018c26088a500be0bbc1799243019a024c46b4039939e0baa01bc01f000e009400a874b0ada00dc01c81bd01ea10ac066922d0bbe005c9504037800a00ac1868181000e007c01d83f90856109c0ea89eb1f2200dc497829d12d21c4a01dc01f030200ac18689cf033200dc03f81750002001c00980971f361d9c0ce403780ee004c139826b00fe05d40218af9013e012a015c181003e001c01280150e9600dc01d802b00fa01fc0228c2f0092184428d819902ea05f41c5892505ee00140cf887080930004002842b084e07544f581d921d901162f0842b037900ae01d8037000e07dc2ab802b008a0fe40de403b806e001c00f8013007607dc02a80470091015611580ae807700040c0812b026604c40bb8179006e007c0038025002a1d2c2b6801300fe008401d827304d60154057808f019a131c3fa860880ab069c581403b800200943a5856d213a142c066808f012a015401d89f880ab1d2c1c59019037100de0c08007004a00543138037026204cc0358055000a15b41c589bf12ce44cc45e813880d7074c00a40378c4e00ae000801f002a004c0e88003008e02bc71e40078002007c00a8037000e33fc0f3802b03a200ec030c0031c79001e0008007003e005400981e50bc2011c94989f8808f10440004007806e007c00a874b0ada4a3c00381f90882011c07a8a330199001e01b801f002a001c4df83970716018c949803b0679001e030818102f64a3c05a801f006e098400a874b0026001c2ab806b07121daa035c0010ece00742f58b4c800f0004002818102f64a3c3a5910d0d160fe40e880a1007609344fc82bb000e020a030c0610301018e00c810e80c3000401b801f002a004c0378a9301420d240e889bf07f2089c3458411067901662f08014806f00542f0803700ab000400f805380261d9c0f8404993f2000201dc09f013a2b2201bc03b006e007c00a874b0ada193410e8169000200541c5801f137e0604947817902ee04cc47782a30d6a0c5c15b93328077000401b801f002610d40f2841113f100de00f802b844e02ba00fc3fb000a0004015801300f607cc3b3801f156a0de401ac003113900c600080130c1e000c0188f9903ca3ed2015c6630029008e08088511355004e01180050026065404440238002004c3ae811a802704940008023002600d406981130ac21e0498181af0d92045c3d381050f3a20e401581d0806b008c0098663072e024435f86d70aca4a644b387a70f3a20e4089802b80020c743c0810109b626ac08b803b097a04141fc86108047003c00280010e9615b400980030046039407d81df018e05742b0810107ea0de444e87a7280e01dc03d8839022e07d425e84bf019a041410c861107f627fc1fc82df015e08fc4fc833d06920d3404140238002000c009836f0226) (ReplayFast.packedGroup 5 0x22bc0034019800a003c00b810f0016001c00c801b00f631ac0d081568037003c00280070032005c087874d07f6099c00e86f926ee006c000800b000e00941db8003195a31940688c8a803b001400085df0016001c4e782df003a40e4010c003035900760078005000e006e0d081c68033001400b810f0bbe1d3482b89cf114a181402780050e9a043c8998cf91252147c00c893d0962006a00bc0070656001c24880171862007416580090196005466180af000e30c4005887715e20a0c4ea401d800e005c09f82b30039007e007800100120b24030401d8012042a00bc00100f6002c00380030656376a00ac0010016003600193328017001c00a800b027e005c00683fb0566042a006c00d003e043a006c01f000e002c006838104de0cac1698353004d005e000800f003a007c5378007001604fc26b8021002e0e0465280328043001c00e801f00163c0c010810f0702008c019402783b60ee2010c01f24fa001a00fc00b002a15a400f890300e1007e00a807d0016007400f8f0301e6415c28f88ff07b6109c01089b8803f15a400f807080470a4c5928614803f0054005801d000e10c403c851f098a00cc06c9280802f13fc000800f000e002c09f801f003a01dc0018759004626c2006c001001e001c00e8a6f001604fc27f87751ded002e00b8015001a00a4358801d000e00ac01686ed0042041c14a83bb0016042a010c4c10ad201f403f84b1004200c4013855b040500c61fc870f026a273a016c00500522104015c00f0002001c00b832b070200a400e80e7186206140018fb6802f00540068029000e00ac2b484c1005a01fc4e1801513fe1be40da400d800a00a4006896f000a005400b8029000e03dc3739157001216b4578810c805b10c4038400d802a005c003802901ee0e74358801d10560e0414986ed063e00b430a8cdd02be0eec0064017800e00a407b839d00560e0400b8615063e00b60e783b8802f001c014802b070203dc1ce801d19ba0f0c0328f0305ea005c0af88950cea31640ed824e8057001491c802c8053001400e8007005600cc1ce8029006233747818299064a0c0c0e781c9112a25843374031800a00a4003801d005600cc1ce85a9236248e42ea802705360c12014c00f000e00740158033006216a400a8011095a10d42158029135a298c51d805b14bd00a6000800f003a01dc0038003102e0edc3608029015500c60008015000e00740198cdd1e06131426f8325224a10cc21881d5210d00ae00a802b137210ac2ef402b802a007401580310bc210ac043851a8063003c002801d038d00ae0028007073a00ac33783810b520c7c09683b9111a)) (q (ReplayFast.packedGroup 4 0x71c0dd83e08013003c0038491012e0614154400180420002001c00f000e124453780070922000c1db80150012004c00d80070922005c76580d701ba39a44a68e188027001c24880170016004a00ac0070922005c005807b0027006c6df40038002001c248800d002e002c2ab80031bb601ec0048c470f860052008c0010022002c00980031bb63ebc06f8e3c8027004c0088007001a002c1db87c3161d004e00880170016001c3ea82528023003c0038491002600445374013800e124400f8cc321be02bc1138012803f15ac038401d801a001c248803280370cac00d4013801e001c2488017001608dc08089b2801b00345788006801b00342b4800700260edc03880198002003c00384910016000c6ed807b095a02bc1648e3c8027001c1928005001e001c1ce896102ad003600384910002001c1ce80170016006400e8013063e2254036800d04464f4a00ec01d000d00660038019003b1a34009c013000e0c9400e40198026001c00c83b7003b003c53780171daa006e00787748033003c0028013038e001c00b863b112a177418f867505260e0400586d7044a006400d825f2666010404680a88037001c160803e803300141ce885b005e455200bc0070922001c00c8033002e006c0048267000e0c94578801e80370004001807b0016) (q (ReplayFast.packedGroup 2 0x14000846d1096311c4e74005800a00740018007092200343e180cb21224ddc45286af011618e2000c0050006005c00e89eb0022002c00380090026003c4b2800080270014001801d0982005c4f580110b220034004800f00e604ec21180b0801f003c0028007073e000c008849108c200641db825904b6) (ReplayFast.packedGroup 0 0x7002e00342488011000600744f589b50bb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31679 : (runProg 6 (evenMask 217) (s31679,get4 s31679 0) p31679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h118 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u54 := (R u118 Z2734 118)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z5159 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5799,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z6892,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3861,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1236,Z5420,Z1236,Z1236⟩,⟨Z1994,Z6040,Z1994,Z1994⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7088 u44 44) u108 108),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z472 12),Z4436,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1407,Z5540,Z1407,Z1407⟩,⟨(R Z2212 u44 44),Z6350,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3023,Z7290,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R Z4691 u63 63) u127 127),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1527 93),Z5667,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R (R Z6602 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,Z7641,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3660,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z5189 u63 63) u78 78) u127 127),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1843 u44 44),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u84 Z2661 84),(R (R Z6925 u44 44) u108 108),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4146 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1307,Z5449,Z1307,Z1307⟩,⟨(R u8 Z2045 8),Z6106,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u118 Z2870 118),Z7146,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4510 u63 63) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u84 Z1441 84),Z5573,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R (R Z6424 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3054,Z7345,Z3054,Z3054⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4732 u63 63) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1582 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6704,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,Z7688,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R Z5246 u63 63) u127 127),Z1167,Z1167⟩,⟨(R Z1870 u108 108),(R (R Z5859 u63 63) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6988,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z340,Z4202,Z340,Z340⟩,⟨Z1347,Z5474,Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z6154,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2952,(R (R Z7220 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z567 12),Z4578,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1476 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z6478,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7489,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z980,(R Z5099 u78 78),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5726 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6766,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R (R Z7734 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,(R (R Z5284 u63 63) u127 127),Z1201,Z1201⟩,⟨(R Z1950 u54 54),Z5980,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2779 118),Z7025,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u8 Z369 8),Z4334,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1380,(R (R Z5505 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2170,(R (R Z6206 u44 44) u108 108),Z2170,Z2170⟩,⟨Z2986,Z7251,Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4636 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5629 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6538,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3279 64),(R (R Z7532 u44 44) u108 108),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z5129 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1756,Z5754,Z1756,Z1756⟩,⟨Z2575,Z6848,Z2575,Z2575⟩,⟨Z3542,(R (R Z7779 u44 44) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R (R Z5169 u78 78) u103 103),Z1091,Z1091⟩,⟨Z1819,(R (R Z5806 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6897,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z218,Z3875,Z218,Z218⟩,⟨(R u84 Z1245 84),Z5427,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2000,Z6055,Z2000,Z2000⟩,⟨(R u64 Z2845 64),Z7108,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z505,Z4446,Z505,Z505⟩,⟨Z1411,Z5554,Z1411,Z1411⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3034,Z7311,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4710,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6620,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,Z7646,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u118 Z1139 118),Z5210,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1850,(R (R (R Z5836 u63 63) u103 103) u127 127),Z1850,Z1850⟩,⟨Z2665,Z6950,Z2665,Z2665⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4159 u78 78) u103 103),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1322,Z5455,Z1322,Z1322⟩,⟨(R u8 Z2050 8),Z6120,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u118 Z2879 118),(R (R Z7155 u44 44) u108 108),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z550,Z4516,Z550,Z550⟩,⟨(R u84 Z1448 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2302 45),Z6440,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3061,Z7354,Z3061,Z3061⟩⟩,⟨⟨Z927,(R Z5061 u78 78),Z927,Z927⟩,⟨Z1606,(R (R Z5707 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6722,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,Z7697,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1173,Z5254,Z1173,Z1173⟩,⟨(R u109 Z1905 109),(R (R Z5865 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u118 Z2764 118),Z6993,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4223 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1352,(R (R Z5480 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u109 Z2122 109),Z6170,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2962,Z7230,Z2962,Z2962⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4591 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1484 93),Z5605,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6488,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7501,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5113 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5735,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6772 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,Z7745,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1209 8),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u118 Z1960 118),Z5996,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2783 118),(R (R Z7046 u44 44) u108 108),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4344,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1385,Z5516,Z1385,Z1385⟩,⟨Z2180,Z6244,Z2180,Z2180⟩,⟨Z2990,Z7259,Z2990,Z2990⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,Z5636,Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6554,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3283 64),Z7567,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u84 Z1034 84),(R Z5139 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1762,(R Z5764 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6859,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,(R (R Z7799 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,(R Z5174 u78 78),Z1116,Z1116⟩,⟨Z1825,Z5814,Z1825,Z1825⟩,⟨Z2649,Z6905,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),Z5433,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2032,Z6068,Z2032,Z2032⟩,⟨(R u64 Z2849 64),(R (R Z7121 u44 44) u108 108),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4466 u63 63) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5562 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2234,Z6408,Z2234,Z2234⟩,⟨(R Z3046 u127 127),Z7323,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4719 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2476 80),(R (R Z6640 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3397,(R (R Z7660 u44 44) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z5226,Z1148,Z1148⟩,⟨Z1857,(R (R Z5846 u63 63) u127 127),Z1857,Z1857⟩,⟨Z2671,Z6971,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u78 78),(R Z4178 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1329,Z5461,Z1329,Z1329⟩,⟨Z2070,Z6130,Z2070,Z2070⟩,⟨(R u113 Z2921 113),Z7180,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4538,Z556,Z556⟩,⟨(R u84 Z1457 84),Z5584,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2309 45),Z6456,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3070 64),(R (R Z7363 u44 44) u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z958 u20 20),(R Z5071 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1640 80),Z5711,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),Z6734,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7706,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,(R (R Z5267 u63 63) u127 127),Z1190,Z1190⟩,⟨Z1924,(R (R Z5870 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u118 Z2771 118),Z7003,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u8 Z354 8),Z4247,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1356,Z5492,Z1356,Z1356⟩,⟨Z2144,Z6184,Z2144,Z2144⟩,⟨Z2975,Z7239,Z2975,Z2975⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4614,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5609 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z6506 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z7508,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1022 84),(R Z5117 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1735,(R (R Z5746 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3527,(R (R Z7752 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1217 8),Z5299,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u118 Z1967 118),Z6016,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2787,Z7059,Z2787,Z2787⟩⟩,⟨⟨Z429,(R (R Z4367 u63 63) u127 127),Z429,Z429⟩,⟨Z1394,Z5527,Z1394,Z1394⟩,⟨(R Z2185 u108 108),Z6256,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,Z7270,Z2994,Z2994⟩⟩,⟨⟨(R Z746 u16 16),Z4659,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1504 29),Z5645,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6570,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R (R Z7590 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1038 84),(R Z5145 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1773,(R (R Z5782 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u49 Z2589 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,(R (R Z7819 u44 44) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1121 u54 54),(R Z5180 u78 78),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1834,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1834,Z1834⟩,⟨(R Z2653 u20 20),(R (R Z6910 u44 44) u108 108),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z247,(R Z4132 u78 78),Z247,Z247⟩,⟨(R u93 Z1292 93),Z5441,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2039 8),Z6088,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u64 Z2860 64),Z7137,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z515 12),Z4486,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1425 12),Z5567,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2238 u108 108),Z6416,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3050 u127 127),(R (R Z7336 u44 44) u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z900,(R (R Z4727 u63 63) u127 127),Z900,Z900⟩,⟨(R u29 Z1565 29),Z5694,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6664,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3432,(R (R Z7667 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z5240,Z1154,Z1154⟩,⟨(R Z1866 u108 108),Z5850,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2675,Z6980,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z309 8),(R (R (R Z4187 u63 63) u78 78) u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1341,Z5466,Z1341,Z1341⟩,⟨(R (R Z2080 u72 72) u103 103),Z6138,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4551 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1470 29),Z5589,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6464,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3093,(R (R Z7379 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z968 84),(R Z5092 u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1654 u128 128),Z5719,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2517 113),Z6752,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7715 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1197,Z5272,Z1197,Z1197⟩,⟨Z1946,Z5902,Z1946,Z1946⟩,⟨(R u118 Z2775 118),Z7014,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u8 Z360 8),Z4314,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1360,Z5499,Z1360,Z1360⟩,⟨(R Z2158 u44 44),Z6192,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2982,Z7245,Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4620 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6524,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3275 64),(R (R Z7515 u44 44) u108 108),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z5122 u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1751,Z5750,Z1751,Z1751⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6831,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3534,Z7770,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3853,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1229,(R (R Z5309 u63 63) u127 127),Z1229,Z1229⟩,⟨Z1983,Z6034,Z1983,Z1983⟩,⟨Z2820,Z7082,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4418 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5535,Z1402,Z1402⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨Z2998,(R (R Z7276 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4670 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6580,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,(R (R Z7616 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z1042,(R Z5150 u78 78),Z1042,Z1042⟩,⟨Z1799,(R Z5791 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6888,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3595,Z7838,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z5162 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6893,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u84 Z1238 84),Z5424,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1996,Z6046,Z1996,Z1996⟩,⟨(R (R Z2838 u103 103) u127 127),Z7089,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4438 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1408,(R (R Z5541 u63 63) u127 127),Z1408,Z1408⟩,⟨(R Z2213 u44 44),Z6354,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3028,Z7307,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4706 u63 63) u127 127),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R (R Z6604 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3341,Z7643,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z1133,(R Z5190 u78 78),Z1133,Z1133⟩,⟨Z1845,(R Z5832 u103 103),Z1845,Z1845⟩,⟨Z2662,Z6946,Z2662,Z2662⟩⟩,⟨⟨Z267,(R Z4151 u78 78),Z267,Z267⟩,⟨Z1315,Z5451,Z1315,Z1315⟩,⟨(R u8 Z2046 8),Z6108,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2872,Z7148,Z2872,Z2872⟩⟩,⟨⟨Z524,(R (R Z4511 u63 63) u127 127),Z524,Z524⟩,⟨Z1443,(R (R Z5576 u63 63) u127 127),Z1443,Z1443⟩,⟨(R u45 Z2298 45),Z6428,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3056,(R (R Z7346 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u84 Z923 84),(R Z5058 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1590 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6713,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,Z7689,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,Z5247,Z1169,Z1169⟩,⟨(R u45 Z1873 45),(R (R Z5861 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6989,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,Z4206,Z343,Z343⟩,⟨Z1348,Z5475,Z1348,Z1348⟩,⟨(R u109 Z2115 109),Z6156,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2956,Z7227,Z2956,Z2956⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4586 u63 63) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),Z5598,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6480,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7490,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z988,(R Z5100 u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5729 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6769,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,Z7738,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1203,(R Z5286 u103 103),Z1203,Z1203⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,⟨(R u118 Z2780 118),Z7041,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u8 Z372 8),Z4336,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1381,Z5506,Z1381,Z1381⟩,⟨Z2171,(R (R Z6208 u44 44) u108 108),Z2171,Z2171⟩,⟨Z2987,Z7254,Z2987,Z2987⟩⟩,⟨⟨(R Z692 u16 16),(R Z4638 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),(R (R Z6542 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3280 64),Z7533,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u84 Z1031 84),(R Z5132 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1759,(R (R Z5760 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u49 Z2576 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,(R (R Z7780 u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z5170 u78 78) u103 103),Z1095,Z1095⟩,⟨Z1821,Z5807,Z1821,Z1821⟩,⟨Z2626,Z6898,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1251 u72 72),Z5429,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2001,Z6058,Z2001,Z2001⟩,⟨Z2846,Z7110,Z2846,Z2846⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4455,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1412,(R (R Z5558 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2231,(R (R Z6374 u44 44) u108 108),Z2231,Z2231⟩,⟨Z3035,(R (R Z7313 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4714,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5681 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z6624,Z2435,Z2435⟩,⟨Z3392,Z7652,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u118 Z1140 118),Z5213,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1851,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1851,Z1851⟩,⟨(R u84 Z2667 84),(R (R Z6952 u44 44) u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4162 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1323,Z5457,Z1323,Z1323⟩,⟨Z2051,Z6122,Z2051,Z2051⟩,⟨(R u118 Z2882 118),(R (R Z7156 u44 44) u108 108),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z551,Z4518,Z551,Z551⟩,⟨(R u84 Z1450 84),Z5581,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z6444,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3063 64),(R (R Z7355 u44 44) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z934,(R Z5064 u78 78),Z934,Z934⟩,⟨(R u64 Z1624 64),Z5708,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),Z6723,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R (R Z7698 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,⟨Z1175,(R (R Z5257 u63 63) u127 127),Z1175,Z1175⟩,⟨(R u109 Z1906 109),(R (R Z5867 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u118 Z2768 118),(R (R Z6994 u44 44) u108 108),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4230,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z6172,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R (R Z7231 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4594,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5606,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6494,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7503,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5114 u63 63) u78 78) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6773,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3503,(R (R Z7748 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1211 8),Z5295,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u118 Z1962 118),(R (R Z6002 u44 44) u108 108),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2784 118),Z7047,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4354,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1388,(R (R Z5520 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2182,Z6248,Z2182,Z2182⟩,⟨Z2991,(R (R Z7265 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z696,(R (R (R Z4647 u63 63) u103 103) u127 127),Z696,Z696⟩,⟨(R u29 Z1501 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6556,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3284 64),Z7570,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u84 Z1035 84),(R Z5141 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1763,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2586 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3570,(R (R Z7800 u44 44) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1118 u54 54),(R Z5175 u78 78),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1828,(R (R Z5815 u63 63) u127 127),Z1828,Z1828⟩,⟨(R Z2650 u20 20),Z6906,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5434,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2033,Z6072,Z2033,Z2033⟩,⟨(R u64 Z2857 64),Z7124,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4467 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1417,(R Z5563 u103 103),Z1417,Z1417⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨(R Z3047 u127 127),(R (R Z7325 u44 44) u108 108),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4720 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5690,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6644 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3399,Z7661,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,Z5231,Z1149,Z1149⟩,⟨Z1860,Z5847,Z1860,Z1860⟩,⟨(R u84 Z2672 84),Z6974,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4182 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1330,Z5462,Z1330,Z1330⟩,⟨Z2073,Z6132,Z2073,Z2073⟩,⟨(R u113 Z2927 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4542,Z557,Z557⟩,⟨(R Z1462 u76 76),(R (R Z5585 u63 63) u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2312 45),Z6458,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3080,(R (R Z7370 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5072 u63 63) u78 78) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1644 80),Z5713,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),Z6736,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,Z7709,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,Z5268,Z1193,Z1193⟩,⟨Z1931,(R (R Z5871 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u118 Z2772 118),(R (R Z7009 u44 44) u108 108),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4250 u63 63) u127 127),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1357,(R (R Z5493 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2153,Z6186,Z2153,Z2153⟩,⟨Z2976,Z7240,Z2976,Z2976⟩⟩,⟨⟨Z618,Z4615,Z618,Z618⟩,⟨(R u93 Z1489 93),Z5610,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R Z6508 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3183 u54 54),Z7509,(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z5118 u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1736,Z5747,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6821,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,Z7756,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1221 8),Z5300,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u118 Z1969 118),Z6024,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2797,(R (R Z7061 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4368 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R (R Z5531 u63 63) u127 127),Z1395,Z1395⟩,⟨(R Z2186 u108 108),Z6260,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2995,(R (R Z7272 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R Z747 u16 16),Z4662,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6572,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,(R (R Z7598 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1039 84),(R Z5146 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1774,(R (R Z5785 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2590 49),Z6870,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3578,(R (R Z7820 u44 44) u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1124,Z1124⟩,⟨Z1837,(R Z5825 u103 103),Z1837,Z1837⟩,⟨(R Z2654 u20 20),Z6911,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u8 Z250 8),(R Z4138 u78 78),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1293 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2040 8),Z6092,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2863 u54 54),(R (R Z7138 u44 44) u108 108),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨(R u12 Z516 12),Z4490,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1429 12),Z5569,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2239 u108 108),Z6418,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3051 u127 127),Z7337,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4728 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6668,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3433,(R (R Z7669 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,Z5241,Z1155,Z1155⟩,⟨Z1867,(R (R Z5851 u63 63) u127 127),Z1867,Z1867⟩,⟨(R Z2705 u54 54),Z6984,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u8 Z310 8),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1343,Z5469,Z1343,Z1343⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6142 u44 44) u108 108),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2939 113),Z7212,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4552 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1472 29),Z5591,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),(R (R Z6466 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7380 u44 44) u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z969 84),(R Z5096 u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5722,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6753,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,(R (R Z7716 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,Z5275,Z1198,Z1198⟩,⟨(R Z1947 u54 54),Z5907,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u118 Z2776 118),(R (R Z7016 u44 44) u108 108),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u8 Z363 8),Z4320,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1368,Z5500,Z1368,Z1368⟩,⟨(R Z2159 u44 44),Z6194,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2983,Z7248,Z2983,Z2983⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4623 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),Z5618,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6528,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3276 64),Z7522,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z5124 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1752,(R (R Z5751 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u113 Z2556 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,Z7773,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3854,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1231,Z5310,Z1231,Z1231⟩,⟨Z1984,Z6035,Z1984,Z1984⟩,⟨(R (R Z2834 u103 103) u127 127),Z7083,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z455,(R (R Z4419 u63 63) u127 127),Z455,Z455⟩,⟨Z1404,Z5536,Z1404,Z1404⟩,⟨Z2209,Z6280,Z2209,Z2209⟩,⟨Z2999,Z7279,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4671 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),Z5660,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),Z6586,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3333,Z7635,Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,(R Z5792 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6889,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z5163 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z5801 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1240 84),Z5425,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1998,Z6048,Z1998,Z1998⟩,⟨(R (R Z2839 u103 103) u127 127),Z7098,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R Z4439 u103 103),Z478,Z478⟩,⟨Z1409,Z5542,Z1409,Z1409⟩,⟨(R Z2214 u44 44),Z6360,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3029,Z7308,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1530 93),Z5674,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z6614,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3368,Z7644,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1134 118),(R (R (R Z5191 u63 63) u78 78) u127 127),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1847,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1847,Z1847⟩,⟨(R u84 Z2663 84),Z6947,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z283,(R Z4155 u78 78),Z283,Z283⟩,⟨Z1316,(R (R Z5453 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u8 Z2048 8),Z6114,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2876,(R (R Z7152 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z525,(R (R Z4512 u63 63) u127 127),Z525,Z525⟩,⟨(R u84 Z1444 84),Z5577,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),Z6434,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3057 64),Z7351,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u84 Z924 84),(R Z5059 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1591 93),Z5705,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6714,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,(R (R Z7690 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1171,Z5249,Z1171,Z1171⟩,⟨(R u45 Z1879 45),(R (R Z5862 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u118 Z2762 118),Z6990,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R Z347 u72 72),Z4218,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1349,Z5478,Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z6160,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2958,Z7228,Z2958,Z2958⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4587 u63 63) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1479 29),Z5599,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2321 109),Z6484,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,Z7492,Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6770,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,(R (R Z7741 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1204 8),(R Z5288 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u118 Z1953 118),Z5986,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2781 118),Z7042,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4339 u103 103),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1383,(R (R Z5507 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2172,Z6224,Z2172,Z2172⟩,⟨Z2988,Z7257,Z2988,Z2988⟩⟩,⟨⟨(R Z693 u16 16),(R Z4642 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),Z5632,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3281 64),(R (R Z7539 u44 44) u108 108),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u84 Z1032 84),(R Z5133 u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1760,(R Z5762 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2577 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3547,Z7784,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1096,Z1096⟩,⟨Z1822,(R (R Z5810 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2628,Z6899,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z5430 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2002,Z6060,Z2002,Z2002⟩,⟨Z2847,(R (R Z7111 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4458,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1413,(R Z5560 u103 103),Z1413,Z1413⟩,⟨Z2232,Z6392,Z2232,Z2232⟩,⟨Z3041,Z7314,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4715,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u78 78),(R Z5682 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6630 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3393,(R (R Z7653 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 Z1141 118),Z5218,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1854,(R (R Z5842 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2668,Z6960,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u72 72),(R Z4167 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1327,Z5458,Z1327,Z1327⟩,⟨Z2067,Z6126,Z2067,Z2067⟩,⟨(R Z2891 u128 128),Z7159,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z554,Z4526,Z554,Z554⟩,⟨Z1452,Z5582,Z1452,Z1452⟩,⟨(R u45 Z2304 45),Z6452,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3065 64),Z7356,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z936,(R Z5067 u78 78),Z936,Z936⟩,⟨(R Z1627 u16 16),(R Z5709 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,Z7699,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z1177,Z5258,Z1177,Z1177⟩,⟨(R u109 Z1917 109),(R (R Z5868 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u118 Z2769 118),Z7001,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4238,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1354,Z5490,Z1354,Z1354⟩,⟨Z2133,Z6180,Z2133,Z2133⟩,⟨Z2968,Z7234,Z2968,Z2968⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4595,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6496,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7505 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z5115 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1723,(R (R Z5737 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6799 u44 44) u108 108),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3505,(R (R Z7750 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1215 8),Z5296,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1963,(R (R Z6004 u44 44) u108 108),Z1963,Z1963⟩,⟨(R u118 Z2785 118),Z7055,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4358,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1391,Z5522,Z1391,Z1391⟩,⟨(R Z2183 u108 108),Z6252,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,Z7266,Z2992,Z2992⟩⟩,⟨⟨Z724,(R (R (R Z4648 u63 63) u103 103) u127 127),Z724,Z724⟩,⟨(R u29 Z1502 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6560,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R Z3286 u63 63) 64),(R (R Z7571 u44 44) u108 108),(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨(R u84 Z1036 84),(R Z5142 u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1765,(R (R Z5773 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z6865 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3572,(R (R Z7801 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1119 u54 54),(R Z5176 u78 78),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1830,(R (R Z5816 u63 63) u127 127),Z1830,Z1830⟩,⟨(R Z2651 u20 20),Z6907,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3888,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),Z5436,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2034 8),(R (R Z6074 u44 44) u108 108),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 Z2858 64),Z7129,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4468 u63 63) u127 127),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1419 12),(R Z5564 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2236 u108 108),Z6412,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3048 u127 127),Z7332,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4722,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z5691,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3401,Z7663,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,Z5232,Z1151,Z1151⟩,⟨Z1863,Z5848,Z1863,Z1863⟩,⟨(R u84 Z2673 84),(R (R Z6975 u44 44) u108 108),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z300,(R Z4183 u78 78),Z300,Z300⟩,⟨Z1336,(R (R Z5463 u63 63) u127 127),Z1336,Z1336⟩,⟨(R (R Z2078 u72 72) u103 103),Z6134,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),Z7205,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4546,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6460,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3082,Z7371,Z3082,Z3082⟩⟩,⟨⟨(R Z960 u20 20),(R Z5090 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1646 80),Z5714,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2515 113),Z6740,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R (R Z7712 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R Z5269 u103 103),Z1195,Z1195⟩,⟨Z1937,(R (R Z5872 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u118 Z2773 118),Z7010,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4251 u63 63) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1358,Z5495,Z1358,Z1358⟩,⟨Z2156,Z6188,Z2156,Z2156⟩,⟨Z2978,(R (R Z7241 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4618 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5612,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u118 Z3202 118),Z7510,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z5120 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1737,Z5748,Z1737,Z1737⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6822 u44 44) u108 108),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3531,Z7757,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1223 u20 20),(R (R Z5302 u63 63) u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u118 Z1970 118),Z6030,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2808 u63 63),Z7062,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4401,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5532,Z1396,Z1396⟩,⟨Z2187,(R (R Z6266 u44 44) u108 108),Z2187,Z2187⟩,⟨Z2996,(R (R Z7274 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R Z748 u16 16),Z4666,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2381 u78 78),(R (R Z6574 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3320,(R (R Z7605 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1040 84),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1788,(R (R Z5787 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z6884,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,(R (R Z7821 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u118 Z1125 118),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1840 u44 44),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2659,Z6913,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z261 8),(R Z4140 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1299 93),Z5443,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2043 8),Z6096,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u118 Z2867 118),Z7139,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u12 Z518 12),Z4502,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1432 12),Z5570,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2240 u108 108),Z6420,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3052,Z7339,Z3052,Z3052⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4730 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),Z5698,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2499 49),Z6692,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,(R (R Z7671 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,Z5244,Z1158,Z1158⟩,⟨(R Z1868 u108 108),(R (R Z5852 u63 63) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6985 u44 44) u108 108),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z320,Z4194,Z320,Z320⟩,⟨Z1345,(R (R Z5472 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2083,(R (R Z6144 u44 44) u108 108),Z2083,Z2083⟩,⟨Z2942,Z7216,Z2942,Z2942⟩⟩,⟨⟨(R Z563 u76 76),(R Z4559 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),Z5592,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R (R Z6468 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3100 u128 128),(R (R Z7381 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z971 84),(R Z5097 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5723,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6756,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,Z7719,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,(R (R Z5276 u63 63) u127 127),Z1199,Z1199⟩,⟨(R Z1948 u54 54),(R (R Z5926 u44 44) u108 108),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2777 118),(R (R Z7018 u44 44) u108 108),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u8 Z365 8),Z4326,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1369,(R (R Z5502 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2161,Z6196,Z2161,Z2161⟩,⟨Z2984,Z7249,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5623,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6534,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3277 64),(R (R Z7524 u44 44) u108 108),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u84 Z1028 84),(R Z5125 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1753,(R (R Z5752 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z6840,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3538,(R (R Z7776 u44 44) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3855,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1232 84),(R (R Z5311 u63 63) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1987,Z6036,Z1987,Z1987⟩,⟨(R Z2835 u127 127),Z7085,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨Z1405,Z5538,Z1405,Z1405⟩,⟨(R Z2210 u44 44),Z6284,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3009,Z7280,Z3009,Z3009⟩⟩,⟨⟨Z776,(R (R Z4672 u63 63) u127 127),Z776,Z776⟩,⟨(R u29 Z1510 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6588,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,(R (R Z7636 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5157 u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6890,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,Z5804,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6895,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1242,Z5426,Z1242,Z1242⟩,⟨Z1999,Z6052,Z1999,Z1999⟩,⟨Z2840,Z7107,Z2840,Z2840⟩⟩,⟨⟨Z495,Z4442,Z495,Z495⟩,⟨Z1410,(R (R Z5550 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2229,Z6362,Z2229,Z2229⟩,⟨Z3033,Z7309,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4708 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),Z5675,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6616,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3382,(R (R Z7645 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 Z1137 118),(R (R (R Z5192 u63 63) u78 78) u127 127),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1848,(R Z5835 u103 103),Z1848,Z1848⟩,⟨(R u84 Z2664 84),Z6948,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z292,(R Z4156 u78 78),Z292,Z292⟩,⟨Z1321,Z5454,Z1321,Z1321⟩,⟨(R u8 Z2049 8),Z6118,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u118 Z2878 118),(R (R Z7154 u44 44) u108 108),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z531,Z4514,Z531,Z531⟩,⟨Z1446,Z5579,Z1446,Z1446⟩,⟨(R u45 Z2300 45),Z6436,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3059 64),Z7353,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z925 84),(R Z5060 u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1593 93),(R (R Z5706 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6719,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,Z7691,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1172,(R Z5250 u103 103),Z1172,Z1172⟩,⟨(R u45 Z1880 45),Z5863,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u118 Z2763 118),Z6992,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4219,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1350,Z5479,Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z6164,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2959,Z7229,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4588 u63 63) u127 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1483 29),Z5601,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6486,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7494 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5110 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5734,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6771,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,Z7742,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3808,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1205,(R Z5289 u103 103),Z1205,Z1205⟩,⟨(R u118 Z1956 118),Z5992,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2782 118),Z7045,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4342,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1384,(R (R Z5508 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2179,Z6238,Z2179,Z2179⟩,⟨Z2989,(R (R Z7258 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R Z694 u16 16),(R Z4643 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),Z5635,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6548,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3282 64),(R (R Z7546 u44 44) u108 108),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1761,(R Z5763 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z6857,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3564,(R (R Z7797 u44 44) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z5173 u78 78),Z1107,Z1107⟩,⟨Z1824,(R (R Z5813 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2645,Z6903,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z5432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6064,Z2030,Z2030⟩,⟨(R u64 Z2848 64),Z7120,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4462,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1414,(R Z5561 u103 103),Z1414,Z1414⟩,⟨Z2233,Z6402,Z2233,Z2233⟩,⟨Z3045,Z7320,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4718 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R Z5685 u103 103),Z1553,Z1553⟩,⟨(R u80 Z2470 80),(R (R Z6632 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3395,Z7654,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R (R Z5221 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1856,Z5843,Z1856,Z1856⟩,⟨(R u84 Z2669 84),(R (R Z6964 u44 44) u108 108),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4175 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1328,Z5460,Z1328,Z1328⟩,⟨Z2068,Z6128,Z2068,Z2068⟩,⟨(R u49 Z2895 49),Z7177,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,Z4530,Z555,Z555⟩,⟨(R u84 Z1454 84),(R (R Z5583 u63 63) u127 127),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2306 45),Z6454,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3067,Z7362,Z3067,Z3067⟩⟩,⟨⟨(R Z957 u20 20),(R Z5069 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1638 80),Z5710,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),Z6731,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R (R Z7705 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1186,Z5264,Z1186,Z1186⟩,⟨(R Z1920 u103 103),Z5869,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u118 Z2770 118),(R (R Z7002 u44 44) u108 108),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z352 u103 103),Z4242,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,Z5491,Z1355,Z1355⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z2973,Z7238,Z2973,Z2973⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4607,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1487 93),Z5608,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6500,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7506,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z5116 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1729,(R (R Z5742 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u113 Z2550 113),Z6809,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R (R Z7751 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1216,(R (R Z5297 u63 63) u127 127),Z1216,Z1216⟩,⟨(R u118 Z1966 118),Z6008,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2786 118),Z7056,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4366 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z5526,Z1393,Z1393⟩,⟨(R Z2184 u108 108),Z6254,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2993,Z7269,Z2993,Z2993⟩⟩,⟨⟨(R Z745 u16 16),Z4651,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),Z5643,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6564,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7576,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨(R u84 Z1037 84),(R Z5144 u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1770,(R (R Z5778 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,Z7805,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1120 u54 54),(R (R (R Z5177 u63 63) u78 78) u127 127),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1831,(R Z5820 u103 103),Z1831,Z1831⟩,⟨(R Z2652 u20 20),Z6909,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z244,(R Z4122 u78 78),Z244,Z244⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2037 8),(R (R Z6076 u44 44) u108 108),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2859,(R (R Z7130 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨(R u12 Z1423 12),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2237 u108 108),Z6414,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3049,Z7335,Z3049,Z3049⟩⟩,⟨⟨Z883,(R (R Z4726 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z6660,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3403,Z7664,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1152,(R (R Z5234 u63 63) u127 127),Z1152,Z1152⟩,⟨(R Z1865 u108 108),(R (R Z5849 u63 63) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2674 84),Z6979,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u8 Z308 8),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1337,Z5464,Z1337,Z1337⟩,⟨(R (R Z2079 u72 72) u103 103),Z6136,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),Z7206,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4550 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1469 29),Z5587,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6462,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3087,(R (R Z7377 u44 44) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z967 84),(R Z5091 u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1649 80),(R (R Z5716 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2516 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R (R Z7714 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1196,Z5270,Z1196,Z1196⟩,⟨(R Z1945 u54 54),Z5883,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2774 118),Z7013,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4252 u63 63) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1359,(R (R Z5498 u63 63) u127 127),Z1359,Z1359⟩,⟨(R Z2157 u44 44),Z6191,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2979,Z7242,Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4619 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z5615,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6520,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u128 128),Z7513,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z5121 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1749,(R (R Z5749 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6823,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3533,(R (R Z7769 u44 44) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3850,Z141,Z141⟩,⟨(R u84 Z1228 84),Z5308,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1972,Z6032,Z1972,Z1972⟩,⟨Z2817,Z7064,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),Z4403,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5533,Z1401,Z1401⟩,⟨(R Z2188 u108 108),(R (R Z6268 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,(R (R Z7275 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z755 80),Z4667,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R (R Z5651 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R (R Z6576 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3325,(R (R Z7612 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1041 84),(R Z5148 u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1789,(R (R Z5788 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6887,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,(R (R Z7830 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u118 Z1128 118),(R Z5187 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1841,(R Z5828 u103 103),Z1841,Z1841⟩,⟨Z2660,Z6914,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z262 8),(R Z4142 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1304,Z5445,Z1304,Z1304⟩,⟨Z2044,Z6102,Z2044,Z2044⟩,⟨(R u118 Z2869 118),(R (R Z7145 u44 44) u108 108),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u12 Z519 12),Z4506,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1440,(R (R Z5571 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2241,(R (R Z6422 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u64 Z3053 64),Z7341,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4731 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z5699,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),Z6696,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3437,Z7674,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1160,Z5245,Z1160,Z1160⟩,⟨(R Z1869 u108 108),(R (R Z5856 u63 63) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6986,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z326,Z4198,Z326,Z326⟩,⟨Z1346,(R Z5473 u103 103),Z1346,Z1346⟩,⟨(R u45 Z2084 45),Z6148,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z7219,Z2946,Z2946⟩⟩,⟨⟨Z564,Z4563,Z564,Z564⟩,⟨(R u29 Z1474 29),Z5595,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z6472,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7384,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z972 84),(R Z5098 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5724 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R (R Z6757 u44 44) u108 108),Z2522,Z2522⟩,⟨Z3491,Z7733,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z5279,Z1200,Z1200⟩,⟨(R Z1949 u54 54),Z5968,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u118 Z2778 118),(R (R Z7020 u44 44) u108 108),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u8 Z366 8),Z4330,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1370,Z5503,Z1370,Z1370⟩,⟨(R Z2162 u44 44),Z6200,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2985,(R (R Z7250 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4635 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3278 64),Z7525,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1755,(R Z5753 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3540,(R (R Z7778 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3857,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1234 84),(R (R Z5312 u63 63) u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1989,Z6038,Z1989,Z1989⟩,⟨(R Z2836 u103 103),Z7086,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4426,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1406,Z5539,Z1406,Z1406⟩,⟨(R Z2211 u44 44),Z6288,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3021 u63 63),Z7281,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4690 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1526,(R Z5664 u103 103),Z1526,Z1526⟩,⟨(R u45 Z2393 45),Z6592,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,Z7640,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5158 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),Z5797,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z6891,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31679 ok31679)
