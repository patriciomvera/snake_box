import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s39009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 135249863294996) (lf 57349)) (node (lf 19059408916) (lf 109962706092099) (lf 19059408916) (lf 19059408916)) (node (lf 70922862534705) (lf 6715425577628246376478) (lf 70922862534705) (lf 70922862534705)) (node (lf 1144037465621446814) (lf 12349300792) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 11208417415) (lf 3260743) (lf 11141120038) (lf 11208417415)) (node (lf 128104447402121) (lf 900827140743299136) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 1008923975550238806) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1098987171132375110) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154370575) (lf 3408255) (lf 8560172045895129923620) (lf 3154370575)) (node (lf 31339638464533) (lf 819749699845537808) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054918) (lf 7527091336166825705524) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906480301) (lf 8560117987306438590472) (lf 15906480301) (lf 15906480301))) (node (node (lf 30238650343447) (lf 900803493190197272) (lf 972891877311971408) (lf 30238650343447)) (node (lf 101717107875993) (lf 810742501127651352) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441649815) (lf 936833943771676680) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577667257) (lf 972854491231944716) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1335431) (lf 3490079) (lf 7969876226739257507860) (lf 1335431)) (node (lf 303139) (lf 819750800632234030) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9371810767442782191646) (lf 1614019) (lf 1614019)) (node (lf 123709823844560) (lf 828752501791981604) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 92919001325703) (lf 3473749) (lf 129754720993336) (lf 92919001325703)) (node (lf 15772000427) (lf 1144024269602144328) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 1144013272942362676) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 5534653800828964536328) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 92368640958480) (lf 936849882931986480) (lf 9346855575561)) (node (lf 134702322458773) (lf 7084360451406527102992) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 8265105214304626065460) (lf 123709085556937) (lf 123709085556937)) (node (lf 15973843176) (lf 1044909888931430408) (lf 15973843176) (lf 15973843176))) (node (node (lf 118207768879239) (lf 94568603738142) (lf 118207768879239) (lf 118207768879239)) (node (lf 1007677) (lf 7084360455804573614104) (lf 1007677) (lf 1007677)) (node (lf 6510288969) (lf 936833944040112140) (lf 6510288969) (lf 6510288969)) (node (lf 16376496316) (lf 9002947933666353479692) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 10066722838) (lf 2483200005)) (node (lf 99517413499013) (lf 819754099167117364) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839069255) (lf 117659288272982) (lf 5839069255) (lf 5839069255)) (node (lf 1925351) (lf 1098969578946330662) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3375457) (lf 134153707094086) (lf 7379454317793767399558)) (node (lf 61026184060967) (lf 774702708455309328) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 963882481986748492) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908965) (lf 9002677715489687502856) (lf 1908965) (lf 1908965))) (node (node (lf 79724123619464) (lf 900799095143424016) (lf 7305793459875714990136) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 9371810759746200797200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 7527172407557188288576) (lf 16309182611) (lf 16309182611)) (node (lf 2007283) (lf 8559955859918876213260) (lf 2007283) (lf 2007283))) (node (node (lf 48929945346069) (lf 918841536971112478) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 7896107267041817853976) (lf 4362575925) (lf 4362575925)) (node (lf 1558312547588390986) (lf 972862741193359374) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 211114890608704) (lf 118756785979406) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 8560226081394077073430) (lf 1543577607)) (node (lf 127005338443943) (lf 1008913530995081268) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 864791195288076342) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 891820488761327684) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787525) (lf 3244397) (lf 135255768875116) (lf 112709673787525)) (node (lf 35737416622097) (lf 7526983229984559317008) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117504253868195217548) (lf 9371765740242601426990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 200118431989860) (lf 129751499767816) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 3556974613) (lf 711652308504789016) (lf 936856483223175236) (lf 3556974613)) (node (lf 9076626847213796245654) (lf 7084261376612771282968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 85221681618958) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 130851279847436) (lf 17114783959) (lf 17114783959))) (node (node (lf 119309428007063) (lf 117660831776854) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341879) (lf 783720903766032414) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1044920335634071572) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 7231799298206673846292) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3408153) (lf 882786895388868628) (lf 286727)) (node (lf 1288063580368977934) (lf 117659288232022) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11806492703664705568816) (lf 7896017198347805163550) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010280529) (lf 13959913552) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1122313) (lf 3408201) (lf 14496235568) (lf 1122313)) (node (lf 128105521160329) (lf 1008911876090257472) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035271) (lf 819750801236213806) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986864231) (lf 1044949473161969744) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365063) (lf 3539327) (lf 891802894763343908) (lf 87420906365063)) (node (lf 93089501971846011145191444) (lf 963864887921655824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879004368910) (lf 7379562419573154644020) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13503584176538450182190) (lf 8560172030501967134728) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 30238650327059) (lf 918841536568459288) (lf 1098997064925085784) (lf 30238650327059)) (node (lf 106115288703129) (lf 963864888458526744) (lf 106115288703129) (lf 106115288703129)) (node (lf 8191327264458147414166) (lf 1098963530357309448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 15638143161) (lf 7231952416195958210572) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1597579) (lf 3227941) (lf 9076680871163843870740) (lf 1597579)) (node (lf 1400995) (lf 864786790463569966) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9371846796239801221150) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 1044925283906158628) (lf 827427) (lf 827427))) (node (node (lf 92918464454789) (lf 3408215) (lf 108864805060676) (lf 92918464454789)) (node (lf 95119232770189) (lf 1008918479804039244) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 963870387358842934) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 78074452492296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 107213927612432) (lf 972885277557686320) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 8264952072126085890064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556881) (lf 7896071254737473241142) (lf 123709085556881) (lf 123709085556881)) (node (lf 15839592656) (lf 7231763265011608305676) (lf 15839592656) (lf 15839592656))) (node (node (lf 100615985488007) (lf 810737553727979550) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 8264952076524132401176) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438467608) (lf 1098963530625744908) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 5534689832924518449166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 118757322850326) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 864790088998453300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 819750800967778350) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 108862053597232) (lf 1990891) (lf 1990891))) (node (node (lf 9814001136676590682123) (lf 3514795) (lf 127557308317776) (lf 9814001136676590682123)) (node (lf 91277957943850287122169870) (lf 7379382255796850196496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386436) (lf 1144031964640034902) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1908905) (lf 7231799291609604079624) (lf 1908905) (lf 1908905))) (node (node (lf 114358941237384) (lf 918813493921341456) (lf 7674737348549831868472) (lf 114358941237384)) (node (lf 101717107859607) (lf 9371846788543219826704) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852417093) (lf 8265060184905422045248) (lf 7852417093) (lf 7852417093)) (node (lf 2007221) (lf 7231799293808627335180) (lf 2007221) (lf 2007221))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 8265060162915189489688) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 1107970730014720014) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 9530507278) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 101166076067876) (lf 2617368583)) (node (lf 100617059360903) (lf 864791194952532022) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 900825489865244736) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 1044942876092203076) (lf 15906709733) (lf 15906709733))) (node (node (lf 918813498284261508) (lf 3195253) (lf 135256305746036) (lf 918813498284261508)) (node (lf 167130062790672) (lf 94569275457552) (lf 167130062790672) (lf 167130062790672)) (node (lf 8707854109071898083468) (lf 8265006131814288850990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 738665114269679624) (lf 15906726093) (lf 15906726093))) (node (node (lf 434197) (lf 94568201084952) (lf 1044942874280263748) (lf 434197)) (node (lf 35737953558581) (lf 9371657641756916432920) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 130852286586990) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 6125057699778824273932) (lf 16577650871) (lf 16577650871))) (node (node (lf 119309428007049) (lf 95669055676462) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575607) (lf 900814494077878302) (lf 12953575607) (lf 12953575607)) (node (lf 778327) (lf 747682760361295894) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 9076473705580984451092) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 1107966880112836628) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 123156846370912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953567420) (lf 7379517371482252951582) (lf 12953567420) (lf 12953567420)) (node (lf 1585337444088922192) (lf 15838961772) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 79791760533807327459983364) (lf 3457357) (lf 16375513136) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 1144021520621748288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 1008901985586118702) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 1044953871208480856) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 3277185) (lf 9076870031144286797860) (lf 96217938911367)) (node (lf 101716973740197) (lf 6715398548333900709904) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448785) (lf 9371810779537410097204) (lf 5436448785) (lf 5436448785)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023))) (node (node (lf 84022336846697872777953286) (lf 1008889885857701912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622745) (lf 6715398552731947221016) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 698140415009931276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1108019664322756792) (lf 7969876222341210996748) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1089541) (lf 3162407) (lf 8560181044298291658772) (lf 1089541)) (node (lf 1315106070263537698) (lf 900827139535339566) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 125907840344261) (lf 8265105202209998159902) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 91269867372582) (lf 942147) (lf 942147))) (node (node (lf 92919001391241) (lf 3277145) (lf 130855037943876) (lf 92919001391241)) (node (lf 1062944631225090188) (lf 1008923977362178134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 918839888643194944) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621353597059760200) (lf 6051198663690790535176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398541) (lf 878297594512916496) (lf 972886377069330480) (lf 44533509398541)) (node (lf 31339772796967) (lf 7527091316375616405520) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206673) (lf 8265042165009354391606) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 81373255860236) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 878301993499017246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 8264961083723387158552) (lf 1564851) (lf 1564851)) (node (lf 14564384921) (lf 10403037198) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 7674521152677973508110) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 10067378198) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 900827139937992756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 963865989043896366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 130852286480432) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3309923) (lf 127557845188696) (lf 1155085)) (node (lf 131404458746023) (lf 9371630615761105649680) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 7527082325669036064814) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261412394) (lf 91268592222216) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10109185075051545919507) (lf 963859940119330832) (lf 7674737355146901635140) (lf 10109185075051545919507)) (node (lf 135801968418967) (lf 8265105194513416765456) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852302357) (lf 9371954901322555981888) (lf 7852302357) (lf 7852302357)) (node (lf 69826975162423) (lf 9395634188) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10330573011789929414664) (lf 11544101027) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548461) (lf 9371954879332323426328) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 738675560972320788) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 7674737325460087685134) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 127554355527716) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 900827140072210486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 1144019869743693888) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 107762542444612) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401540) (lf 3309943) (lf 8781397866791225835556) (lf 918828891648401540)) (node (lf 12148170899) (lf 864783497096069136) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 9371846805035894243374) (lf 5436399631) (lf 5436399631)) (node (lf 1941733) (lf 882780298319101960) (lf 1941733) (lf 1941733))) (node (node (lf 83572884127876) (lf 810737553325326360) (lf 9076734941847163109446) (lf 83572884127876)) (node (lf 1405154423445291032) (lf 819747501359153176) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 103367511432038939215151126) (lf 698140414741495816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 747674507178983436) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7969822186296669536392) (lf 98967589773364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292335) (lf 1144008873956327454) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 936833944711200790) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 9932505108) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 8560117993903508357140) (lf 1335429)) (node (lf 999886538786652302) (lf 139649520484419) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 7379562407478526738462) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 1269888) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9740205143287027277828) (lf 3457359) (lf 108863999754296) (lf 9740205143287027277828)) (node (lf 3154468875) (lf 963880277192015939) (lf 3154468875) (lf 3154468875)) (node (lf 128107668906181) (lf 900818893063913524) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 1099005862830047336) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206245908618) (lf 878285499884830736) (lf 891803994274971686) (lf 783713206245908618)) (node (lf 101716973625493) (lf 7895990169053459496976) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 9371846808334429126708) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960209) (lf 936823497874341896) (lf 16040960209) (lf 16040960209))) (node (node (lf 87421443301511) (lf 92369916772382) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416524441) (lf 7895990173451506008088) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 85221546786828) (lf 5973401625) (lf 5973401625)) (node (lf 1007731) (lf 7674737324360576057356) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8781623037976501747732) (lf 4630585349)) (node (lf 95119098552453) (lf 1008913530592428078) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 98967590600756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 936839992360697894) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3473755) (lf 114362497499206) (lf 6198790635083801870468)) (node (lf 1433647) (lf 1144037459110920259) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 918844286689706056) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 7231790284410349322248) (lf 1908967) (lf 1908967))) (node (node (lf 79724190736521) (lf 819734301515366416) (lf 1044949469739221040) (lf 79724190736521)) (node (lf 65424767508503) (lf 7379562399781945344016) (lf 65424767508503) (lf 65424767508503)) (node (lf 942163) (lf 9371864823832450269238) (lf 942163) (lf 942163)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 900806791725080606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 7896071238244798824472) (lf 1466523) (lf 1466523)) (node (lf 1008925627905540248) (lf 828747553117241358) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204243140798) (lf 101164599672846) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 8560172038198548529174) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 963869287243235380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 900818892795478068) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 891813891691561016) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 130857453863016) (lf 9887797105876965343236)) (node (lf 1071952929991475342) (lf 6641539514444890226704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 7084369475098456277038) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 1144003925214478352) (lf 891820486949388356) (lf 14161207443)) (node (lf 135801968320663) (lf 774706007527112728) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531287650483863572) (lf 9371954905720602493000) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 17114783987) (lf 114358605185036) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 100066832859171) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592287) (lf 864783498035593246) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 882790749048438804) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 82473304375316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 101166210285606) (lf 13355786375)) (node (lf 92919941079177) (lf 1008913531129298998) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 1144024267790205000) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 972886379418288198) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154255887) (lf 3219847) (lf 1098968476816900132) (lf 3154255887)) (node (lf 16308920467) (lf 1008898685172187152) (lf 16308920467) (lf 16308920467)) (node (lf 7449698319) (lf 8265105211006091182126) (lf 7449698319) (lf 7449698319)) (node (lf 1941677) (lf 74775381016584) (lf 1941677) (lf 1941677))) (node (node (lf 98966248267908) (lf 878301993096364056) (lf 9076843028238220197958) (lf 98966248267908)) (node (lf 101717107974297) (lf 963862689435271192) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748119) (lf 85221278351368) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896665) (lf 747674512547692556) (lf 16577896665) (lf 16577896665))) (node (node (lf 1269907) (lf 105564660326464) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 7527055295275178770462) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 1098963531296833558) (lf 15101321375) (lf 15101321375)) (node (lf 3457297) (lf 114359142055956) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 548869) (lf 3293463) (lf 9933160468) (lf 548869)) (node (lf 19059408908) (lf 109964250415176) (lf 19059408908) (lf 19059408908)) (node (lf 11806208975238779568176) (lf 7084360459103108497438) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 13154607172) (lf 1843297) (lf 1843297))) (node (node (lf 13355901063) (lf 3293511) (lf 13153894448) (lf 13355901063)) (node (lf 101716168319113) (lf 918841539252813888) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 1144031964371599446) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1107994370387132486) (lf 7986815079) (lf 7986815079))) (node (node (lf 81604190059559036492267526) (lf 3441023) (lf 8781532974780047196196) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 864785696119324688) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 7896026217641687826484) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 900827138058944536) (lf 9003056057440805912656) (lf 47830836387863)) (node (lf 12416639145) (lf 819749700382408728) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 972862740790706184) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443580633) (lf 1044912086343614476) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597575) (lf 3522847) (lf 8560172037099036901396) (lf 1597575)) (node (lf 319523) (lf 819750794189783086) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 7527172388865490616350) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 882795697320525860) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3490133) (lf 134152767569976) (lf 110511187370119)) (node (lf 11745452171) (lf 963882476215304259) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 864791195556511798) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 107213659176976) (lf 972878680487821360) (lf 26939175854093)) (node (lf 6936804533563976614036) (lf 7379508356586416799760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 9371909858729212428340) (lf 14027432137) (lf 14027432137)) (node (lf 130857723298000) (lf 1071931486695702536) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 118209782161559) (lf 783715955963707422) (lf 118209782161559) (lf 118209782161559)) (node (lf 516139) (lf 7379508360984463310872) (lf 516139) (lf 516139)) (node (lf 6510288921) (lf 972862741059141644) (lf 6510288921) (lf 6510288921)) (node (lf 16376365244) (lf 8560262104693537964044) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 101165136543766) (lf 4630683653)) (node (lf 125906229502117) (lf 819754092724666420) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 123156846411872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1107976778201088038) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3408225) (lf 135253218738246) (lf 7379454317793767399556)) (node (lf 61026184060943) (lf 6420151563962208682000) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 1008918478260535372) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 9076464691784659927048) (lf 15638241481) (lf 15638241481))) (node (node (lf 936828446616682632) (lf 900809545336029200) (lf 7674728341350577111096) (lf 936828446616682632)) (node (lf 101717107957927) (lf 7527172381168909221904) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089988771729391762) (lf 7896107289032050409536) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662517) (lf 666609719254876172) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301641) (lf 963857187447791646) (lf 31337759301641) (lf 31337759301641)) (node (lf 532541) (lf 8265042148516679974936) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 1044920335231418382) (lf 1827037) (lf 1827037)) (node (lf 1729453183866765376) (lf 129751902421006) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 972859991474765846) (lf 2617319431)) (node (lf 100616656707719) (lf 1144013272338382900) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745223) (lf 918834390816620598) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 891820486613844036) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 3162479) (lf 15838740588) (lf 112711552868493)) (node (lf 167130062790702) (lf 7895918111459421437968) (lf 167130062790702) (lf 167130062790702)) (node (lf 8707800064226900869260) (lf 7379562416274619760686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 200118431989836) (lf 134149546344456) (lf 200118431989836) (lf 200118431989836))) (node (node (lf 204821) (lf 878288798956634136) (lf 8560262135479863541828) (lf 204821)) (node (lf 9076653869361651826838) (lf 7379409281792660979736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 90170356359204) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783927) (lf 134149814779916) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094446217) (lf 123158389915744) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 810742501530304542) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 1071941933398343700) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 7305586274501646270484) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3424537) (lf 972858889278455828) (lf 548871)) (node (lf 1288081172555022350) (lf 117659287601219) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115624304824) (lf 8264952079822667284510) (lf 106115624304824) (lf 106115624304824)) (node (lf 12987084341976450662480) (lf 14496784472) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 40133315338247) (lf 3457353) (lf 15570108464) (lf 40133315338247)) (node (lf 828755251310133384) (lf 1008913531800387648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455614601) (lf 864786797510000686) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 1071971070926241872) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 3178881) (lf 8560262117887677497380) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 1008900884195442704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 7527136372163099492404) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 882780302345797640) (lf 17114718443) (lf 17114718443))) (node (node (lf 47830836371475) (lf 963859940656201752) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526453) (lf 1008900884732313624) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571222) (lf 1107970729612066824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306680024) (lf 7305739392490930634764) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1335443) (lf 3260709) (lf 882786899415564308) (lf 1335443)) (node (lf 1466531) (lf 878307492130979886) (lf 1466531) (lf 1466531)) (node (lf 5167980613) (lf 7896125284738862252062) (lf 5167980613) (lf 5167980613)) (node (lf 843843) (lf 1071946881670430756) (lf 843843) (lf 843843))) (node (node (lf 110510650499205) (lf 3424599) (lf 114362363281476) (lf 110510650499205)) (node (lf 130303739076749) (lf 1144026463994478659) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 1008906383632629814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 639585922467348488) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398543) (lf 783705503086960656) (lf 1044942872669356080) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 9371756716550672252944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 8265006136212335362102) (lf 14027432081) (lf 14027432081)) (node (lf 7986913395) (lf 7305550241306580729868) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 810734798842003486) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 9371756720948718764056) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 1107970729880502284) (lf 15101272279) (lf 15101272279)) (node (lf 70927023792239) (lf 81373390077966) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 130851950936086) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 878307492533633076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 864786797241565230) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 114359611818032) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3539297) (lf 130855843250256) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 7526956208386795044880) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12248998395249496195084) (lf 1144037462198173792) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638012073) (lf 7969669054559328321544) (lf 15638012073) (lf 15638012073))) (node (node (lf 114358941221000) (lf 918823943845543952) (lf 8560181064089500958776) (lf 114358941221000)) (node (lf 135802102669479) (lf 7896125277042280857616) (lf 135802102669479) (lf 135802102669479)) (node (lf 5570600981) (lf 9371864829330008408128) (lf 5570600981) (lf 5570600981)) (node (lf 16443547829) (lf 675616918509633548) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 1144003926154002462) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581245) (lf 9371864807339775852568) (lf 1581245) (lf 1581245)) (node (lf 1827027) (lf 698140415546802196) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 8781478919489890746382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 107763145932836) (lf 4764852231)) (node (lf 127005875364007) (lf 864791188510081078) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 918839888374759488) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1071964473856475204) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3162487) (lf 16375611508) (lf 7527046280383705464964)) (node (lf 1466419) (lf 783718703803252752) (lf 1466419) (lf 1466419)) (node (lf 5436432455) (lf 9371810776238875213870) (lf 5436432455) (lf 5436432455)) (node (lf 15906726061) (lf 7969741112153366380552) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 107213927677976) (lf 1071964472044535876) (lf 99516071190675)) (node (lf 31339772813337) (lf 94569275523096) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 698134917183275016) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 7231862344203410636812) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828746454143238280) (lf 107214062059566) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 918828892587393054) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 85222217875478) (lf 8523604055) (lf 8523604055)) (node (lf 3457291) (lf 675621316556144660) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 81372450783252) (lf 1106053)) (node (lf 105014031999119) (lf 123156845822019) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953567416) (lf 7527091324072197799966) (lf 12953567416) (lf 12953567416)) (node (lf 1585337444088873040) (lf 15973179502) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 9740205138888510980100) (lf 3359055) (lf 16509747248) (lf 9740205138888510980100)) (node (lf 1044936279962468488) (lf 918844280247222339) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311039013061) (lf 1144009974407479342) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 1071975468972752984) (lf 6912794663) (lf 6912794663))) (node (node (lf 6420178585566483398790) (lf 3342721) (lf 7969876236634862157862) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 7084333429808762830864) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 7527172400960118521908) (lf 6510223433) (lf 6510223433)) (node (lf 17114718383) (lf 891787501600555016) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546404981246148614) (lf 1008913529116033048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288604825) (lf 7084333434206809341976) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777753) (lf 10403020812) (lf 1777753) (lf 1777753)) (node (lf 135255501242552) (lf 8560172032700990390284) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 872488965) (lf 3211559) (lf 8560226080294565445652) (lf 872488965)) (node (lf 1315106069256880132) (lf 918841538044854318) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 112713432342661) (lf 9371909846634584522782) (lf 112713432342661) (lf 112713432342661)) (node (lf 942115) (lf 828753601303609382) (lf 942115) (lf 942115))) (node (node (lf 110511187435657) (lf 3359067) (lf 134153572876356) (lf 110511187435657)) (node (lf 1062952877763674252) (lf 1144031964036055126) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 630859) (lf 963875884916981824) (lf 630859) (lf 630859)) (node (lf 1621353597059760200) (lf 6124985639985762959368) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398537) (lf 810737552788455440) (lf 1044943972181000240) (lf 44533509398537)) (node (lf 65424767508531) (lf 7896026197850478526480) (lf 65424767508531) (lf 65424767508531)) (node (lf 1008921229187940496) (lf 9371846809433940754486) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880275) (lf 6051198665889813790732) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 864780749256523806) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 9371765728147973521432) (lf 1564843) (lf 1564843)) (node (lf 15101272265) (lf 738675560569667598) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 90169483231246) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 738672805482364950) (lf 13221601413)) (node (lf 1368103) (lf 918833290969448500) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1008901985317683246) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 134150821412912) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167489035) (lf 3178857) (lf 130856380121176) (lf 5167489035)) (node (lf 131403384938639) (lf 756691608480759824) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 7896017207143898185774) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 9127198728) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 963849490866397200) (lf 7969885260326791331908) (lf 10134659219)) (node (lf 105015642742935) (lf 9371909838938003128336) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531287650886631492) (lf 9371864833728054919240) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 69826975031351) (lf 101164465455116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028832560988180) (lf 13087637672) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 94569275572254) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 9076734911060837531662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 135250937036836) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 918841538581725238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 918844286421270600) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 107760730464324) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3342711) (lf 882795691481890852) (lf 1171471)) (node (lf 16308936883) (lf 900812294115098640) (lf 16308936883) (lf 16308936883)) (node (lf 7449747471) (lf 7896125293534955274286) (lf 7449747471) (lf 7449747471)) (node (lf 15906676941) (lf 891787497708060680) (lf 15906676941) (lf 15906676941))) (node (node (lf 98966248267922) (lf 810731500307120152) (lf 936857582734803014) (lf 98966248267922)) (node (lf 1405158271937331224) (lf 864783497632940056) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 103367511432038939215052822) (lf 10402988040) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310192311) (lf 7231871351402665394188) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878684850667656) (lf 107214464712756) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 6641611579735509680158) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 972862741730230294) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 101165002326036) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 828743703887020052) (lf 1597573)) (node (lf 999903581552459926) (lf 139651064365182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 7527136360068471586846) (lf 581699) (lf 581699)) (node (lf 123709958095064) (lf 1048699) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 84122371432583) (lf 3375445) (lf 114361557975096) (lf 84122371432583)) (node (lf 7181033515) (lf 963880284506996808) (lf 7181033515) (lf 7181033515)) (node (lf 119310502109321) (lf 918833291573428276) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1108013062084804712) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206245908614) (lf 734173610343907344) (lf 8560262118987189125158) (lf 783713206245908614)) (node (lf 134702591025317) (lf 8264925050528321617936) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 7896125296833490157620) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040927441) (lf 8560262102494514708488) (lf 16040927441) (lf 16040927441))) (node (node (lf 100615985504407) (lf 92369580482590) (lf 100615985504407) (lf 100615985504407)) (node (lf 7084382990303170461848) (lf 8264925054926368129048) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332287348809) (lf 828747552983023628) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007723) (lf 7969885229540465754124) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 9076770943156391444500) (lf 1409392645)) (node (lf 125905692598437) (lf 1144009971319816227) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 105564660367424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 972868789379727398) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3490139) (lf 118760544075846) (lf 7379382255801213173892)) (node (lf 26941189349415) (lf 1144037463741677664) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053954476615417994) (lf 963880282963492936) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257865) (lf 7305577260705321746440) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059469) (lf 864780748316999696) (lf 1044953867785797680) (lf 114908697059469)) (node (lf 65424633159703) (lf 7527136352371890192400) (lf 65424633159703) (lf 65424633159703)) (node (lf 679955) (lf 8265105215404137693238) (lf 679955) (lf 679955)) (node (lf 7852679221) (lf 7305577262904345001996) (lf 7852679221) (lf 7852679221))) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 8265006119719660945432) (lf 1400987) (lf 1400987)) (node (lf 778323) (lf 882790748645785614) (lf 778323) (lf 778323)) (node (lf 140203706269886) (lf 107761669537806) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 882787998927192086) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 963869282075697204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 918833291304992820) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 936849887965347896) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3342697) (lf 134155988795496) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 6715326490739862650896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 7379517380278345973806) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458493610) (lf 114358336749576) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 1143993478645571600) (lf 7969930296323065118788) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 6420178589958019465240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531287650886516756) (lf 8265105227498765598796) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16577880279) (lf 118756651761676) (lf 16577880279) (lf 16577880279))) (node (node (lf 119307280507029) (lf 107215269986368) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523358271) (lf 900812295054622750) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 891797948303196180) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 6051207677487115059220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 108862791794726) (lf 10134610055)) (node (lf 128104447402149) (lf 1144014371850010678) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 963882481718313036) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 3416479) (lf 1107975676205858852) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 1144006673993547792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449862215) (lf 9371909855430677545006) (lf 7449862215) (lf 7449862215)) (node (lf 15906480301) (lf 7231952413996934955016) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 864774695835664408) (lf 1044943973791891526) (lf 1237015)) (node (lf 12416639157) (lf 1008898685709058072) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881991) (lf 828747552714588168) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896633) (lf 828739301008605196) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269899) (lf 107215270019136) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 7895990176750040891422) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 11007123492) (lf 17114587351) (lf 17114587351)) (node (lf 3522835) (lf 118757188632596) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 738671705970737172) (lf 90119)) (node (lf 156134677839884) (lf 112161730093132) (lf 156134677839884) (lf 156134677839884)) (node (lf 11806492703664705601592) (lf 7379508364282998194206) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010329689) (lf 13154345028) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 13356032135) (lf 3342663) (lf 13288128560) (lf 13356032135)) (node (lf 128105521160357) (lf 963875879145463872) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 1144037461929738336) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 108860242092102) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365067) (lf 3473791) (lf 882795695508586532) (lf 87420906365067)) (node (lf 64325255864341) (lf 900814493138354192) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 8264961099116549947444) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449960495) (lf 7674728314962298044424) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238247673863) (lf 918823944382414872) (lf 9076843033735778336848) (lf 30238247673863)) (node (lf 12416639129) (lf 864785696656195608) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 1044920334828765192) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443580601) (lf 1062926485121531916) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1204363) (lf 3178789) (lf 8707745989688981749780) (lf 1204363)) (node (lf 1351843) (lf 878301994572759086) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 7896107270340352737310) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 891802896575283236) (lf 876645) (lf 876645))) (node (node (lf 110512261111943) (lf 3539285) (lf 135252279214136) (lf 110512261111943)) (node (lf 15772016811) (lf 963882483530252364) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 900819992575541302) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 7969624018563054534664) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 94568939913232) (lf 891820483057057840) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 7527082309176361648144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 9371954894725486215220) (lf 114912724066449) (lf 114912724066449)) (node (lf 15973843152) (lf 1098953084459974664) (lf 15973843152) (lf 15973843152))) (node (node (lf 100615985488019) (lf 783713201077731358) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007679) (lf 7527082313574408159256) (lf 1007679) (lf 1007679)) (node (lf 5973286937) (lf 1044920335097200652) (lf 5973286937) (lf 5973286937)) (node (lf 15839494332) (lf 972854493916626956) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 108861718052886) (lf 4630814725)) (node (lf 125905692565637) (lf 878301994975412276) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 139649520828542) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 91269868027942) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3473761) (lf 13288603718) (lf 1138699)) (node (lf 61026049777679) (lf 6641512492847125954576) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1144026467081896012) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 666607520231620616) (lf 15638241449) (lf 15638241449))) (node (node (lf 936828446616682632) (lf 900799095143686160) (lf 8560172056890246201400) (lf 936828446616682632)) (node (lf 101717107957911) (lf 7896107262643771342864) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973368901) (lf 8265042170506912530496) (lf 5973368901) (lf 5973368901)) (node (lf 16443662517) (lf 82472767504396) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346057) (lf 963877533244899358) (lf 48929945346057) (lf 48929945346057)) (node (lf 499765) (lf 9371846792941266337816) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 1071941932995690510) (lf 1810643) (lf 1810643)) (node (lf 211114890362944) (lf 130851414065166) (lf 211114890362944) (lf 211114890362944)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 91270471270436) (lf 4764803079)) (node (lf 127005875314855) (lf 1144013269854871604) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 963870387090407478) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 936856485035114564) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3285391) (lf 135255903092846) (lf 112711552835717)) (node (lf 167129056133136) (lf 8264852992934283558928) (lf 167129056133136) (lf 167129056133136)) (node (lf 8707854109071898132620) (lf 7527136368864564609070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 200118431940684) (lf 135249057988616) (lf 200118431940684) (lf 200118431940684))) (node (node (lf 3556974613) (lf 107213659242520) (lf 972885280242204740) (lf 3556974613)) (node (lf 9076653868811560468630) (lf 7526983234382605828120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 10402881584) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 135249326424076) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280490633) (lf 139649252048963) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341871) (lf 819749700785061918) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 10067337238) (lf 8523620447) (lf 8523620447)) (node (lf 3260681) (lf 7674521155976508391444) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 1044916484390125588) (lf 286739)) (node (lf 1288081174635470870) (lf 117660831809622) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115624304824) (lf 9371756724247253647390) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457315920) (lf 14496522328) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40133852274697) (lf 3375437) (lf 15838576688) (lf 40133852274697)) (node (lf 1044936279962468516) (lf 1144019869408149568) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 900815594529030190) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 1098992668690514000) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 3211649) (lf 972867688056160292) (lf 96217938927759)) (node (lf 93091568025196665124454420) (lf 1144008873016803344) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 7896071253637961613364) (lf 5436448841) (lf 5436448841)) (node (lf 16040943791) (lf 7674737322161552801800) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832446984211) (lf 963853888912908312) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973658265) (lf 1144008873553674264) (lf 101716973658265) (lf 101716973658265)) (node (lf 9076770979996205891734) (lf 698136016963354636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306679992) (lf 8707691942095406694412) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1597587) (lf 3309861) (lf 7674737328758622568468) (lf 1597587)) (node (lf 1351717) (lf 900815593925050414) (lf 1351717) (lf 1351717)) (node (lf 6778626117) (lf 8265060166213724373022) (lf 6778626117) (lf 6778626117)) (node (lf 843811) (lf 1098968479434702884) (lf 843811) (lf 843811))) (node (node (lf 92919001325701) (lf 3473751) (lf 118760409858116) (lf 92919001325701)) (node (lf 846771849111306380) (lf 1144026468625399884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 1144014372453990454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353597059760200) (lf 5534689829625983565832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175837705) (lf 783715955024183312) (lf 107760730013744) (lf 26939175837705)) (node (lf 9002857885867424645268) (lf 7084369458605781860368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 7527172402059630149686) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 8707502790911056789516) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 878300893987373086) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 7084369463003828371480) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 698139315632504846) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747998) (lf 666610818766503950) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 134150485868566) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 900818892459933748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 900815594260594734) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 118757658394672) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3162467) (lf 135253889826896) (lf 11476787339)) (node (lf 131403384971431) (lf 7895891089861657165840) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124497688531386380) (lf 7084360467899201519662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15638012073) (lf 675614719486377992) (lf 15638012073) (lf 15638012073))) (node (node (lf 1204243) (lf 918813493921603600) (lf 8560226100085774745656) (lf 1204243)) (node (lf 100617327796375) (lf 8265060158517142978576) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852466245) (lf 8265105220901695832128) (lf 7852466245) (lf 7852466245)) (node (lf 16443547829) (lf 90169349013516) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846101) (lf 1144001175226966046) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058221) (lf 8265105198911463276568) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 10403086356) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 8560172033800502018062) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 108862657576996) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 878307492667850806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 963875884648546368) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1098986071620747332) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401546) (lf 3211639) (lf 16509829238) (lf 918828891648401546)) (node (lf 3691421747) (lf 810740301567524880) (lf 3691421747) (lf 3691421747)) (node (lf 7449747531) (lf 7527172397661583638574) (lf 7449747531) (lf 7449747531)) (node (lf 15906726093) (lf 747672313524437000) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516071190661) (lf 783709901133471768) (lf 7969930297422576746566) (lf 99516071190661)) (node (lf 35737953558553) (lf 783718704340123672) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151174) (lf 698136016694919176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 7674584201973245181964) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972861642219094152) (lf 98967589650467) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 963864888861179934) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 882790749182656534) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 90169885884436) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 7231952420594004721684) (lf 1138821)) (node (lf 122606218043535) (lf 123158389948512) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953551032) (lf 8264961087021922041886) (lf 12953551032) (lf 12953551032)) (node (lf 123710025179345) (lf 16510050422) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9740205143286557491204) (lf 3408207) (lf 1048624) (lf 9740205143286557491204)) (node (lf 1044936279962452104) (lf 918844288233209928) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035269) (lf 819754099771097140) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 118755846742104) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 734170311808974864) (lf 882796795020214310) (lf 711647915559436422)) (node (lf 134702322573477) (lf 7379481334988652527632) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 7896107282434980642868) (lf 5436416017) (lf 5436416017)) (node (lf 1144045712696983726) (lf 7969930263337716285448) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87421443301523) (lf 1143997876692082712) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526441) (lf 7379481339386699038744) (lf 12953526441) (lf 12953526441)) (node (lf 6510288983) (lf 738675560435449868) (lf 6510288983) (lf 6510288983)) (node (lf 134155989614776) (lf 8707745985290935238668) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 8560262109091584475156) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 963865983540813870) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026932878649893058) (lf 9371954882630858309662) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106994141370981130044981282) (lf 882796796832153638) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3391835) (lf 135253084520516) (lf 110512261177481)) (node (lf 8707709974640019669132) (lf 1144031961552699459) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 614411) (lf 1008911881190768704) (lf 614411) (lf 614411)) (node (lf 197919140266056) (lf 666607514862911496) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 10035389073414974177288) (lf 810727102260609040) (lf 108860241657904) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 8264961079325340647440) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 7896125297933001785398) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 666609713886167052) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 864777994370547742) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 7379562404179991855128) (lf 1564827) (lf 1564827)) (node (lf 15101272217) (lf 747682759824424974) (lf 15101272217) (lf 15101272217)) (node (lf 140204243271902) (lf 91268994875406) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 7305793441184017317910) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 918833285130903604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 1144009974139043886) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 135250333057072) (lf 1876069) (lf 1876069))) (node (node (lf 5167521805) (lf 3211625) (lf 135254426697816) (lf 5167521805)) (node (lf 855780147877691534) (lf 774706006990241808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 8264952088618760306734) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 963877532305375248) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 135802505322663) (lf 9371954874934276915216) (lf 135802505322663) (lf 135802505322663)) (node (lf 1531272257321074708) (lf 8265105225299742343240) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 13798732086116386390070) (lf 107761535320076) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10330573028832560971784) (lf 95668787241006) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592311) (lf 783718704742776862) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 85222083657748) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 8781623034677966864398) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 11006902308) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 963870381587324982) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 963880282695057480) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 936857584546742342) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 3449251) (lf 891802890870849572) (lf 25840603766799)) (node (lf 12282388627) (lf 918826692624613392) (lf 12282388627) (lf 12282388627)) (node (lf 7449698375) (lf 8265060175009817395246) (lf 7449698375) (lf 7449698375)) (node (lf 15906676909) (lf 972852292208689160) (lf 15906676909) (lf 15906676909))) (node (node (lf 810731505810817156) (lf 878300893584719896) (lf 8560262136579375169606) (lf 810731505810817156)) (node (lf 1405158271937314840) (lf 900812294651969560) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 103367511432038389123694614) (lf 738675560167014408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372058511608756486326) (lf 7305658327697637818380) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 972878684850651272) (lf 100067102187574) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325175) (lf 7084333437505344225310) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 1044920335768289302) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 107762072190996) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 7305793440084505690132) (lf 1138823)) (node (lf 999903581552459918) (lf 810743601377476654) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 614467) (lf 7896071241543333707806) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 747687708499165220) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 92918464454791) (lf 3391829) (lf 118759604551736) (lf 92918464454791)) (node (lf 11745468587) (lf 1008916280780783688) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 963869287847215156) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1108016360619688046) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 711647910458277904) (lf 8781623047872106397734) (lf 783713206178758790)) (node (lf 134702591025301) (lf 9371729694952907980816) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 8265060178308352278580) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906709713) (lf 9076770936559321677832) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171548823) (lf 107213659291678) (lf 118208171548823) (lf 118208171548823)) (node (lf 516157) (lf 9371729699350954491928) (lf 516157) (lf 516157)) (node (lf 53332287348761) (lf 882790748511567884) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443613373) (lf 8707754992490189996044) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 972858891963138068) (lf 2483134469)) (node (lf 99517145063557) (lf 1144009973803499566) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878448541828) (lf 109962706878536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 1044926383417786406) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 3539291) (lf 127556637229126) (lf 7379454313395251101828)) (node (lf 61026184060971) (lf 5829855753602429288464) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679437) (lf 1008916279237279816) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 7969660047360073564168) (lf 15638257833) (lf 15638257833))) (node (node (lf 114908697059465) (lf 864770297789153296) (lf 1062968266563715120) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 7896071233846752313360) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 9371909859828724056118) (lf 16309215443) (lf 16309215443)) (node (lf 7852564533) (lf 7674512144379207122956) (lf 7852564533) (lf 7852564533))) (node (node (lf 13745439023113) (lf 918823944785068062) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295240175770) (lf 9371810764144247308312) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 680011) (lf 891797947900542990) (lf 680011) (lf 680011)) (node (lf 1148553160883421374) (lf 108861181181966) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1105927) (lf 3277113) (lf 7674737329858134196246) (lf 1105927)) (node (lf 100617059377319) (lf 963877534721294388) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 1008905283852566580) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 972878684984377400) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 3506539) (lf 135255500439656) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 7084261372214724771856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629901) (lf 7527091332868290822190) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 118756383326216) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1144021517400522768) (lf 8560226106682844512324) (lf 1220629)) (node (lf 9076653869361651925158) (lf 6641539518842936737816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9371909871923351961676) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 127552744914956) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462601) (lf 109964250382408) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 918826693564137502) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 936833944576983060) (lf 1810637) (lf 1810637)) (node (lf 3383707) (lf 6124994653782087483412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 114360350015526) (lf 11208351879)) (node (lf 101716168335497) (lf 1144014369366499382) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 1008918477992099916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 1044943973456347206) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750407) (lf 3359103) (lf 8781478931584518651940) (lf 25840603750407)) (node (lf 1482805) (lf 783720902826508304) (lf 1482805) (lf 1482805)) (node (lf 6375923727) (lf 9371954891426951331886) (lf 6375923727) (lf 6375923727)) (node (lf 15906676941) (lf 7305739390291907379208) (lf 15906676941) (lf 15906676941))) (node (node (lf 17044108140563) (lf 878307490654584856) (lf 1071965571556163654) (lf 17044108140563)) (node (lf 106115288719513) (lf 1144006674530418712) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610110881943) (lf 882790748243132424) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577798361) (lf 891789696731316236) (lf 16577798361) (lf 16577798361))) (node (node (lf 156134677839884) (lf 109962706092067) (lf 156134677839884) (lf 156134677839884)) (node (lf 9371810785588483047582) (lf 8264925058224903012382) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967038111) (lf 11141341222) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 127553281785876) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 828743699055116308) (lf 155655)) (node (lf 1302559) (lf 112163273670732) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601584) (lf 7527082316872943042590) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 70925010329681) (lf 13288824902) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 7305658333200028598407) (lf 3375433) (lf 13959299120) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 963877535526600768) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013063) (lf 810743601981456430) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 972891879123910736) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3506559) (lf 8560181053094384680996) (lf 96216999387275)) (node (lf 64324987297813) (lf 918828891647868944) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407022094) (lf 9371765743541136310324) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735087) (lf 7969876220142187741192) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 918817891968114712) (lf 1098992666878574672) (lf 47832447000599)) (node (lf 106115288703145) (lf 918828892184739864) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571270) (lf 1071941932593037320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443449529) (lf 1107962482066325516) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1335435) (lf 3195173) (lf 8781532965983954173972) (lf 1335435)) (node (lf 1368227) (lf 864786796906020910) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 8265042151815214858270) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 972867689868099620) (lf 827459) (lf 827459))) (node (node (lf 84122371432581) (lf 3359063) (lf 12349079608) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 1008918477656555596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769540) (lf 918834391085056054) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 9076428662987640897544) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 94567664214032) (lf 936856480001851440) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 7896017190651223769104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 7527136373262611120182) (lf 15101206733) (lf 15101206733)) (node (lf 15973810384) (lf 78074720927756) (lf 15973810384) (lf 15973810384))) (node (node (lf 118208171532435) (lf 878297595452440606) (lf 118208171532435) (lf 118208171532435)) (node (lf 11585104751533025017898) (lf 7896017195049270280216) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 53332287234073) (lf 1071941932861472780) (lf 53332287234073) (lf 53332287234073)) (node (lf 134156258083004) (lf 1062926486464200716) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 114359276273686) (lf 9463472261)) (node (lf 125906229436549) (lf 864790088797028387) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 810743601713020974) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 107762541953072) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3490145) (lf 118761215164496) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 7084234350616960499728) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551661581) (lf 1008923975818674262) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908937) (lf 82472499068936) (lf 1908937) (lf 1908937))) (node (node (lf 114358941237388) (lf 900827137522073616) (lf 882806690624864312) (lf 114358941237388)) (node (lf 105015777091751) (lf 8265042144118633463824) (lf 105015777091751) (lf 105015777091751)) (node (lf 7852466259) (lf 7896125303430559924288) (lf 7852466259) (lf 7852466259)) (node (lf 2007269) (lf 675616913140924428) (lf 2007269) (lf 2007269))) (node (node (lf 48932092846103) (lf 1008893184392585246) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559221) (lf 7896125281440327368728) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 1098963530759962638) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 135249460641806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 11006246948) (lf 1543626759)) (node (lf 127004935774343) (lf 1144021519816441908) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 1008906383364194358) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 972885282054144068) (lf 6778560549) (lf 6778560549))) (node (node (lf 774698310208405636) (lf 3482023) (lf 15972958318) (lf 774698310208405636)) (node (lf 1369129474381430800) (lf 9371657637358869921808) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8707854107422429315212) (lf 7896071250339426730030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941739) (lf 9127854088) (lf 1941739) (lf 1941739))) (node (node (lf 3556941829) (lf 94568939978776) (lf 9076843027138708570180) (lf 3556941829)) (node (lf 1515577) (lf 8264852997332330070040) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 114359612170320) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781943) (lf 9396289548) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428007061) (lf 139651064332414) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341855) (lf 864785697058848798) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 738675561106538518) (lf 6510338079) (lf 6510338079)) (node (lf 3293449) (lf 8559964871516177481748) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 1071938082557001748) (lf 548883)) (node (lf 1288081174635470862) (lf 123156845821987) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 106115624304824) (lf 7084369466302363254814) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585337444088922200) (lf 15570526312) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 9739988966106397196292) (lf 3391821) (lf 15972810800) (lf 9739988966106397196292)) (node (lf 1044928033423917192) (lf 1144019866924638272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125705) (lf 963865989312331822) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 1107999867945271376) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 3244417) (lf 8781695104366632828964) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 6641611572038928285712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 8265006135112823734324) (lf 6510223437) (lf 6510223437)) (node (lf 17114718439) (lf 7969885227341442498568) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447049751) (lf 963877532842246168) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622761) (lf 6641611576436974796824) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 698139315498287116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135256306548920) (lf 7305793435686459179020) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7969885233938512265236) (lf 7158066364012550996100)) (node (lf 1315079680977813508) (lf 900815587818102830) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 97926681079912863791333380) (lf 9371864810638310735902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876611) (lf 1107975678689460260) (lf 876611) (lf 876611))) (node (node (lf 110512261111941) (lf 3490135) (lf 127556503011396) (lf 110512261111941)) (node (lf 1062952877763674276) (lf 1008923970718318659) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 900825490133680192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 197919140266084) (lf 81372987424776) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44531361882121) (lf 783705504496336912) (lf 936857579513495600) (lf 44531361882121)) (node (lf 1499191) (lf 7379517363785671557136) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 7896107283534492270646) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 5534689831825006821388) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 819741998096760862) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 7527091320773662916632) (lf 1548443) (lf 1548443)) (node (lf 119311441666201) (lf 698140415144149006) (lf 119311441666201) (lf 119311441666201)) (node (lf 115457138711704186634616894) (lf 82472901722126) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 135249997512726) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 900818886352986164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 918829992770109486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 127553751547952) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3195235) (lf 13959692368) (lf 13624270987)) (node (lf 131403384971407) (lf 8264825971336519286800) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124497688531337228) (lf 7379508373079091216430) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976939) (lf 90169080578056) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 918841536031588368) (lf 936849886153408568) (lf 1543675923)) (node (lf 135801968418983) (lf 9371864802941729341456) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973254165) (lf 9371909865326282195008) (lf 5973254165) (lf 5973254165)) (node (lf 2023543) (lf 91268860657676) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 1144021518340046878) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548469) (lf 9371909843336049639448) (lf 1548469) (lf 1548469)) (node (lf 1826971) (lf 9933119508) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 882783600880680974) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 114360215797796) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 900819985864613942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 1008911880922333248) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 1107993270875504708) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3252619) (lf 7305658340891777351716) (lf 918828891447050372)) (node (lf 12282405043) (lf 819747500822282256) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 7896107279136445759534) (lf 7449747527) (lf 7449747527)) (node (lf 130307900154029) (lf 828737101985349640) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810731505810817156) (lf 783709902542848024) (lf 8560226107782356140102) (lf 810731505810817156)) (node (lf 35737953542169) (lf 810740302104395800) (lf 35737953542169) (lf 35737953542169)) (node (lf 103366625961301253300994070) (lf 698139315229851656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 8707601870102859120652) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 972878684850667668) (lf 98967590559796) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114341567) (lf 1008900885134966814) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 891797948437413910) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 91269397528596) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7969822183543728963604) (lf 1204357)) (node (lf 855771350710796430) (lf 139649520787582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 9371765731446508404766) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 16509788278) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9740205143287027277830) (lf 3440975) (lf 107764488110136) (lf 9740205143287027277830)) (node (lf 1400875) (lf 963880282359513160) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 864790096044884020) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 1071984265065775208) (lf 16577798375) (lf 16577798375))) (node (node (lf 783705509597364358) (lf 684626312694005776) (lf 7674737338654227218470) (lf 783705509597364358)) (node (lf 103916265447589) (lf 7527055287578597376016) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223377) (lf 8265042163909842763828) (lf 6510223377) (lf 6510223377)) (node (lf 16040960233) (lf 8560226073697495678984) (lf 16040960233) (lf 16040960233))) (node (node (lf 118207768879251) (lf 1144021517937393688) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 7527055291976643887128) (lf 12953526425) (lf 12953526425)) (node (lf 5973401673) (lf 747682759690207244) (lf 5973401673) (lf 5973401673)) (node (lf 1040507) (lf 882782501369053196) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 8707836061681529323540) (lf 2483101701)) (node (lf 99517413531813) (lf 1008901980485607470) (lf 99517413531813) (lf 99517413531813)) (node (lf 918844288368394372) (lf 95669055717422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892581) (lf 891803996086911014) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 3440987) (lf 13154385988) (lf 110512261243017)) (node (lf 1062952877763625100) (lf 1144031966183538774) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 1144019870012129344) (lf 15772262603) (lf 15772262603)) (node (lf 197919140249672) (lf 6789068426640514777096) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 10035389090457605750796) (lf 878300893047848976) (lf 972891874627551280) (lf 10035389090457605750796)) (node (lf 65424767508519) (lf 9371765723749927010320) (lf 65424767508519) (lf 65424767508519)) (node (lf 712787) (lf 8265060179407863906358) (lf 712787) (lf 712787)) (node (lf 1108019665060905138) (lf 6789068428839538032652) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551489900678) (lf 878307491057238046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466539) (lf 7527136356769936703512) (lf 1466539) (lf 1466539)) (node (lf 14564270233) (lf 85221681004558) (lf 14564270233) (lf 14564270233)) (node (lf 140204243271870) (lf 9529851918) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 7674728322658879438870) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 918841538447507508) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166964805) (lf 864790095776448564) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 882806692436803640) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167489029) (lf 3228009) (lf 14496563288) (lf 5167489029)) (node (lf 1071961176664260774) (lf 6420178585559972954128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 9371756733043346669614) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 9076689904751377694788) (lf 12013723795)) (node (lf 135802505322647) (lf 756691609017630744) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531287650886631444) (lf 9371909869724328706120) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 13798700558169410289718) (lf 108861046964236) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84122774184073) (lf 107214062026798) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 819747501761806366) (lf 4362592303) (lf 4362592303)) (node (lf 999920077649821850) (lf 828747553519894548) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3482023) (lf 972855593428254734) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11140464678) (lf 11208302727)) (node (lf 101716168335525) (lf 1008906378532118582) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852041) (lf 1008916278968844360) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 972886381565771846) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080514063) (lf 3187075) (lf 972867685371478052) (lf 2080514063)) (node (lf 16308953267) (lf 963862688898400272) (lf 16308953267) (lf 16308953267)) (node (lf 5033746447) (lf 9371864819434403758126) (lf 5033746447) (lf 5033746447)) (node (lf 1941709) (lf 1044909887320358920) (lf 1941709) (lf 1941709))) (node (node (lf 98966046916740) (lf 819738699561877528) (lf 972886379753832518) (lf 98966046916740)) (node (lf 106115288719541) (lf 918826693161484312) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 747682759421771784) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896681) (lf 8707610877302113878028) (lf 16577896681) (lf 16577896681))) (node (node (lf 1302683) (lf 107214598930486) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 7379481342685233922078) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 1071941933532561430) (lf 17114603743) (lf 17114603743)) (node (lf 3408145) (lf 108861583835156) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 7674728321559367811092) (lf 1204359)) (node (lf 8191210140077751713934) (lf 810743594935025710) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 8265006123018195828766) (lf 680003) (lf 680003)) (node (lf 123709958062288) (lf 90170355744804) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110510650499207) (lf 3424597) (lf 127555697705016) (lf 110510650499207)) (node (lf 11611234443) (lf 1144024264971190339) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 1008905284121002036) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 878288798419763216) (lf 972868787567788070) (lf 1187857)) (node (lf 103915996881045) (lf 6715425569931664982032) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 9371864822732938641460) (lf 53331750363153) (lf 53331750363153)) (node (lf 130857723298000) (lf 972852294893371400) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 100615582834823) (lf 94568940027934) (lf 100615582834823) (lf 100615582834823)) (node (lf 499755) (lf 6715425574329711493144) (lf 499755) (lf 499755)) (node (lf 48934106505241) (lf 891797947766325260) (lf 48934106505241) (lf 48934106505241)) (node (lf 16376496348) (lf 891789700623810572) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 1098959681529741332) (lf 4630618117)) (node (lf 125906229469349) (lf 1144009971319988270) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 112161730134092) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 130855172161606) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 756688309945827344) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 1144024268058640456) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257833) (lf 8559955857719852957704) (lf 15638257833) (lf 15638257833))) (node (node (lf 114908697043081) (lf 878307490117713936) (lf 118755846455344) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 8265006115321614434320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 9371954895824997842998) (lf 14430134419) (lf 14430134419)) (node (lf 1675403390463279156) (lf 7969660049559096819724) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 31337759301653) (lf 918821190502998046) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 7527172385566955733016) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 936833944174329870) (lf 1007699) (lf 1007699)) (node (lf 70927023611969) (lf 114358739402766) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 8560181045397803286550) (lf 1006706695)) (node (lf 96218610196615) (lf 1008905279020490804) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 1144013272673927220) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 1071957876786708536) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3195245) (lf 15570305128) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 7379409277394614468624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 8264961095818015064110) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860933196) (lf 127552476479496) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3556941843) (lf 734173610880778264) (lf 9076734940747651481668) (lf 3556941843)) (node (lf 9076653869361651925142) (lf 6715326495137909162008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 9371954907919625748556) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783975) (lf 129751768203276) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307280507017) (lf 112163273637964) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 963862689837924382) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 972862741596012564) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 675621311187435540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 135251071254566) (lf 13355835527)) (node (lf 128105521160359) (lf 900825483422752832) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 1144026466813460556) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1071965573368102982) (lf 1892455) (lf 1892455))) (node (node (lf 3154239495) (lf 3383707) (lf 7305793448880598712356) (lf 3154239495)) (node (lf 31339638579221) (lf 810742500590780432) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449665551) (lf 7084369478396991160372) (lf 7449665551) (lf 7449665551)) (node (lf 15906676909) (lf 7674674271766769500168) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238247673875) (lf 900809545872900120) (lf 8560262142076933308496) (lf 30238247673875)) (node (lf 12953526455) (lf 783720903363379224) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415303) (lf 891797947497889800) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798329) (lf 936825693676109836) (lf 16577798329) (lf 16577798329))) (node (node (lf 19059081228) (lf 109962706837576) (lf 19059081228) (lf 19059081228)) (node (lf 1581121) (lf 9371729702649489375262) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 1269808) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 130851816718356) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p39009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcec95e48db90ca236c3574f6d806e00cc7b64881a5762202347c68f0ad6110a967d2a500ca2364966c095259722fc3f3436383be01d405f436186c20ec41b152c9808e04e494b524b8442492a95ec22325794b1e111833704b6499c35a52c58f721c52477c223057e096408188350feb23bc3fa52c38b02113a960c017002606ba95fc01303614af6343806d04b511262118448a577239440052b985121294060432d80fe1132194c32d07560ca28efc08523bd4ade0ce85fd0b154ad62bf8448a567170c958c3f50f7106de0db8ff3039642720dbc1c9039e3fea0d9c1b7003e06ca914c76324514abe1ec85e724614ab69568ffb213a06fc82452ada55a3fcc0e38fd8a55b07340e09042a557054c0b752a98a5a16cc30f52a787521eea952c6850d654a8e33d8250a543032c073421d875e0ea42fc821c84eb0fcc1fb8274a53f0fc41ad529d90ca236a119c221007a08ca94dc6430c921c5439152998196044a94bc0cb01d546e60fb91b90bad4a5611392938d4a09d2948c117053e032c15a4621872a030a30fc6210b86187a431c3a710e6218a947c3411206215e47a8856a51b0e54205528b819603a2944c1fb01d123a647c88e8a50f032c08a528584520a7c0175283866e096a940c0210ca549fe20d8071088549f61d783bb055949ee11386a10ca549e612d9277919a1f7a93ac1590af2150a939c27d0d4201dc138527180e6051a753c13102663a9a937c093104f209c936c8f90fc149ae46b884391de210a934c6b104b2499e46688d2907f23dc41f526590fa23dc3ef5263803e009408a5261853a0b5244fc8f5113d497e210849b24bb013421d47338ca61ccc2eb442f883210ba92dc03d008a3ce292cc8f710f9495e2e485d509c1495600280d8a4a70884119525180ea02ea927c4190cb611ac217524d8fe220a2397c72f0bad492e180865d008208d2924c65b08de1aca42cc371106223dc42c5247853a03340895245a48a04c40918fbea48b3c9c0958f58a487054c0b852418966132a91fc19d0bfa087a078c5ff07f61eea076c0ed002a03c28d3c3f3234d48c6918860ea47b17ec3b987b8a4770f7c0c0820ca4730f8c080820ea46f1b1c2918728a46b0fbc3ac87b8a4671844918c407245f231c464886e843707dc10d522d8bee4872915c5a10c1548761f787baa41315c420ac7d51039104e2ee87a482f31e8c3d2872d0ce2194a0b9c173002e05e218dc225009619e418d8283049d030e20a83a9082503060618013018147be02b8436a3ab1f843e6c0110f9a1f2a848c6d7097511460418450a11f1d643dc85cb0e6d423630887b120ef23f4460480b91ea202a228c4230b0a1a8c22850678cda10d2820c227069209fc139400980ca04b40049084823719741194009825a018400490408117108c9044009801204b408f806300be01747db9077211e0b4c0454009825a04bc0049086811747a43538423023606b42284009884604b4045806300ca017483b82270d4e48342258451240a422c844847f210600248ea854f20ce131c2a68ff1211a42440a980550cea0c841278175243a068c8f7522987ea1eda913c57f089d489634086b4a4470bdc1de485ba41e216a910c8f711a5487e0a981b490bb239442e444b8846112a90ec6a7084604b4045805f00ba3edc169920d240a1144847908b090e1614004906704ee1e4a90dc421044a016401744d98ce6136421a52198906482a90bd2130d65238e47b88e2a42b37142eb5213a41e2352908c67b00b210e243cc8bf10f1483e47c882688971604243844aa41b1224905c699240948262c08487089d20be02a832102e90026340865b0012000435988db04661f4e3e9882e9163239445852078846112a902c4230899480e35382d6a3f3108c8fc5201a3a236da3edc8230c221f6c46551f3875a0b6a40cd1f3103147fe38182daa3fb140c8d0c7d7103d22668d08898a3f709d435086a50f7947e6353844ca3ef089c13a51f582a606ba449c5e30a06184444991f391fe23028f8c29d05b547be84291e920ed47b62118450a3d7108c3538450a3d3089c35382748fe323bc3f851e7879610428eac68123a947961ca839716f9478e47f889291c323bc470490f91de243a8f0c8f910ed477e3538272914f23fc45351dd901e230a3ebc7d711311f763ee88930a0d22be46488ae8fab1f5445551db90f222fc41651d98d9a12c28ebc84d11ea20428eac00b0002196c21791d38d6621dc47c88d4a3a307dc0fd8114a39f0a7416b51cd8792102a8e5c393081547261c49190a38f0d941db82dea38b08a411583bca3870a7415951c187a21c043d351ab87aa46aa8dfc7d70ff204da8dec869101f23ec40751bb846e0f3415651b982b2086a8dbc30b10d2212e47d884aa36b109421385d6a36714dc2b851b185de46be14e83cd077946b60808adea3570bb41a051a9870207ca8d3c1f70336086a8d2c6770875468e41288cd91ee20c208cc119003a046a438c7db10e11f263e488cd0c6946864738904907b2414473883c907723fc41d519f82a600ba8cec1f70439466e433919991fe20628cbc9071043232441048fd91fe23f28cac0d10565464e1d5835ca3230f1c205481591fa23fc43347d98fb220523fbc137101e23ec3fb518f8bc618428c6c3c30401462e2f383d9041910261b683d50811) (ReplayFast.packedGroup 6 0x2dd65ba936398ea060c5ed53618cb623da9afc3a906c94d76026866d08714b5e96b86b4a6b70a0403b80bc91cf196c47352cfa59e3eca9acc38506c11ade46986b58d6e188c35a53578bf20862967d355259e41ba9aac079240d4d4e03c88fea69b17fc10f53459c4a175a8e3c3f1238d499e262842ea203499c98550ffa202441c23590fea65b01a499653258d0e0962985c65b0d614bd634f844ea327464c20652db898a493a96ac7950e5a1e4a967c4f120d9440622f8455220149a63398438a48317e48ce51fb8d4209c28d5c65b25492446353844e91ff1a642274159a36a056247dc073240923be03488ee91f3119c96748f78d0e49a247ac6570d61239e343934491cb01c496d48dd844e47ea468c421269923262319324918f017c99648bf80c64b8a314c06d0c5122f621092d4917701c497a468f88361a3a45cc0712615046e110811a916f143c9204231844208c2117c221045d08d6110823490e70da48d5425584460952221c41b08850966111825884af088c12b47b38f2e1eca3d7c7970f5d1eb63cb87ac8f631e5c3d8415190e60542411c8731045205e43988168fd723243f548a39192231a432c8c91145211e43288468fd321943f447d1917e1f42441c8bf1105200e45f88028193239c064489191ce2242445c8e711151fe647387f8909b23d442647cf91f61f3a1d3c8fb074d223e47d888e8ff723fc3fd485391fe214a45ac8e512211fbe47c87ee8f8f23dc3e346d191ba1b4231ac8d10c69170645e85c0916722dc2e04861917217023fdc8b30b811fae45d85c08f9f22d42e043a790c20e9a0a8c7fb02a103263f580c880231f3c00847c78f8e00423e8c7d100214d4634f8448a57307a495c52e780e24b9a196c423065909d61138274a5470894951534f8cc208ca93ac42724e94a9e2fb92a6a4b7010492d523f83ee48fa848c425212148e62f89238a3df10848f751cd87d64732225c0830895136621084d8a0cf1084833408b8106022a0adc1f902b50a9e11482a684e3089c138426f844e09ba25dc425097509461128250849f0894127424b844a092a126c225049909b6113826c886f108421b443d884210f2227c423089d0bee11582fa8a87109c2a14249844a092210cc1f70431087e0fb821e842f07dc10b4439884210e221ac421086916163518584a0830204820523d87ea48f28f4c08523d148462109210a38317748e0534d89aa10e29a5c3b707660d72978c02f0c8a09c2475c195005d0ade352872d0ee9096e34382232686096a158c2b1075a0ada3e5c48524091d5e03c91ec8c67235446988f911ee1f2c47580110c661d5a939c07924431a7c90251b18d064d0c95e48318d0a20c491092a485a319cc97842cd87e246c2139c27d00ee089c93986a1059a0b44139534985fa05d243ec8c30c1920c6111841b106221f412d8443065e15740da44b989721392139c27306870d0c1de526984460b049345347836a4bbe01281168d5b1964356508d8bca4232402d2ef100922ae2e088ab0ae14d1604c9343a4ce1aca9a0c015022d220619c8880a67f089c1a586a504dd4bb611392eca56b1a8c95a533d9186227647d889ca66746f420152c788364cca397c687258d056639785d702b2150a99dc08523d505560aa85d6a673088c12d52fd84461a1c97e53378242024a949c081044e0d6494951df844e477a99ac03503960252999c56508854976111925ca66315b4997c5c1115722ac47a88b6a3bf0d248ef532d8d0e4b8a995c65b26531a043585327825a024a992c65925494bb635292eca53b1fa494e86b0a6474a743f4531383c64c4a990d277011d1f9e3f382e5117e2112961c69908a64812479c0832585161621180830b0a113a467c699089b108c03c844c801b1a24367875711da23cc47c8865119e201431a800d0325237e47c88dea63f19b492f47f391ee1fca98ec83f05c94c6e08e931985720b9298bc02502390b9e11182e6a62b0794989c049017d4b9633692e4a62317dc30e485f91fe217c1d34801900223943f2530f87de1042971c22325c54c3620d87e90fce219445f8885106e110c0c392e6a5b7159420d869325b64c2e19a92e6a613108c34c849108994c1e11391dea60b1da41b0530383ae02fa980c7690b1910ee210843aa5b74b6c22142e784b20b9c41fc83f10611ff647b87fca5ff0ce43ab46298c52188c97ec33504b54bc6210805325e102661118098a5f70c740b952c38d32108c24692c2a5f31914323802ea5ef0ae408b52f588360cec34792e725b74b6c44152f3884619a4029848325e3136c21c522788461a5c246922686ab1d64329434f869e0d541de52ef90ca23ca941c22704e51c263d5870881331a449414097812e000404c52ed869609ca90fc1d9243d4b9621092e4a5d7203c40d526d854a0ef243bd26d10ed4ba634c8423091a1132972c05725c94b9e111869304b5410634d9040a5cb126421d52798446070c19a9279012d4b8e15f8258a5c30ae408e52df809e490a96ec8d30d61236e1fd85ff043520e646d8838a34b004c01191a4a5b722fc41b52d98b9a137a2bec6490e2915e62be85790bad4b5e92c88d2a4bb0b0412c458f8846121492e458d8b1a172c2c751f9810a47e296ac72d0cee194a440c41900de11642b5868f1102064a969c67724bd4b4621091a4a57b)) (q (ReplayFast.packedGroup 6 0x535e33a824aa9ab1d8c3dc54d3878e41c2a68c6f70825533e1e5930ea99b1c4c91454cb81620e64a64c6c90529133625984cca98f16d430f54c58bee530e298861ca98309a494f46eb8dea1bac32954bf87b61ebaa2cc52928b152f621f8586a973037ca5c54a987a252a2a5dc5b5293152e606d802ea96f1f5c28254b58b9a1392a59c673087552c6071814aa95f12cc26454ad8bee186aa55c857103952a62ed9490a94f478c28254a58e260fe416b94a380fa0b6aa50c8fd0f61229640b88a4a93f0fbc2fb840f0ef61ee2a4ec3c9261d526e1e49470a93314c430f54978bb651caa4ac4b30a09524e1cb80c2a9231be43d2545d85065172a47c6fb01c60aca8d0d1a10a0952362fc91a6a9170fa41bf840ea9130f2ca38546787ee519aa43c6a3089152162f784b328fd520e38387b0842317c40c7844123fa0842a40c161040151fe3d888990a0951f61d982aea8f71b7426454798716030aa3bc4b30bde14dc997946ea8eb1d243d147eb8fd6241aa39c5f50b56186aa38c3eb082151be2f784410ea6165ca36c5370ad951ae3a987aea8d3517c265420582d20812a33c10d248151961c980c2a8c7517c1025461821a0b6aa2fc8911025517602580be915f22bc483545b8d461132a2cc4bb0bad20264078808a8af0d2410d519187d20ddc8c8545586fe030aa29c17b0e9e0d7aa28c25d05a9513e3eb8502a89b020c903507187d241c2932c06308ca1a4c04a92650885512e3338232a8932b0c0808abca88f19bc025824ca6a712449a9485ba7920c0c42d544580be049c047544383924eb44138096a5b74b6c3f0519f80f6467aa20c133012d50fe3498258a87b226c2ac543b846604b49375439a596025aa1bc07d22154c5e03d9317037150d601b812d24de5002a19c0950012025aa18c687259d50be04992cb11b24a92a16c401018631a2a15c5f70f7150a603f9220896b018c11180390f9a12d428287d710c1509e33d849311a1440603e9100a84b1a1c35952498d0e4922a11c103284306243e6541f8fc25076907811aa8370144126541988f21ad2a0bc301045d4fae33d93eaa82b1994183808f2827209c11a53d580aa4f52829c66720a5504613d824ea81f1cc417d437588020dd2a06c67b00b24e22a05c0550cf20c8412754098bc214dc9985407915215b2a02c053086d500e240843a8b07160c8f654018cba08ca9ffc67b00b210f29fed367012d4fee9b38092a7f31a14233803727ef19742bd53f58db20a9a9f9c03901294d9e9659366a42f1974340921704654ca632e9328a66f00cc02f9336a7e3054c18c8174a7df09dc8ef53ed8b02120448853eb80b210ea2bdd29d012515de2bd85770bad4fa696588d924494f9e0e78096a7cb11fc46853e38cb64f629f0c66724a54f7e336849511a14f7602c938aa7b7015c96848d180a623429ecc42f0a6e4f5e266889110c14e2e13d938aa4bb1a3492e53d5850a19bc9e9c319049d4f460429218a79f1a3445f53c986064f229e6c08324154f2e333842ea77b1a649de53c18d1a00cc09093c0a793199411a52678cce499a9e3c4b70db54f16177835e90b7216c1b853c38d1a018c09493c1858a4efe049927704b14ef6244832ca77702049c553b9890610e29dbc6a704e14ed69a080baa767117c358525183be49429d8c4c518e5474e8e9842ea75f01cc09c80cb23f54eb6021830104694eae036833526714ea62c09354a74f227c45953a58cf2093a909d2130d694e8e9be88d4a7430bbc1f8835ea4d70b9493586b4a73f170c2c5539d879a470a9cdc0e309c5065e0cb815aa7330afc626539780ea077405f5395850e012c03b938aa72719bc12653918d4e1f2a9c7c68726e54e362b2845d08854e2e34d866f27134a0c138824f059a09329c3c67b049d05f60be87c6a70b2d14564818315bd4e0e33d824ca70301d40ee80b88493012c124537f8cba485a9bed20f04694dee90788d50d5d4de6026849d01794dde1b381eea6eb0d9c1b0833518c94dce02293498cba4bf635888d525b7483c92952cf8cba1aca829c045269208d2274c68720a5138e27185c709d14b1e46691fb25ce009496d51fb8d2601c446692f704b146c637d8722a2170b4c883c6a123ed440616991faa1ef0fcc1af50f591aa4784288924e8323053c0df8190a1e7196c88050f180de4b1a877c7410ca541c61be840a91cf239c7d9506d8c1e40163e788c2984b0a9432948e7984a41b4473807723d5239e7d98c2520de239c877807921e1239e9679107259e239c22990f7091e43d2473c8e7259e114c87a8079090a164c83890f32009239e967845320de43d403c848511cd43de87b86b72215441e248906ca1eb43d435b9106a223130c927510f8bb61e7a881c80f231944068e98d2e868b0d140da50fd80da4bf287dc7fb101943e634f91ec91cf01a4279910f23da1a8c34f91112206239c87e50f38d6e43dc879865b236243ec3bd854d21f1414e880932ca00b1adc87b900521e51ade35b932ca00b1a1c034865b2492153c12d88d3065e23349969053243e40129b8c8d50d694dbe1fd936d8bfe4672878c4f323da1a7c878536b91a64a929b4c6d311794d9e46c86b48d6f233435b510f89e647b434f910ea5b70cbc0da4d2f807e4b6a612c4f120dd30466088c25030234ba608c187030630429b2c1870885) (q (ReplayFast.packedGroup 6 0x4b2cab28d2f286656140dd95a71be13886995930b0cfe1a0c7108e9ca7d34dc49b393e8aacb07e40fd8225243600bc02a8ddd1a5e3762a9ec1f903f6379c6f8921b1a5e37b29f4c03328664cdc04981bb00c60184ad38de92ada36ba6d1c033280250d4414882d00be018442192cb05ca50cc15c81bb2b4e55546d74d8fa6e2368c9f48d8f1b2a00dc9b3953d012606ec03095ae9b1f4fa421181f903f6089433a921b005e367401880551b1e5594a9e9585037656bead38d90aacb4b2c46c855126564c2c6d48da70d061a1c3698dab1b2e1cb493d53e983f207ec6cf95610d0a019490d8d9d007215ea9b8c133025a3682646cd731bfe32349b8812d1b254dc6aa787190baa173c2e485d326e255849f49345242e39fa9f4c03300ca4fe404993e91c5555866ca8d9f27f301949fc5371aa9e1c640fc81fb24364dc46ce8da71b3e00e499580652ac14dc60fd81f9243655947358e7f0d0a4dc2ab2c1fb03f2486c3408e0326e300cc98588d925964bee04980651c0d323618e86ab1c16553c38c8dff090e07dc1dd83b503f6481497c86a705ae0474aab8c4d051e08e464652ab82964742909cd7f1b0e13bc6c051df80e223da710c57f23d937e6219802e863b07e40fd831d1c4235ac6be921b1bf235d2710cdff1c42367435a812d0066235446c920f25965004a1980931c46073c0e2806500c6395c6f68e6127de38d2710cdff03f207ec90d8e211b2a197401b86b511aa236490792cb046a54f417e81bb038a072c6c88d8f00ae4aaa710cdf9025a07ec0fc921b26ce00cc0fc81f72866024c0dd81cf038a018c7108de72aca38726fcd2132801362604b94330266368218ec31d1bfd0d2e0328442863b4d9c1a59371007210a42a7854d1c020c740969433012606ec6c480631c824bec6e94d89863a04b40498065286607140dd81f903f6089c6c482771bf2376c02d95b09bf307dc6fc431d9b1e36a418e81730376076404a80611b2136260fb812d2866024c0dd81c500ca36246fcd1f502e60c746fc4d899bb6477c6e54d7b83f201540b8434ba6e235ac6bd8d890cfe1a0434186871b0e362c6bb834b23ee50dc15c8d6d024649aa6c4c65b03f21acc2a788d51ade483c2a6944b1b1235d418e805502ed4dc632d81f926e21acc2a788d511b2483c96595af1ad635bca25854d1aea362402a832102ed4dc69b886870d0a07e40fd920f0a9e1ad446c92cb2b5e35ac6bf8d771ade512c1138d7500aa56c6211802eab5f00e40e794332a7956b6369927aab57108421184acab5319ccacf55a783f207dc2c081b0ab4b196c32e8e4700b2387aad1c2410559568633984932b3f134c21c559d88d643caacdc0652b33073c04a52f983f207ec97c55979b6e13fc728559589fe36daac7d58f1c91564e38e954eab2339242778e4aab1f392c2788db6900320040c9558d904e023aab9d573269d562e09884c5160d562658280d51971561e2439220ab0b01840de808eaab70ebc1dc8c3f02d2556c64d838d0645560e063812301b156068d1934eaaff381c22c8e0eaafb30fcabdc0a9160e04c4704557988a61ad2abbc06503f607dc08e82d31b2e1a4caa6542f80ca195c233942eaaeb39a471a80630d0e5532ab9c82d259650caab8d5711cea11dc73b557188c21194743556f885e21dc049556d83f607dcab5c2d3023955a69078840a5830d24960556783f207dc0dd81c9037a38846f39565869206baab1c5e72a2555869918092aa8707ec0fb9542aabf0b0c09182e4aabb047490a555b82c62e1aaacc69b04e1555eaab82c3057e38faaabc5d50b9e17242e98db505824852aaac1fb03ee0472aa9ce35057e36eaaa8c0b50d9612aaaa7c3af0b921e92aa6c1fb03ee04748e882b9023e4efaaa5d277012555261ec8404940b07e40fd8a05140e00baaa3c1f903f65514aa3954b005e281caa48a02aa9728144ff95498a1a3822aa3c1f903f655240178a0713a602d4aa38928aa9328144e880b5124a551e28880d51b41551609e91d0aa8704f4089554180ca1a142bdc65b0af554fe2978a0293d707e40fd89eb13d200baa9ec1fb03ee025ca22811f022a3632a9dc183041554e63538085281954de12e8381052554d63889204aa670e6436481f100aa0a52a98c6e90de6194aa97c5fd0ed206b42c5486b90ae21aaa96c229044e0b520d5c1a7035600baa95c5e50f2e1f3aa94c32129fd549e15182daaa4b1bc437386528e8b1d143a68652aa470fcc2fe81ad043554862f085e51a9d547e1f9819b042d54762fe819d0431546e28195198fae22b2a8bc5fd033a086aa8ac3f30352085a273c6f709cd544e10795119032183aa87c5e50bce30828b7d15d1e2e116c8b7550d88da11ac790550ba2c23c2c23c9168aa13097416c550781a203cc0a346d58daa12eaa82c5370b32155aa81c89f0ab55406058814aa9ff19e412844bf8b7a12fc2aa54fd87f20b763b085fb0f710b6616e83b305b153ee37b84dea9f314dc3fd54f784ba0d82a78c71329e153d612e934b05ad53ce2fb94f187f21eeaa77c5db262153b61f791c8a9d7176c3d254e98d4a09ba0adc53f02b5527e1e585db293e1e8aa73c049017941c61e59070a9cb0e5c20754e387961e92a70c5c50b15537e1f385f30f6153761f7840ea9b70fac8e451f5869202048fa51ff81e647faa6cc38b081d) (ReplayFast.packedGroup 6 0x5f4ae18d852a9e17541dd81f90b9e0ed42e485d303f607dc210921b0e2e4c6c3f393451cfe37e42798841108a36f490792cb023a08bc6c482d7044e00bc0b080571bb51f9e2ea85cf0b92174c0fd81f700ca13bc2789215023a024c15c87e6a6374c6c6cf4d8783f207ec6b6921b1af900160028d7fab8635fc12084ef1b0d09066ff954f02fa3db4ae187171b090016aa78dff02fa3db4ae18d850baa07e42e785c90ba607ec9b8824108c211b4ab88d9f1cc24b9490d8ddb268a00146fc87171cfd37e60fd81f72abe0b949708dbc800b00cc42088450fde483c96580d9045e00140b0808e848337fc7b6817d2b8636141208df91b3d4c6e2778da6a21713c4abb8d8c9bf3553c219c4ef2b6d09066ff817d1eda570c6c2954f00660904a948433140b398438b95c888673db46ff8241075e0eec11682ad1bf24dc4ae18433160e28140a280572ab6442c6ed443388420ebc1dd822d055a37fc7b6937103f207ec219802f02962492219c3af077608b41568dff00663db49b895c300ae10cc58281452216376c0b18169012e209c117510b806607ec0fb806509de50ec04986230fc2483c117811d2a9a05a46e98de304ba442a6fcc1f903f6274461f89d3187a37e492b42419bfe3db40be95c31b0a553c2ea85cf0b92174c120934509de5712120c0331bfe3db49b8954f02fa570c6c285d503f217240fd921b09c24c6c120827b1c6e018c04987e10fbe1fbc466958324ba5572120c1fb03f2089461f89df005e015412095c71bb5572e73595cb1b754c6e0328f6d03f607e490d80331bfe4dc40be95c31b0a553c04984ef0fc21f8c3f788432b064c6caaec27b2ab94c6e2ea8f6d0b9213846ff81fb03ee2bd498d8144ab97440471a555d8e2e17541dd85cf076a17242e981fb03ee0b5caae55c989de39aaae3c16918b5571638b8e2a9cbf38ac72f93d51bc536166d28d851d1239ec9b8806508c200cc0fd81f701261f8c42184f12636370aae1c17d2b76383aa94c46d2a5157063a08736ab7f089cadc55bdab7a399c2368e86ab7b11c423b8e64ab771b1c9054ddf9cae073c7334dd79bbe073c6eb55b98cd20ee42e986d30ca61e143bf8736ab6f1c5c6d355b5812649dc92e55b38e2e553aad8c0571bb956be6ee81c91cb555d671c846d1c694c86031932124b955a6745846d1cd54ad601992b51c7238d470e9529a896476c93352b58066018c04987e10fbe483c466925d1c56512c735524d82822baa7b6c17d2b26383a0f3c1f900aa0c640f3816e9b1f124c21a4d8b9c7e38dc27f8db49b070b5caaa4d7d806600e46ce4d778cce50ea6bad24d01b135b601b80331b2935ae02a9528947715741a5444b8b2a25520bed54f08961c640be431d88a6488418e847b08e6119c6c7431d9afe11646be417daa9e112c18e84531bfe07e40fd8d6f0ce6486c0be8d6b1aea360401e940108be20a46bf87f1285235b4ac184bd086905f61d783bb03f607e418e8d6f24360ab422584531bfe07dc23d847908ce4dc47438da11eda41bc73a8221280250a497a8825105a05146df85812596249c56a80c700be37c40be944488970c740fc81fb089628ec90d8d6f9ade11cc23c8e649adf36042358d7c9477112c18e8dff03f607dc51d8d6b1b0e35d46c09401026220a4421955f05ca35b415c814b022528ee0fc81fb08f611cc23c846726e239947438da11eda3a2c8378e7508425004414882d10864b2c17282c11c72089c9f6802f1be2015cac28ddc88970c742298dff2a9e112c51d847308ce35bc6b88d9c9adf18cc70992031ae2388c6b78dba9ae319cc26984349adf5004ab4955e8c6717542e785c90ba64d143198e7e9477112c6b58d871aea18ce340865d26f65002225c31d08a607e40fd921b147635ac6c38d7d0d0211642378d7f1b06480c6b681fb03f20894211802f00aa35bc063921b1afa00fc32d8419256a112c90392051b1635c42ae86a700ce053c6bb86af067618ca51dc1fb03f2486c11284531bfe0eec2e783b508f611cc2338e671b3a39ac7308033025a108c01780551bb2480c16d8dbb018e017c16187bb1ce2108c95a844b1cde37b43d59585029e28fc51d91d4a4070eec1da81fb03ee0474901832caad713fc6dd55659b8a378c6fb88c7029e06f471f8193065e47daaa0ce932656399a710c05f00c237040458dae9b4723344634d8f9cce561c7304c8dab4e37b218ecdff1ae60c74aa781fb03ee32349b88d8f0066368c71095410d0a01949fc906f09de13c47158db32a9a04741698e1caa831aac2ea85cf0b92174c9a29435242e018c02f80611cfe38dc6de8def2202442ca9ec34905294fa673093f91c45388601993710d5617540fc85c903f607dc90d84e1095638847308e6509de13c47358dbb2ad655d2710c0331c42550473a4e21844a00cc0fc81fb1a5e1314879887b152a31cc34287e9005e08f4a1980551a2605846ed4da39ae6553c6ff831d191a363c01981f903f6108c6d18e871c42389c112921b005e399c02a8d2f1bbe21ec0b187e928653886a1a921700c6017c7498e3b2ada37026d1d54f1bfe0c746b98c8d1b1e4dc46d18dfb191a553c6ff8d73063a363c9f493711b46108c0fc81fb044a486c01780551c4239ac6ec92250066235446c91e1259650ccac281bb2b4e54f2710c4230066388446a88d923c2)))) (q (q (ReplayFast.packedGroup 6 0xa0c6fe840b1c0201c449f836d04b535ee022866725c2512a4f5d5451b6120fe055954f075e0eec002883f00960ab438c892302fa37fc1da8d931c2635ec16d82d724060a0474689ea9af7550c6d8812305863a3a4f5ce0f1b2637ec90b8e12925b27ac496845908de39da4f5ce611cd2118c733492d9af639ea41fd54f01561c740fd81f913d600bcaa780050156248c0be8dff075e0ed441f8719125a09f420687cb13f537e671584ff1b6524b61dd83b5125920fe6c981fb03f227ac01784232a9e0014055892302fa37fc1dd83af076a0ab413c8df9107e398438c82d71cd6550cab54df98e32108c73d83bb076a0b5c74b954309fe370a41fc42307760ed438c82d72a86555c51884591c6e36f473f932d107e557a4f5d54f000a02ac6ff83bb075e0ed41128227055a1c64496c2d72a86555c4f549238ce6013424b959e82fb0eec1d7817d044a0ab44e8417d875e0eec002892300960ab4024892d02fa02ac6ff8df91b26380c6e694011052210c2a78e0b094230f4abf92212406384caaf8db09bf3012c6fd492383f207ec017842302fa02ac6fc89230a5e2774746d57f1c0537e60558005023e02f40fb899d0a46277caa280d501ee36326bdc4571d2124b6707817dab2602aeaa7817d125a02ac38b8e888157001405582271d1a24b47328da102fa37fc0fc81fb1bf244046df81232636012c01784231cea116449189dd016625940b18d7b1bb94c6e4968da11bfe02ac0be8df9220236fc09186a104e20ae483782e5a80220a442182e49bf3001405582271d1a24b4732865b1b4217542e484e11bfe0eec0fc83af03f609f413c82ad20de08cc90788d51bf200bc2118e75235711648d54df9a0de396c1d783b9009202a46ee83232af60c0406a8afe925b17542e480050156089c74684e11bfe0eec0fc83af077207ec6c98131125a0a0413e8279055a37e4211802f009202a405780ad06462c1498d846b1bb22b040b08afea637562c7344df99bf239a47148e7b098a00fc333925308aa4b868ed842e9bf317542e785c90ba64aac6fc8d2f21e621ec34287d328024d126fcce611c461a146c4d37f280124b600280ab044e3a344968d891bf24aae22f846b1cc137e66c480ab02fa1c0c00282271d1a094c6fc8e6109e2572a6fcc1fb03f202ac1138df9005e37fc0be91011b2604c42ea85c9000a3a3427084c5028e253a6fccdff000a364c09883bb075e012c1568df89b1337fc0558005044e05f435082711b2604c41dd81f9075e07ec211802f00960ab46c48df99bf230f26c4c4532a6924b6aa780ab0baa172400282271d1a13840be8717220237fc6c983bb03f20ebc0fd8e69098a24b4211802f00960ab4abe492d9b8613c473d417d82fa1c9a47dc38503461da41af417d87760ed4055869b000a0a0413882db02fa21067048e070fcf13bc70947cb9c321004700417d892223ea055c0ab1b0602ac420800502fa381c120c485285105f66ff80051c121f9c1d783bb055a2104ad985d50b9213841208d931c06383c2358d88815721041d783bb0fce0ab470480051bfe553c49680ab2aae1c5c7b6803d22165004414882d0fe221e40be8d2f2aa505f60988673009a3a34492817d016a10e425e95831b7a013497c87caa217370c15f8e3c9edb387415f8db281570ed41dd82d5075e1f9c15689e91c1237fc4968131076a0eec16a8841000a07e40fd8241015600ba747cafd015230da746c1f903f61084026802e925b0ed41dd82d5108238240028dff1b3e365c6c6812b057e108c0fc81fb01564be4017920513aa02d449640ab8baa172402684e101562c5c575850d015e2c52055c0ab015231342868c4e908321047048d8789e236c26c2c4f11b65210642083af07761f9c1568e09000a37fcaa785d50b9236146c195b31b0e13846c4845f08aa39a26c4c1311b1237e458280a92762380a6fcc0af01562ba26c4c13103f207ec6c4802e9b0f04c40fc81fb009a00bc6c38d8993fe05f405a89249b0f114ca594d8387760ed46c14d85887e365c6ca8d851b4a1c5c98d4d858d2601c40fd81f708be50c446988cd25c209626bbd41d11a9210642083af07761f9c15685d50b921084270801b2a8e0012420c3bb2a9e17542e4842109c238246ff83b505aa21046bb95570e2e361471e8e350d0a117c8794d858d260afc6dd845521e6370a6bbca33098a28162788dba908313c46c647e79c1207ec0fc921b0baa17242708225000a012c01782411bfe364c0fd81f9044a012c017921b1c0604c42628455129e2a5405a89de8483108c703417d83f207ec4e889d3005d00161dd83b503f607dc7b695c3000a39d41208e8b02fa0b5c08e84ff1b7d05f67b680051b02570c73a80651b0e37fc9b88da102fa36141dd81f9075e07ec11387e7055a41bc502827f1cb63624420802f0842399422d8d7690830194420805708b639926c4ce5b1bba56bc6bfd58d282d281673a822703f2173c2e981fb13a600bc502904125da16446f88e8f0ad63102502d06f1cea01941d783b91cb62104ab887831d1a0c94422c30318712106049943b0fc2199c9078e65282e56c23f3cdff1eda05f4ae18d850d3609041dd83b504f609c495582da800b35fc6c380051bfe05f47b695c31b0a553c28687e7140a13146cf910b26351f9e0028d7f1b0e14346ff8f6d26e2) (q (ReplayFast.packedGroup 6 0xcc04987df119a0014081807d00ba383c9928dfc9b2b0014081807d0312008401180891c22194c33986750dea12ac319828f1879361670887190d3a361473d8d9f1c6e37bc73a8e83006611e4aa592bc9b0b38446b680331b0a395471e8df511763a6a6c2c46727f535b66d28d911b2e36ac23388ba9a5f040c7088719011207dcab0418b9cf6367c73a803308f24fea081c1890206062c73d8dbd1b3e38443f99367266d27668d68af304be2c523f9c4791cea114c23995ed1cc1062e0c58e110fe600cc6c684ff09e2369c38c8da08fe70014233805d01564fea347c65b085d099e34988be8317370caf18e1082070624002805d015638441dd83b503ee49f46b6863301261f843ef920f24b21a3c20d826705720b54134808104be040c7278e291b4a370c6fa82212876031c3e6862317a6062c2214103883602ac002805d1ada024c3ef87f324b21a142218d2f1b6636546f380c70206062c0c789d90f8d34be05593f88d1f39ec08d8e2484cf34bc05582670d1e4fe46fc468f9c221c649fc8d8520dd099e0028089051e099c04080ab00ba35b470881890c66024c3ef92590fc2483c0108e4f1c5236946e18df5289650ec27f868f1cd2199474b8e9b26d23a62319c005002618cc744c4671cab39542308e888c6739ec6cf84791cea1c643194d2fa4fa06240028013011238440fb95e71a5e39546de9217186d3956233846508b63a44ad08e689a5f02ac0c48d2f0baa173c04485c90ba64934af08e5324fa001402e80ab03ee4c6ca1a92171b85394eacb8e489a5f0224af442c58e3238420c4c0050112021403f8189051e579c0448005010a062414783b500fe0eec16a805d0026384438c8da3058a38f470e8e311b2e34bc71a4da388fe56a2162c00500ba0b147288e971c56369c7358d2f88e650d2162cd6d24fa001402e80ab1a5e20dc96580931b460b1461b4de19c9e11cc7234d2f8d1a497412c88bd858a36da0c4c00500fe0214041805d0156022470895eb052622f438c81e7031239447238e311b6e393c6cc8473278106260c48d2f1b8a370c6da93611b7534be69787df2596233446c8dc7118e4f3c74b4dc79c7a38fc9958e3483cf11fcaf641899c22114caf68d7d1b460624239955b1c6a37b40f388c71bb220dc96595848313368c6be8da51bea38f48858e69018e11c40c44da39b8611cc6dd48bd8112001404295eb05260ed403f83bb05aa020c02e80130156051445e8da31b8e370c23c8dbe9b8f114c0448e111b8e52cc6b74dc79b4a37d471e910b1d1200cc06384770313062474887df03ce56146f04da380fe020c042805d1b4636946fa8dc31c7a442cae44da380ba0214041807f1b9207dc6e3955715ae2c542238b191b4636d46d78dc51b1a060c01993209b4734bc27987df1b4638fa6e4cdbf1be2368471c8d2f0066031c15f95c69b8f008470886d30cea008c34f865300fe020c042805d1ca636d46d78d8d0d0e00cc04987df2596233446c92bd0d62372432c872d1b8d394e0428d2f0fbe23349968dfc9a5f4cdc6c948bd800a01fc0428083004238447188db71c9e36646f58e4b0d0e00cc23c93c3266e39443f087df25961b4c34f91e1119a236469792bd1c8e395445e86ad1ca557ae002807f01560224af78e4f2be20514af59370abe33664002807f1b6e0214718805d01123844af893c12bd63942af8c45308e657b472355ef800a0ed403f83bb010a0b5405580892bd6555c92655ed89a64842af5c00500fe57a670887192bcf05149bf55e59c720afc6df55e389fe13c474b87191d11577638c8e4aa9470144aee52ed87760ed499f94a325d93606aa78d80abc337e49a255df83ae02e2aeec67505560932aa2d5352a8a13fc74555db89ae4a22aecd1d12baf04e400255d583f6001494486fb01cd574e0098047000957463a4832aab9f01cc72595451b6d5736002807300f2563aae5c1cb11f157260199337018e571e0c487deab8b0afc0e18335288a49dc12a4d8f8cee363aae1c05309aa4a22adbc3bb075e07ec07480ed00a20abaad9c13f008e02f2ad8c1f903f6089c042802eab5f199c022926fa4de494a0c4c2230fe6233412c8255020618ac0c487c6ab3f11e434393f6ab274be4902558d89e2381aac5c2bf162d55fe2f9820eaaab01fcaaa557d802604722bdcd6f0af63992abdce4b1d16497471c55779cfe37dc71f80af1d2555c68cd8404aac3052c08c555d8a5e0462aadc47308f6399aaa9cc4d02022f6aaa7d5452a694ede04293b6aa8f13cc6d3554589e6550e2788e7eaa6b17542e785c90ba636fc90a84ef1b7954a66da8e3f09e638e2a0ec59f030637ca9bfc0ab075e0ed42e4937f15f237fc7048e19082218245788e0b0f964ec63c387a2a6ff173c2e4861ca6e307dc56985d50776173c1da85c90ba60b6c57581011b6e36fc90a955709de02146de531baac23692970d32311e9485e0808bd29d1f0b0498e925c9c030cd462449eb89821fea41fc7610b0d05f623288e4815f07142b29264815700146ff8d93024604b46d880731ae500160578005015637fc6c9812313d502beaa780050156248c0be883f016a02bc1dd81f9075e07ec700802f044a0ab44924e018156001441f848b2a9e248c0be80b7016a128c22983bb075e24647018e0f1c0e196c70082ad125138061d783b504f2) (ReplayFast.packedGroup 6 0xc1c34186811cda39bc43c8e6a9ac7004c3f98051009e108c7088d770fc24b2c90788d902364cac9858dd10d0615446b14d778126017c6d84d6982ca08d26b1ce2b1c5e38b443cc6d30e5a19c493d47f383ee047c0998129250e36da3e9c4b500261f4c08f8133025248023e9c103096a013c009856903121f4c049809700c601840dd8dd31bd2569c0e58e3a8fa7040c25a8051009e014c00c856903124b2c46c87d30fe6018cacf47f3a59623642118e111c6a371c6e986d30d3e15449858e410d0619c4721872d0ca51f4e7118e1d0c67196ca1244b58ad2062421181031c2207e40fd95b1096a12f426d87f30fa6358c04987e10fbe47844668879249e388c71a8225118e00bc03f86329ac707e40fd805d00c600bc1128e1c8fa7040c2b484b50fe6062421195b11ac61f4a3f9ce1103f6047c09980e70fe6476c43c4d639c22136c25e87e12596478446c924f286238d225ac189084656c42b481032512047c25a811b105a4b2c3e9c0930d6f018c6fe44b5a512047c70881fb01de0aac21195b11c3e3874031868701261f7c96588cd11b2231c992930b096915a60c484230206022470881fb006200e401b80350ad256c4099822109b603bc1558e1d0d6e49ac25ac63305725552110ce231bb219d4a5182ab04a20c641494189820638440c484b5044200c401c80370fa634be26d8e028fa707ec07782ab1c4619cc21e42219c2207ec69782211ac6047c07495db01ce35dc155887b0fa641ba6b1c2211a5e38446b1806501261f848f08d691aef12f43478d6c9ad3019404987e1241e38440fd80ef0556046c38c906e9ac738440fd8e7509ae576c09d80ef1b7a0aac02f8e251ac3507c04942219a5e04cc11087e125f5088609980d11c2217542e785c90ba607ec8f0920f1ac2380c92784bd01de0aac08d822126893586708867309b610f2697ce110026014c02780511ac634bc25e80e11ac247843478e611ada388c6b2c13327f1358e028804f0026037c6b0920f023637ea6b0cd6103f207dc3f0887f0126025409381bb1c0e1a14221855d23a206c46d681bd1b5d35860fd81f700ca018c02f8e371b7a0b4c0894d2f80a2013c02980d103ee03b408f8d2f0fc2024c04b806500c601840dd8e611bb6389471b8def0cb6510c9608e589a5f4fa48f0865b0442376c71294430aa2153c72c8e810f0e39da110c65b0832019434280930fbe4b2c92c88d9088636643cc879b1ac608843e444b59c2207ec7248065096a15a404987e12596478490788d90fe621e407795a5254921e625e84d709b6392c9278e468fe73844155811b1c3d15a60fd8568896b019470881fb023e12d4018803901d2136c72344b5823e38440fd84b501d2576c07384bd09b6392c1558e47249e387c43d87d38fa6046a25ac6851aca034402980512b4a391c70f811b104a20b492c8879088610bc25985e90a224f8a0c4c1031c22062408f84b51c9239440328d2f00621fca697ce512bb656423f9c6851aca034402980511c8e387c277811b104a20b492c8879088613ec27a93e2896b047c70885d50b9e17242e98127026612d43f992151d16576c00991d08fe71a1470887f31ada4a24018805300a24d2471147f38d0a019406881f700724cac32d88d511a6478492c842f088612f427d84f525124f8c00992871ac112d67088e7f1cea576cae1803100a239847128d772655062608181f903ee06241138d2f0fe639fc34084b5265623649658093012e017403081bb1bde06bc1a48e5903924b7c6ed44b59c2207e40fd8e610842014c01784b500ba4fda3f9c0d11c22019434280930fc21f7c96591e1241e496446c84431b2a35a46d48d9902361fca6ccc5e90d0a196c9d98d99085d36a66b485e90d0a034402980511cd638ac32d93cb2766366625993d89b2b384427f84ef26564fe46ca805300a24fa26cacd6d03f618cc07480ef02763616155906e9adb135c26d8e649a5f089c70881f903f600c401c80370fe612d427f863300fa00bc21093e9055603bc26b84ef1cc912d62ea85cf0b92174c0fd9345096a39823f9c1fb1cd612d4715463383f636ec25a8db28ad300c42b4418b827647420c4c10307760ed416b81891c92394427f818b1b6d15a601c80371c8e387c25ac4db031b0aac077418b83ee564409d81188313062470980631d1d06260818e1103f638dc71f93f91c3a0aac02880ef09ae13bc71c41039c220014055801300ba0624081807d00f6062c31987f3031a365c71b8de91c7e00cc34284ef012638e43ef92cb24b223648788dc72b4238ea0c6c005020601f40c58e11031218cc3f9807b00ba02ac343818d006636646cf8d911ada369c8ef92790cb2366c3bd8da8831b1a1c002807b00ba004c0558e1101261f7c96588cd11b24c940c682c11c9237ac05795911c9a56849858e46831b001402e86870156024c3ef88cd267249643f083bb076a01f416b807b01e6004c0448e1103ee39fc6fb8d692aee106c22185e90ad2063408c814b0a16568425a8e6a8fe7001402e80ab1c9e369471e8e97006656d2319c005002618cc3f98e551cf51fce23387f2831738443698005020601ec03e818900ba004c05587191b0a36540c58d2f05723a24055800500ba0624081807d00f6062c6d58da51b2e35b434293250e5a23346d488d30d5936ae002805d0156))) (q (ReplayFast.packedGroup 6 0xdc6fd8e11020609bc01c81fb055634bc077418d806e00e40fd88411afa388c26b818c84df0194081808b1c2207ec13784b5058a210426b95db027603bc08f82ab1bf256bc34842c5896a09bc21f8dff0206022c16295451c2222fc11380d103f207ec0fb807d250e00bc08f84210fce019404987df24b21f848f08e8b1ace3994837868b2796199c22184b309f64f6245fc27b29450b1603283bb076a07dc16b82c50232047c04987df119a22fa162c43f2a6a553c1628e3893b3281473248c782663652316c023250109be708808b0e2e09ba1b8c0c7284509be46380650156024c3f2885d0fbe23343f08005083637fc0818e11011619a42ea83bb0b9e0ed42e485d313b20b6c646869b0102358c311862d0d16369c90a8df72876031c6fc87cd04f650440a7826f05fa397c19781c306e1358e03280930fbe49642ea85cf0b92174c2218d63242a37dc27885651d16127c7494d6389de13fc6df8daf093e15946e049d980ca02ac04987df24b22334002807d00f627642218d6309de497471c8de9093e159471d4d63800a01f40fb83bb076a0b5c08c807b087e0224abb849f0295276634586931c7d231e03280ab01261f7c46680051bfe022c0448e110e2e3584463843f015600140fb8145191a2764a9a4d619c221c740454c8d887e362caab943e918f01f445fce1324ba37f245ec42f23b6494a420c4952b51040e0818dfe8d2355ac73545698fa60724966882c820738440458103096a1c7442044b581161c5c70842c580c6094c09380930fbe233492e95432af506260c4845b08da39d20c4ce6108c23992081c013000a022c70881030e3a4ba4031869900a2013c02980310032004c00d8e110cd256f40c482c51bba04cc04987df119a497438b8de2858b014cade80630062384416287df119a49742a787171d250b16049933502663a1a110d25d04b21a4474e4189ab7a018c7088dd91c463994733818902664cd499094150fbe39ac73688cd0da6194c3968e6f0d2222fcaa68dba8207022c009920d0116004c002804f00a6088408181330589040e0458013000a01440818dfd0442014c25a8569117a072c04b87e10fca483c42e88c70a9e395a463c013000a014c02888c70a9e388a463c3010fa60dd473848bd9cce389c72e87f38cce510a3e9c667275915ee0b48163158915a62e980130d32006c70885cf04fe4104adf92ed0b1647aa25ac013000a013c6e6431d90f61fa404b42c59cca37742a78e868443004c974418b8f120a2a0c4c1cb0442399a081c0132586022e0448e1107760ed4081818908a60b446f08e0f08ce11e42398d6f2ab635b4730818b002600c40278051063a37647118e6b24060b6c32e8dbb00be049c110808f26421f843ef8e35241e1ff4353891123d208d4045855d065e057c0c98dec844306ec0de8c8c8317108c70881fb2b62576c0778e3502760aac3438dbb1c4622fc01b91a3023506267078103011238440fd8189084612d40c58031007200dc01a95b11ada088407788bd1b09062e25a8189020638440c585690af60b1470884232b62014c38c8e648af7040c0c484b5031615a4211857b2b62014c02780511c8e358c08f812723a236ea2bdc103031212d40c585691c2207e40fd857b243622f48378e8b1c9638e432e87d28af738d42bd80631c8e36ec09387f3012522f633993e48fe7391caab87f28ad338446b681fb00260174042807f01de4a2445e82ab023e368c6b08e22831712d40c481031c2207ec21485690316004c02e807f117a135c38c95db01de047c15580932b5e387c7b687f2917b392c4638e38831715a425a8e1103160b1638c8e3900c622f434382c52a9a231e6df81272a96231a45ed5dd1c21062e2b4865b085212d40c48423020602241dd83b505ae062c7188e4b1ca2018c6b4804f00a23754147854f1c9a121c90188bd189935a670881f903f6576c017811f044a56bc70f418b8af6555c0c5805f0fe621e609380928fe71f7c96588cd11b24c946e3418b9b6a062c3e9c06311ed15ee04480f323a2062c08f813b0d0238e4031857a8ad312d40c4842302060214ad8804f0fe6047c6ff81270ad247446d6456990f2047c21195b100a21a9c042865b024e1f4c46a88d9241e4b2c2a78d69012a47442b44879884656c402780852ada21e46bb8e4b1b2b049c6df4d77ab0e35dc093854f1c9935de2a78dc090f337540938dac8fe7040c0c484232b620144027865b096a38446bb87f31bba4cac38c8de28fe7062421195b10206013c028865b1aee12d43f987e10fbe483c46687fd0a9e21e4162811b20dd21e604284232b62014432d804f01120eec1da887905b64edc8f482950692365470f8169046936563538569010a10a499595411d165594243855d122121e607987d28fe7108cad8804f00a2196c6bb86a7010a024c04b805f039615a4ab687d3a656062a2b4c05f1c4236fa0c5c5d50b9e17242e9921503163a2a25ac189020615a425a801300a6013c02887d30fe621e4ab68d630cb61ad46bbc01303ee235446c920f2596024c04b8061037635a46e592c12b4e375a6b4cd692acd358e0fb8e231bb2197473586810d62235446c920f2596492c04b95851cae06ec9608dec90f3004c02987f300a2013c2118e111ac6388c6ec8dbb0cba017c04987e12596483c46c82350d62) (q (ReplayFast.packedGroup 6 0x108c21940a5876a089ca9689d51bfa36c415f8dfe81370eec2e783b50ba607dc03c809f00ee01d404e809b05aa16246268b750315028e70895d32baa062422995d3020638442e785d300f201dc05280a300e601d42c4837101560634944857f09b612d44734371876a0eec16a81f715d62afc5698af70306062e2ea8dea8313040c70883bb0b9e0ed42e98189000a02ac03c807700e601d416a858903160dc43488e4f1c9237ac72684e10aca2d12348c1030312001405583b500ee0eec03982d506e2062c03c85cf0ba601d42c48e1103ee442c27085d515e602849c245d59bd20afc6d744e1925a248c26b845f08ea39da1b8c0790b9e174c03a858903ee2c545758b1915ae0284a0e8ac2831706240028e110e2e0dc403c818a86e3001403983b500ee0eec16a955706e112d694484bd09c20ee633384b483133844ae9818882070ee40818079091e574cac94221817602f40f4828c8207022c6b981030442381c70484f12bb236c2110c1030baa088470883bb076a07dc03b807305aa1a443f18e751b7a04ac35b87cb25551f8e0398db1044217540818691076a01dc1dd807305aa574c70881fb03ee1f8caa986b7013a02ac09582d101d215fc73284bd20de196c25a47e39c22116422f8e650f9719cc92f46b7aaa602748d68b148d2301ccac74103aba608840818e1107760ed449182c5031a001403b807305aa1adc3488dfe8d6f01cc6d8469180ee3a346fe9399057e027458a45d58206383a2bfc1fb0556039a270c9d91cc112d602288bc8443022c6b984b508a6040c708849b094213840238221031239ec7248e371cc204e42748dbc89c3001404f80a526fd088670883bb076a011c0c480b50272027c16a82211b0e135eaf28e4a896b38441dc80770942001402381892bae10ce7048d871c0d0ee60458d7282071b1c081437181560eec1d78afd15d60a1c15642c5827e576a137c04527c1062e7248e5100e65652081c6b91c221c5c38e808b02060014137818b0312011c909426f9b06394c6c183bb076a0b5c00281f9075e07ec9099557008e104411082890f96289c515802e844307e40fd89d513ae00ba0c5d213000a0eec1da813905020b6c13841039c221c5c38e808b0026040c0c4818b00ee01f46c0418b8316573c6bc418b87760ed416b921300e6555c1d783b5013a10443c487cb189506260fd80e70df603a2081ce110e2e0ed42ea871d01160eec2e480ab1ae601cc03b82d502065734270955724e22c5458b82210a1a3a2a081c0210026008c1dc85d325a649a4162953081173844045810304de114c0c5871d29660622162c77d0e6d08860fb81192a9e54d427f8e74831b047caed80aa831709bc2298dff0206022c0448e110776173c1da85d308461a64ad8818b000a02ac02e808300fe0b5438b9557031a051422495290442162c1628e8b08ee3a4a162c089028a0ed41dd82d501560ee43bf835b16220b142798df1066a396a162cdaf066a36e2110d5572a5224ac49783b5077215fc1b28b11044220cc41a87f51d1e17542e785c90ba6369c90a8df700660dc20c6c423020656c40c5800500fe37fc708808b076a0eec16a87172aae020c13785cf077221040c68e351bd238fc2388e3b0efa1e243de83651c86391471983390f5633820c6c08b1bfe09bc21181032b62062c0558005010601fc70883b507760b5438b8841031a1a6422982c52aae01742e785d3086612d43bf858b089112d625a84711cd6377c99044b59be6571472e4433815602241d783b50f1210340a087cb16250b166dd8db51b8a36bc2389321038637043c48db8831709bc2298e1105a2108c08195b1011637fc04483bb03f20ed40fd82c5277a01fca1495752b7a55a401782d7058208940c589d4858b3844045871704de114c70882d11ac255a4704846d09e636ea137ce1101161c741378e07058a37fc081808b1c22108cad892f3096a10cc8e8811f0d6e380c01c80930fc6210c98c95548867108c08195b10866018c02f8db48867108c08195b11bfe07ec0fc84b5005e0894162808b1c224bcc38b8432896b0b140458e1125e6108c08195b11bfe07ec02e808300fe231c38b95570866528c155828501de12f425a803901261f843ef91e1119a10bcabd862304b236d42798e3e896b37b471a8e6b1cae1a3493c4433918e10cc71595af1cd510ce7478e1d2b5e38d2162c26f1bfe040c708808b0cd200140558023096a10cc16295b100fe4ee426b8717256a551c6c642c5820637fc1378005015612d402e82c489af040c6ff826f000a02ac25a843300ba008c708808b0cd202241dd83b50d3256c4041807f27720b540a28d7d01261f8450284d71b2e36446c695c51b35135e1dc83b506b607dc26b8e351bd236d420c84c5018e252457094211661135e3f384d71bda1a446d74a05800a008401180ab1c220a14adc93708fcf395c6dc8691898a562a26bc3b507720d9c19a95c506b636ec2628b30896b01740118e752b62020c03f8dc88867001401180ab1bfe040c708808b01120eec1da8433096a56c403f82d5028a2c5438b9556896b001402e80ab04de37fc162c08b058a3842219d257000a0174055826f1bfe022c7088483058b367c01980930fbe233438b805d1cfe497471b807d2a9d09be081808b1c2209bc019818d058a10cc6d042c584de) (ReplayFast.packedGroup 6 0x102e1f6840aa3eb01dc94151eb852a0a348edc0772529441e03b9106900f214c40351bf8ec6239a6ddc6f51b7546ce2cc91b2a2171c1c88551b98ed246be0d6835ea35b06041a0519b8be648ea136d4e923d209b4040858ca21703e416550f787aa0db4202508d81aa189246ec5ff07f62372829c7730f793a065f78ded192139de1c88e9920a60f3ca688e81102622443a486c910821e5436e85b7198632f406a8e76a0a73a646214e23879e1d2442086e58de2388a371c3cf29a1189637286250dc53db61cf84028dd31ba49e34e9d8d3a1dd26e8c5b71ba13a6e3b192b30f453a6637c88409d2f1d2c11f83289d271bec15846b781e21c2c35b4e91911e133271cce390f953a3697587ca9d174bac6ee4e89847a0ca2743c0f71e4d3a0e05b85329d030f0c3e58cc29cff0f0c3e54e7b8bde520a6e8c6cd0f2924266e889089cef146c21584ce9ceb1b243934e7187b23772737d197041939b66b09453041939ae36487209cd321a42034e6784563842732d4df23fe55fa730c5c32969397e15083bc9cbb0f34121874b064937b62f98dec91d706644754e5b80e602f272cc4412171395e1fd80f326d939563a583289ca746fc40f4e51903e20743eb87d51ca211042de85749ca3145422085029c9f1b2411b828c9c9b07d40f780750179392e1f1820e9c9307e417891ae9c5b04447164e47a08a411c277904a9c8b01f408b4e4381e61752720c523236138fe8ce80cb1bd50ad61e686f504860ad271ec08104e138762ff91a68c5b0fd417786c71c3a48a43b187710f2648f4385870f11ce0d741af85b70c5a49ec01681b09c7717c491d4e39a37a101a71bd19b080d37563658dd49c6b1b4c15748dd91ba01f49b64e33a33248e26f1c8e70ec6378a3abc4310ead30961db83ad07763092718cbcd031e2d9a717c3b7075a0c92716c10f005d38ae10d91b9036938a65d88d3b03063052713c2f30e6d389601a81c911f1388e192832700aa0932710ca11142a194a70fccab06da2e2a70ec2f30e86423a708c2f1005d1dc63a5878c8edb1dc43b64e0f8eae004c02691ed095d37fe16b8dff05b530968e28c250779382e1ec83d51829380e1708c909bef0f5c6fb4dff80fa4a0a6fec6c70e4137ee9228f51210e04947db4df98d8e1c9a6fbc3d519bd37d60978f509be70fe48f84df185e60ef26f7c4210846129a6f6c0f5041d37066e0832a9bd7086c8ce807b022d37a68cd84029bcf014c21e4de38bfe0fec473821b233a1d8403d93469bc300940da4c5385c2314a6efc12f1dcd1d5e2588757094d377607b85f1041d0c4618883bc9bb31c0c6ebc5ff07f61ef23b6c76d0ca5375612e80b70525133628884cc9ba70a849e34dd190e210126e5c3f3077937260bd81ee9b8f208c4634dc5831e17b41064dc38ca61d9c135835c9b830edc15a47678eba1d9c3294dbf85de43da6dec70d0e4136ee1e682431b730a74157470d8e1a1c44329421187be08426dbc041282936d63cb908c89c3116427041038946040a6d9c0632b8923d634388f49b5f018cacc4dab88ca566a6d4c03d2ae5369e34293b29b4709ec9dd44e988d613a26d0c06324f124b62f0892c89af021426b4d9f879653926cdc5ed2a75366601a958489cf17742734d97878a52026cac03328653646020941680df01bc9c64d8d807a499a1a2c15706891e6e03492e28da31e6c3684d618be63582646c3e1191921061e7884083f701e40fd4d8b80e250fa6c3c3cb29b9160e34f85829b0b07648fa4d838bb652b26c0c057280535f604193ec9af30fb492045d38cea174a0c5c677031535de21195b09ae701649c14d6f879653aa6b6c287288d35a624e935c922302144884d6780b24a8a6b1c3ed2a2d35861f387ae9a5f097494f4c8d8bd651aa628c5f7256131362ec85270c312dd62f9919911fa083419c87ae968b1efc2f2860e962b098438891ce95d71d8c1af4ad38bc2183a55fc71301e128b6904820c940b17b40c1820c93b3167430949d58c1e252683b87ae925b16548d9492b87e25142473c5ff07f61ee2463c4b30b8122f60cd83f306b521063a487a08feb0f2c1f694e48fcf0ecc1d486fb05651f8e38084128f97035410147c987f21c4c3db47998be21ee43da83d30e06468410743558ebe0d5235bc3fb0bfe03c43dc870f06a91a4611b82948bab0fec9a645d380a20aac128457f8ce256b2270c0390cb623e4342865b254a234c92c85990695135e35391ed0bfa12d613a821a88671e643cd87c8876b17a429b951b0add0dc601b865d11f10b16031932483f7122cad9418da41e414a0c5c0570879062624e88ce820714ac9ad40a580ea054c0eb81b481474d0c12c409b866a096a045c08b1ae6028c04d80732bad026e0818e110136062c03c80a51c22040c04d818b00f2062473b8dc11cce248c2788e868313384408180a30136062c03b809d00ea01e40c68923031106362e785d3020616241da83bb05aa063473a84d71be21594628418d9c22117423a8dbd1cf61c5c2798e7e8317114cae9800525f20b141689205031639dc73a84691cc1062e0c58e6708ba39920c5c45708aa3a1a0c4ce03014b382c22b8e068137028cae981031c2207e40fd809b000a0b140528db11c12062401784232b1906266ff8db1076a089ca968a2d057e37f2052d5d303f207ec05a80a5005e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d640968edaab4b04c40998ea29beb421c6fa8ed28b5f06742d78588986f30dc61d4e11a38a38441de559f9146184288ec2c3057e447261bcc3715d1566e5f082e115a956662f383d92b2f184440c820eab2b0f8cab15513825a4c82891c51f0a3a33b2639c51d18e5402e2f383d92a253bd68038ef50392402a61bc2e1186d401e8918eef0396401aac9c2e116fd56462f0856c9bc300746f0558fa7b24bac6e2558d803e004c0bb558b81620522ac3c3db07b230d2184c16906124f62718c265052538a67188e28aa970f7caa54569807215a296dd2db01294da61c1825d269624aa979c67504a1009601292f29c634da4718558598ce31741b48c6e9d2f0e3c74b557f87f646fc16e81b48d8b0f54362557b9ea23b4c0908fb6881700542055577802a004c08a5575849e007c31d82fa804b009400f81128e6746d43995573845600ac01081b106c955b637f956b8e8e1e8273bc2ed07be39daaa3c5ef01f2551a102c3c504094a3e0c7928ea6b70f849ad4ded87ca37b2ab4c3c929150b2e1f882caaacf0bb470f556587820c2aab0c0550559556e1e08c9eaa870bd4aa155538eb6554aaabc7390f1555563ad87650dd5554e3b29530aa9f0aec19e554d82ca5412aa5c81d10ae46b6176836b2359551e3839452aa8b18dc33a8e908afb190c2be5543870634baaa0c36b06151f8e1e887e29d1b3a346ee4de986d237a2435c3d107791b161b4886a8d7b1b1435e553b87321b241494e1f878a387c9ec5535804e0084089434186d60d02a94c8130ff24ac28ebd1d71b2d546e37c84dd0f4153ae17b835c92130f6c48445418a821cdaa74c025002e03a29adc5eb26b5539606682b29c730f0c71c54d58856156aa60c80f27b152d6009843ca96746f49ec54ab82d23fcaa41c36f2556365aa40c239015a0a52a3fc225044e0a32a35c5b10ed21e4aa29c4b30a22141270fc1691c3d51460b981631fe5511e08b821ea887011c07451cb87da472aa1fc3ed28670f2420854238dee1e7aa10c3d507b634fa09bc8130ff204daa0fc0b703e150761c1835ca70b1084212938509cd1bf62ee86fca837148c3658728a7d30a349f48292a82f03dc6cd5415845a0c3237ec6fd21df1d1c3cf505387ea414a376c5dd08261e8c37686fd21dd50461d5835ea80703cc96fc3f325bd04de72b8136a7ef1b3414953f5a7ea24aa8c9c3e90ec6464a9fac3b71a5d4fb69858810a6370da469f42cf859e4c6a9f4c04b29fd4a3e1f08753251e3232909d51f0336484c45e4e6d87ce3772732c2f507790e8e337824e8597466447e8e6d076e3992163c2cb07460b1a9f2c76903464c149db924690d721ac43953e3809607c2435c86b08054f661e2816904014f3e407886927970f542024e6587ce39926e2c3df1b894f0642f829705654e1e4078200a64b01649c34309902221341844e77831e17b41a094ab0419388e426881c9c3f475c18544dd85660abc02893a4870f009c00c80e8847b39dc1c384dd1d320bbc1e7874906f6388c19383251a5e08f492147a7871e310a26ec4dd1d321d241e787a7264a4f0473b8c43071e387c7a953c382523b4a9e0c38727770fac9d953b982c63aba9d9c3cf29b139de9d98e991cee32d29d9c38707d6367a9d6c74925c54e66193805506494e3616d82d700fa4a1a9c2c0290036039a9c1c5f307ce08325bac3e716e94dfe1f3957ea6e316dc258536d87aa100a9b4c187030230c29b3c25302f60cf2484c9090f614d86114822705ad4d7613082d8a6b71d4c3d941a98e06537a0d2c1a9034a00ba9a6d34701020b529a4c3df1bb94d1e16d82d50d424a0a9a2c3cf28e94cde1fd8e3e8817004c08b4387879e3a6420583870e9213747a887a72649137674c811f0e920f3c42087a309ba03b2992c0d519854c6e06693f4870f310c1c38e029c8705ec72151af85de0fcc8d74e1f9c3e32d298cc81d2617202c0e951b987e646e2553caa7155200ba740ce8128360c8a736c5f307ce466447e8e6ca5f70fd4a6a4e81864619e41934dcb85de372a701ce031d0233a2926c5ed0b32493297cc9070f653a46146829500ee47da3d3c5dd0f4d3a061708cb48817102c1e787491d32047c3d185dd01da32d46618e0301aa3d423d3c6f70f4d102e1e794dd25f21d241e787a10dba534474c8ccb07ca3a4440d840b1d013a4674c8cc301aa3a4297cce9919213a260b68e88a5e701ec0d752ed8bfa087a974c5e923c6229c28285bd0ae14b8e2db86c70f294b7e2fe81ad043d4b4e3ec8906a3ab475404a52cd8d921ca2961c3ed2391484e909835e8cd719c4335871ea5831c3c3db52b5901a0f948cc8deca563144494c52aba37a1012951c537145b17b4516529981f204da404c6dd0999075640481d4a51317bca3f5281878649f60b18200833f067ca605279876e0c541574c5398a631ba938c1632a0949ae00d802d02e11d361e6874d0dfe1e82934c3b1081d499e37c8720a4af03540ff524f8a7a1d6c3a18e26a37746ec6ff524d8a6e28b219bd081066e429a923c5b10b193c3622c8f0ca48b10ac8b25241843601ec8ce521b8582439235ec6bd0ca5485e92392990565485602380baa4271a9403e82709cdf17b41f38c8d031e39ba904c3130779442e429880c907b0f9438385ef221620f43d9520385de1d8c1ae52018d9a0a428ffc0750369) (q (ReplayFast.packedGroup 6 0x149c0768f5113fa14c429380ed0e361c6429687030aee106c6ce8f6b0d0a2c140938f5f1e9e195c47a88d324b210cc93f4f6b8a4e14c438d8da581da3d726cec4671eb915de298852701da1c6c2968f6b1eae1a7c9108449003a004c8488d9d1b4a15dc7d18471086e3e4a2bbc6170aed3676239847b1f1a185c21b8d9d0aed3e3621b8f909ed714c429380ed0a5a2c140938f5728523c9a4fec5310a4e03b429691f91eae149c29880ed1ea214b429385310e321c6c0768f5d08ce1a1420d87031ed6049c7af86570d62234c92c834b086717a435888d313fa32e421984b328a6225429b87ce9ed7119c9fc8af31f1a09dc7b7942f007200d47b58f330bb64f6c3cf4f8d88ce022414a921101862ce47c6942f00723e5c2008f889f1b3e9c2008f8c9faf1efca5f4fcf8d2a1a8414740a38d0e028a792c5f307ca48e4383882190424be2791c16327da49f278fc3d90bce48ca78cc0f70a2e566277cc3cf0bb651d2776c3fb23913ba61f787b89d9b17e41f6821a9c03060491d836b2631312603a80492605209e41393c8889b1b2422648358f36560c3f8883490b321649734845a4aa023a226c4530d821a5c3be844d0036004c00c8c49009a2114b06827125063bb43b3871d0e360a949e39066908b1df4b0b844d1892015c0268ec50eee1dfc02c832900a600c4009869708a63ba438e871b056238047668ef9108a3c9277ccef908ca01948c4913f207a3e940968db69df344d488c8f9f2a2645f2774cec50652114c776843f0b0a113c0f8876916de2dc48a7959f08ee3c941818ee89ddb3bb477c917708c2460277cc46508ee45ca776cf1f1e3211747894ec59dda3c7c0e68ec49ddb073c0e4903c9d9b3ba488684652211312622680130d2e114c3be8c49240a3aaeb09917322b211a48bb4c49889a312402384530e3a012c15887770efe0124194877d0026585c700910518720c04181903e9c031a5c9024c498d2e114c22680130efa589c70092051d99113636084530efa1134b1191610e36585cb148e011d9a4ef4755960d0b0a0b64776916b222a44b482d82c3066a31243b494869ddb11c401c911f227e36cc8314ecda2b211c48bb4eab9fae11c47e74e018e36585c78993bd1e463be475582c30b0a3b34a4391f90ed23bb416c8e00a2c345847858f1f08d23c628b0d16508ee11c48b05165a2ca11b48c0562b8d8210eab14c4530876589eb138f1f08b64592b13c45708ca3c2a226c77d2c46113486b962588ae42dab09d61322ca11548c05613887e1174b095105a20a4432226c69708a6113486256238d825886229843aac3f12dc272561d80e602ea993c033264d586e01b8092ac33018c049527f8d2649fab0bc77f214d58568a484572285584e8b0845722e558461fd821aac1f1654569559fa2ee16149839063066a447aa73d59f297d52cea598402a30f5634a7349498bca25228a7d06f230e0c0c8a7560d92221da4983440f878e0c94207560b83fe58268ee860ca20b442422b91048e130f2c3d046898d121c22a82c5e12a0a4cf4306560783020f7c18b5605872e4b8ab01cd9725d62812b00c3cb29a157fe1fc87b6abfb04048d055fb878a0802ab6c3e513a93c6e78d847308ce4492901c37b240537461cc8dd08c5b0dec3164e4f871e393a6eac3811ba936ae01b8daa9d130f44ab6438d871a3a2273dc3e51cf5150617c85408b07020c2c143bb8776022c36e83af056520c60388830a58f01ec963537582f64dd2a99c0ad2a6557e62d085a3176957de1f08cd8a9431794a50860eaaf71604abd55f587b60f5c1ea8ce0a603068c98055f387a60ef2af8c80f22e94b4e969918cabdf16842ca8a9a94e32a6c5388aa11cde26eaaf5c5b70b62113a978c22725e1065e0b58196abd317942f385e11865579e33b843cab2b03d4aca55e58bca179c57355e387b22812af0c15d03d5392e07a8e4aab7b230c308557b8106113aa88d5af0c214f0e2f3880d101e4664461820f025618428a5d57b2a223aa40968f269bcf136c6f35145a78656f475481331f7d3bf677d84591df93c6e895845b22653c3e8a2845b22953c1e2d0859518e919f63a5867c9b83370421b467d848619f2779d1531de53bde2f292329de73c1c7878f1a9de33bdc77884591de5567eacf89069293252430854a1a9422302aeec2e119250c961d883a90649576e2f283db2465573611295ccabb316dc25755d787b636d2066c0cd077957568f482929b9707dc6e555d380a610eaae7c0d122eb0f0c1015153a2a6458c22d9174ab9b08a41574f0f88b23c3a8a9c46708e6454aae4d3eb09c52d265a78519169131ce2d18ac6832f14fc0cb4af595ea31cc57955c7a42210d48f78677065157166a580d51681570e2d185951771370602c8dc0ab4b0f8c6705279879a49e24eac5e513a937d6ad28df489bf177426f55bf8de21bdc21e49259db6432485c93f920dd0a2e112828a85e3249417089e881c30384017419785e2065aaded3c3024e04ac76d55b981de051a145c227051556d633984349bcf19cc6f35511824e048c7514121aa2256d47ac81211db556d609281291d4556c603c804b017956be40c820caa233efc793812f1d514f0e7db93c3210d0c5e2f3951104190c4618b831095eb147c28c8af49b830f3402980571b8156a6acd8be6ab4f060c82455a5ab4a) (ReplayFast.packedGroup 6 0x4c06229917d0046006c9cb80bd13ae108c3bf85310b1a468a97cc46f08ae458e21190bca27b275c8be8423210a0a24899845708de42f2899c423084242bc23190a8a10b42144eb8423218a1084b12508593ae108c84290990842115c84b508588024212892d13308de4492842c421210a115c841508588464212755c9d71d564346211845708d242e2755c42308423aac4eb917d227a458c868801b22fa114c4eb8423272e1dfc2c6861f2345458e89e842308420a24868d0d10802449422e9126a27b108c210913d22aa11d48a8513d88c611748ae50d188461084b0a845d2281275e4eb86c921a144ee46b86aea26f17e42eb512987ee545a88ec42b1505275e00d863d13ae093c74c824ca1a31084856911d08b2434288ec4232175431e88e913093af108c85d842113ae431c88ed13b08b244a2863c9d70842431c229801b004645f405e84212b661c7429582b11f0244a488e913ca18f44dc22a912893af275c37c89d29fab434422c90ac93af008c8be84530842275c7ea95b30562274a4ebc9d70e36458c22a90c6a2c7006c011845322fa02f4210915b13a64e6c4ef85192932278a88ec4c7140d3f567ea915b08b245fa7eac45f08aa458a4ebc7250036008c8be8453017e02f43228423027a11044f0883f2602279c94182d913ae44743838fd4a4df4cf42aa5255a7b2299a902c181030e27128a9d15308ca11ec2389154a393115c2318f08a34716842cb8ab0907f17ec41f518181aa281a8bec42122fa460423284571dad46262378f10a30345f48c08423084211c4854518188463b628bec423084242b485d845b1db945de21184210d8e16dc05984aca2e716c495b50a78bce0f7ca88508183063f6283ac3f7233940fe27790e48e5703dc4dd4417a07e108c862916508ae416c86b43378162278a006c423218a40fc22984170046006c22d8457219e435c773844d0f061e2487690eb214e198c39583370e361c7405e80bf06c6439c871813d037641447e48067067215ac0064337a14e0a1c140907521020cdc02292e723464f228b5c423084245ac854845f215d45ae22a846b217945962118421216e1154862516182c63fea786c4731e19152e2a587faa0b7416c867514f884610847bbc52f1eed20fe2118427107d44fe2118427138a20fc4e7513581aa51a2896c42308421b3405b84aca23f108c2109550a233108485551159022227c2aa510d87f64eca884c5e30c1d44161ed8404a1e7255c11e8a60a123142c7ba5063902e231a82dce190c2a185c8da503f884242da6f7c5231bdd22ae239865b11553e9e33092da86870d1c1a14b6f82c62dba7d2c07726253e760308f9c9f47233492c936526713e7e032803724dd3e7601b81c301293c6e2fc861a9de33c6c7784d7b898a35ea65cc65f19713e6e7e08fbf0c123f227cbcf97208a159c8614f978aca158c8274f9589e23f1a7c9c66124a536863498461026636827c8c5db03c535de02c8d772a713e3e2ae811f258d3cb634381331e593e3603a95de9f170b041624f89825a018c9df4f798d0a43ca7bbc6c7094d32e601f8cb89eeb1b1c6f740a5865e157405248ab91aa234c46c91e124b24b2c4554f7391823dbe8f1954691571a1401c8f49069610bc29b85e9096622aa7b5c065006a072404a4f6989ea1fea7afc05527a53a3e0348e8e9e9754fc4944f4980c2070c4fe46df91be1b7a2e9c3210ba53d0e02a93f09e5b1ac499196189e5700cc09780929d471a1c03188d311b2233492c92cb25ce110c0c389fc9b4b1a1c3564cb9898e10ba4fec47327e519562c0944c886f123c9d444338d261e6c171d1a304dd078e1e587a280d71c6c03585310a4e3692035c4330a62149c0768ea30a62149c0768f510e3214b4301927305c601ac4fe843719723e9c7ce8f771f2a196c32a81e2997303b421b807313fa195c65c8f9f1ef23e5c342807101461ac415c88d3022e496400a80bb1e5619547d24f2b8a9e43c47a181d71e9532e632b80ed086e27f43018cb91e9e078e03980ed0d0e1ac446988d7121e3cac7968f8f1f36153c79d804903c602ea796d2590d0e01cc8fd8015017607747ad90f11e893cae0768f5308021f1265cc65701da10dc2858cb91eae195603986850d62234c8fd80150ca932e603980ed1e5a3da402586558b6a02ea21bc9fd086e19547ba84591ee5195632a8f570d0e195c22c88390d0e01cc6c582b9022e005405d925103d23d249d58f888cab195422c84631f2119567c7846f1f3510de7ce84591ed501ae171852d24e614c429380ed1ea21c640358cb91e56013421c84370caa3e747bb86851e513cae7ab84591ea910de32b9273086e3dd43438f2990724cb265ccf2b08b227f4794406b8a62149c076852d0a1601ac32e8f2d0d0e32e2796c65d1eea1a1465c406b8a4e14b40358f771e5a3dbc2bb92110cb63e52035c65700d63dd4795857780d215da035cf270cae01ac7a78577857e028a171c52d24e614c429380ed1ea215dc6ce8f5f05c63d34342850b0cba32e635888d5241e32e27b5c9fd1f2932e665c823124a609bc25983c50082518c26542e39f3e3cac35a8b05187a235c07c827d10863e2c20082e29ebf3d5c21bc459086d367603b804b04f202f221bc437009a3d5221bc4371ea927f602684368aef01dca1b82d3023252349da44338a62))) (q (ReplayFast.packedGroup 6 0x239c3e4930314a3108c21084b30856398c3fd4a03abde2a6c54a85e10a1e1834461880f27b2280c74c8a50907f16c441f549191222312a34c5ff2afe5842a23c4410a0150262ce8a152bc54d961fc9364a77f48bc20251a394c21f8c9c251638a1e18428a7c52f21e702cc0a44fcd8b4618344e9d1dd24f9255e545897c8d233f34a49869113a614bc54089d70d22274c2978a811f9a164c2d886910bc6255c4e9852b0a5e43cc211842115062a1c259842b0a6e110473194090f9e1d3c44a87b70e061402879c3ef07f60fd41fc8a8315022a1c4db8a6d145612cc08082109f9b1a444e9852f0c063f3487989d71e1e16e288cc3fb05b943ce29780c315013f3634889d30a5e180c87989d71f9a2a02879c7810b72239ca8849d38d22274c1f783cb251a537488c87870f0243cc3d1511993ae453c4ee50f38b863ba2727c01b005250ccadc49d393a626dc1fd85ff0436239c3a780f10e060fec16e8a870d22178c4ab802d004605ecabf892d22ee22b4540936f0fae1104079850693a737bc3488e4f040e255c21189d3150e43cc8bb8e59150143ce10389d3150e164c2f189570c0616e4316860d14da23048cc8dc49c9f1a444ab8a611c9e2a0a755ca152471393e1038423084237bc4e98a871c9e45dc540844108564542727ca871496081c0168023003625f40d8817502ca060c7f249d38b625442348c6911c9e0fbca1989d29c9f1a444ed4aa78b261832348caa70c4200b401180290d2244b44be8aeb136e045407b951103623ebc0c18a8695d700b401180290bfe2afc1fd957f288d1a464ab86210d92178c322802300362a044eb8eab14960e3c4fd86911c9e08dc05d81e524a20ca457587790f9247da212c02908493aae2c98e218c1a2aeea6088c2955305947004aa7a99e24fa545c60d147347746cb4a15903218324f1c3f506fe1d8ca08948a93930f8cb01495792ae580428b8a61127d264e0c38f22878f0f1c1f794d892af143c2898517152a253c77189de914b05840e944e78a1e2a0a213d2390966040428791a0884b17fca3443378846109c2d885fd223107f64f1895721e622944c98337084a10849df83c5151627241b78a3910d2203c0fe87cb01a2139c55449e393c6285454ec3d10df21e824f1d3bf15160cdc1e1801b005a00a40118a61154e0804408889f114a264c39c89e31dc62a74558c5a529a929e61e8949094c314ac2ee9162914b22945308e991429229645289d7153a44b44f148a594f216c455885370b261ce419b8557a7b222942ab4a79878a0cdc100880f10d2204444f880d114e23f440b93bf151627247108a3906ce0da497189e314f22a74364946b0f1a2ac48d1874f0ec614dc55d87970bd61ecc2e084f50ad928e69df8a8b1472100a710c337084a10848bb8a9d1d56164c2d88ab10a6e15542158aa90dee14ac26f4a39a77e2a2c32586450c7a006c327802912ae0b8451c8e21053a1f8c1e886f901d20acaa9cc6c72b55544e2158ff49e1f0b741fd95109dfb3bf47878f00a18302d48605511884600b40118427247a17ec3b081af0b2153ee15d885e93930f5c1ed83d914722aec55f89c8a25b16dc8965475805a006c0bb546385de41aa9e9c6f929c54efe061839513c54d9638982daa28f1be46dc5141878e4efa6e3c5f10a6e371caf14337866e4d9288fc3c727a5436e1fd9516a18314bc25550b3a106451a835c749209b0f3c1934aeb85de0fd45754efd9dfa119c23991409dc714bc88f4337a9f60cdca3185b7153a16c4558842308423b8c22090a89dc7518c82685b7153a524c545842308421544771878322d6003483584011de141ae84c8ed508ce427a826d04d28c53b7e22d8ede9dc7108c2108ee328ea4302826d0b305fa078431e801b084216c42db878707322ac454e904d049e1544183906aa1670e44530504d8846108482690b3218211642b590db0efa43a2a7dc16921e551d622d90b287130e24061546393ae2a740ae816914c20e44a315469957e0fec6f55463a1e64fce05981f4a7e346f410053ed8b86469a9e9c2ef06ee0c9a9dfc3ed29b14ed63638728a75316cc4c1400d88464314006845921bd4e5e8ee8612a6cb058c4c9533d82c62622991d45323c6203298cd0d7262742dc2a79002a607270491c8a32a603247c91c8930a123183c30890912bdd44fe2ef85e50bce178489f520387ea480a97cc51d0c2149862f28fd6a2fb058cb055077896654aa743d0770c1537be4eb8f75150116be4eb8a810846006c21080290d8e129c6f7852f150624fc07480d5127e275c54085c3210a2a2c2118023084e00a47ad85a30b2a25f454385af136e04547435163884a1084a7d5137850e093a868c5db084a109c0fb9136a10b275c30f94a90a5a280a7e6c39513b9275e4eb917d08a6524c011801b0c4202fa4ebceab13ae3f342d08a8a9f9b421475591631d56421493089d708c6115c868917d08a6108c011801b0842109c01485890a6202f405d893f033a26dc08a80f70d923f32930c5f522c711045435119833a1622842d1632232434484280c2a2c7446475586c913b544662108423223242a2899c3eb24c144664eb846f22c543464eb90d1084644cc4eb845d223144f61cc80baa26710848545085a2fa0a249804eab93ae3aac89e913326024212841d0970802420a899d2f92265) (q (ReplayFast.packedGroup 6 0x421401185b301762a54935933d011a139c74f4d9387861e5c0fe90850b26146c3e5880d1022227c6f785ab1b262a6a6f7c1fd0b6642126c9c1630bd614dc525c4bf0ff5255e014801b01d209cc0fe837d09ce52a449444e784e607f406a94a9140d0df68428f590c2e18546c991b484e71c0c8d189572266139c1398f0b06fa00a400d80e91f363b6c541437d9f3624fa139c4e7226617944ab91a3084a192c322827306fa1efc5258def07da1c540868e4e9bdf255c89985e509ce09cc1be87bf14960f2ca45926b215637bc1c5926920d542ae2c989d71eea421e2d189829bdf183446088c32332203c6f793d912e937be6cb89ad24762912525cdef0b2625f45458a4b20fb3a644fd472b87da479a1bec4e721a50b9e058953a84e7139c89987031f36191432584250e2a09cc16982b9023e139c4ab84232172421c83e80710d260b9a139c6450c96109438a84e72266255c8d1870308420524059827307d642ac7cd864e84e7468c322864b084a1c544ab81472b16139c8998703003600a4139837d01dd193e88e8a8086fb05240598023053a4d1c1be8f9b150216c44eb4273a346255c0a38149016609cc327437d86fa4732139c6450c96109438a89570292139c8998703084642e4139872b1f371efcaeb464f803600a407744e7a346255c8a4916b227e3e6c322864b084a1c5408683f70c9e44cc3818e4f09ce0f6ca50516ba34645ac89fc50f227d45ae327913312ae468c3818f9b22d60f9ca50516b8a1e27028a4d1a30a2e143c4a751439e261474541464fa2661efc4ab91a3084a139ca49850f28aa49ac99e864f1fd244fe2898a949fd316b47ba464f94e62624322802d0046193c0da8775154a1d4c0c38fe8a2733cbc2628fe0a267255c8998729084a1b1c55089d70f062a7450d5133884a1be450d512fa29a450c22c9148a24f44e48938459225d434e867895792ae1c644204a67879251f4a19495792ae142c212870314ce51d489988c3101e434a899c4212626184a869d2551b6a0e741f0820102d2292ca2a8a4494cf255c28587032bae142c2128a67208b4f6440788c3231d269e9cb8d9692af1c6428591a3084a3c2c42089a70a5e41144eb859313b616c486985e50f7e255c52550d3932e299c864c5e31515276e8229475084610844ed87bf155a299c55b842b02d2110480e49db884610845418a4b0e5610ac0b4901c934f142c30185330bc6276c789909b0f7e265c2d189a6a1372a0c4be907581aa411e2d1917c93b744b44ed87bf13cd411654087bf15413c4e49f87bf12b93c2e212864b0c8a522438a49a7955a25744cb85e3134d38267858e091e253f0608690749f37164c7ba4f2181a2051a78fc1632a25277e2da89de9e1f058c7984e0988b23c82139c3c91c1209ca771c3d7080d3b6e06a8f589cc75434a854273a26609cc8e64aa78b46295e0b1903c939f17942f389ce93c3394c10749a781aa45f24cec10d26dd263e1c194f692f345ac2118421215642e422c90c892c7058c7ec488187863c7a41fc3ef1b3d1cae3958a86801b108400690b68e571104540469188ce3c12225c423084242e4855845b1db5109634888810e5620fc21285e3089625544e2851701ee0f64107919911822a9c4eb8a9b225a2782212c8810849112e395883f11021a440118029022a258c22584530c06108c28984412172468c299444b87b2178422585930b6e251c6ee85171429112e21184212346280c36384a70a161784731844b14ae253a4b1c881123e00a401181150d221cac41f802d12f2258c91481b892c71a4444080290046045448f89790e56108c4b1898f208a3ebc27f904a931f26c434888810052008c08a891f12f21cac211898f29e21f242e1899d134e4d144d6836921321dec1cc8a9d17a5269e2b2844109fe26ec2db90d2933b108c7de856508823f042db89ba931f26c43228023134e47dc07c8fb5066a3ee41cc899c92f31c4c7cd4963884600b4011801b005248a43b183850e260d844d392f101f244b47de844113751cae4408691005a008c0148f0f15d606c408a872b131e25e448f89631dc63e6e4d38f7781f20b847db4ee38e261f24914878113620db4902904292f32bac0148023022a3c3c01681b1084628cc0c1818f123225e407b87631f7a15ac7e34a33884641147d784ff01ee040482587131261263e395859311022bac2f186911e1e25544e2851701ee0f6450a820e8e571a44787888115d61cac89f850b13ae00b401181b1005228cc2918115131e27144e0859514af14dc2598e0d200a18324c7ca571232263c731c0f70b2a3f0252bca570b3a569a52bc95501ee168c7e04a339536260ca0489ba8e57275c440802300522bac08a8f9b1eea1cac4a34881884610847318f0f1102275c5308f7714052206731802d004651a444049dfaafe086a440ce631102277c54e896a93bf1a443018e631e1e16e477185e314c2277c4ce89e10a1e50220ead27d02c60752440ce631e1e180c2dc852f0d8e49ac348802d00461e1c3bc88e70f9206c4440850f146629844c44a3394c21d245528a331382295c1eb96029103108c21090b9208e426c86490ab219a3fe40a781bf11014c0e39c8a9c9cc745dc41f8a61140657bc2f185130c1a2304461880f1cc64f645068e9914b9398e5308441114e466429b856d0e9e) (ReplayFast.packedGroup 6 0x518c4d6400d824207f400280290f7e0032014c02900462a8489689e6805304840fe91a3155a006c4e7802313ae168428c85b10c1a2adc01488c0803700b40028023066e04840fe895d0036468c3df8aad156e12cc28785950a6e183446080290ff6280c2258e0c803704840fe8023066e257453988c111fa0014461880f119621c42d78fd70e9e0f6c3d883c312624634101836702ba034408983f303360d7c0f593c506c20eac1db801b055a4f644f9401b8c7a006c13c824e8227001443883db0786101c068893106ce1e5c089864527b213e43a4906b05d60ec41db8863057a182c64689f723762892305ca9d141916be002802324aa46341c8874902ba0ca44f38237143513e652e8c8d148900a629b844114a10016014802322ee00143058a910046247c4db83e71502275c2da81fd0b622a1c29b895d0f2e164c2d7906d2ac613e4a50491f8046001454089d70b62182c2da81fd12ba2a1c54885930b5e00a4289841724561d4c4608a6d11fa547c73d810d1455193e086951e8c17001454089d70046109432745af804600142d78a8113ae182c327c5b503f9182e002907d000a16bc54084252346008c4eb85b113b516be5338028889716dc01144178bd61e5c29b860b118223f445387ad1ed215b2016c02d0045048649b8022805b10944aa4029a346001449f801b005203a454180d5000a008c016801b08423d5432785b71eb616bc2a7934502ee3cc2011c005082e259401181fd084a3c4c8d181210bca1efc8a1909a8243105c01181fd084a00a400d91a301d200b40b8844b02423cc2011d085082e008c01490d112fa185448f497d8bb6105c0898423004646d47038e1323a213fc6d8491f822a247a4b2c96503fa421482d8a9512ca07f484285b312f92a564b281fd082e393a4bec96503fa105c28a8511152a52a49c24975968a48bc498496b81aa3cc24b2c005005a006c0b8896512fa058c8014965805a006c0b88421262600b400d8171084a2594225900292cb00b400d8171168a230c465880f10e24f644988367250225d43a4832912d608dc4b24d93a206230a4fdc10d07ee47c24cbc7072941260e1fb946092f347745a2494f8ed2263a48cd00b255e0b0ca50464b8bfa3f0220bc94f08a60014211802d003610840b8841712fa058c7fa8ff70c9e11542958ff8882f00b400d8171082e07f4212894f0842192c3df8a6112322ab2325c00d129d105e86884168897058c4cb4417929e275c2d58005005a008c0d8841712fa2a1c4db81830c96258a20bc94f13ae114c20b85db298618544bc87890846008c00d84210d9202fc841844b08da115476c494f800a044c0168023129e07f484285b30b56164c5408983153614dc86889bb03620f640c18a2d20961d3c82887ab1542274e2fb87b4929f00142118421084a274c5488a811b2614bc36384ab129e1c1c4fd8a2a929f044c2118421217e42c486590d9129e3de47b04d938a5e3fa400289b712fa044c211802d004606c454381831c8d2bae4618aa5901e4a02539c60f0b2642424fdc10d123d274e2128a671542260c1e189fb13a62d12533c113125100368b2800c92630f0c882491f9262044c48f4a3389de4332503c5ff24390dde1f48376800b1884002863d0036030c1c5824f0df2299a494c52f1bf109ce0c090a68173179497c4005800a07f4b009493140e09cc28580230036188405c8a330bc625ac494917c9467164ca9c89fa940f00140fe82730bc614ac08f94930a1628cc30688c3111e25ac7a58a07151612cc4f98841085651ea519c00503fa09cc297949313f7164c4eb908686ef0ddc9e249df9bfa14ca4eec3e7140927061ca94c8868b0d141de49898d8e1e4a4aec5e50bc22ada4abc3cb25191ede1f787b6929f04e4498491f923e432c27f8fbe9263044c48f84ef09e23f12273d0c509de439a139c93109ce253c13989d6929f1b244ee4929a30224a2498c6c709cf044c3934005800a421430b84e686fb117c23c8f02800b42141be86150a6200a400d852701d2001248fc113084642e47de84f3217d0df6089837d2109192e842802d003616d40b844e782260df639382738f12030a089d1a30226192c32283cb28e24c3c38a41afa65e46ca089c11304e607f4a5489fa822706bc1be8112800b008c00291b486fb0df44ab842124d6139c5568aa112333c7c4cb44e784e607f43cb85db04e607f484285ab0a62008c00d80290c3a24642fc94a901de052c05f86c912f2139a0d7c113035e09cca5481fc923349ac2118aa5152a4cf42208ff689cf26ec54d8dc713050df61398dee835f09cc0fe85f70e2614c4842802d0046006c01480ef028e04741fd89de822709cc0fe87030046006c01480e909ce044c1be81210e26045c9b781af129e24c4980891f0966207c08085f1296d06be13981fd0052008c389811726de17dc842802d01aa270497d85b5035e29cc4c481811465048655680d512b9044e27389190a1600a400d80e904e607f4842802312ae144455687130b662bac08980bb0241255e139895583fa24de2da9084923309cc0fe9085129e14346c944e784e607f484283db12ae139c86885b50b563be448f891912aa580c49b4e4fa10a105c6c9c5b3128d139e13981fd210a16d413981fd210a139c4c4851b2751139e1398d930052006c074827303fa)))) (q (q (ReplayFast.packedGroup 6 0x282407e836103de4c143bb93db089e095ca6880ea84af3d3c7a98f5b1eae3d147ae8f5508de239207ec9ff023e006401080bb03760cbc004825511fe0fcc1f883a90c8e08ac11281d703460c8c227825701fa3d4c7988f571e9a0c0442c4257823e54d4113822520f241947da82571fdd282611380190ef249441b049ff84aa3cac4e842578602095a47fc585044e0954115835d13a21ddca3f45858012047c00c802701ce3d8a12bc9a901ea287212ac38313a103f600c802701cd026638982d6801327441c18099023e00244f480fd07e6267ca9a80f51f7103f6113809920f2089483489d104560cbc1ae835b01fa209490788cd11aa4b9c84c858508a61b2ca18909e81fb00f4929811b0cca427c3bb90a28013089404c9069044e41e44e8822b065e0ae41f88d2f06ba0024419920f269e23fc8504009a5ce095c12a90990d0e00242c2909f09223b5204cc36713a2026407e83f111ff089c114947f0e2e0b5a07ec9d106ce047c1138019004208ac11280fd133e0fcc45e835d12ce23fc4fc8f4b0176270247fc9e9044e0dbc4f79203142e3da477c8a1081fb27a407a811f040e54d46d880fd13f20fa41e591c481fb047c1788fb681330d9c08f82270456089404c88bd133e03f41ae83f113d254d407a8fc31f664d3c41488e1211903f61b382270132274411280fd016e480207ec2270ed22824323802113fe113c07e844120f503f61b38099044e08ac45e899f01ee0d9c11589d1065e089c04c88bd0042191c3b4844f01fa34bc0bd89ff133e28242f6874f1ca2082a07ec99f023e08944f4953501ea3f0c7de8fb32b024b9a04cc9d106ce047c11380190042089419789671eea02ec4ff8291011a3b847678ed1269e209446692e71db223fca9180990b0a489c76381c71db902664cf82271da20d9c115835d1dca0fc404c89e92a6a03f47544f759e9627427b4c7bf0e9e1da4504859d2ad93d2e1b38f2b8d9651fa78fc3a929a10d0617683409cef0da473b47bb8dce3c7c3dd85c30b9a1e941d686da9e3f0ea41d987a50b8e1b6a789c3692acd1ef638987bc95c3143c5704b47847a2d1a781d1c91e053c2e3298a6d0d2a129a76dc2db26c22832734c01d002603a2733c76926d1396eab8820c9c9f09e48fa4e4785de0de419345bd82c607fc21588131022224444f84cb0b7a155271bc3d905c238dc7254e2da6461f2a709ce3310191ba615286e89c23147c3094e0d8306167418b481985c24a6210bc3f7021a085a09ac4b30a221fe444887d7026a132c2818089085210fc256476f9cda206421241a78a7e069c2c5476b8ede1dac3294e078b3a2b4a3d6c79709d613bc3e789010f5937f68ff801724a130963df8c2482430a748f882d5238604841564def8bee3ba26e3c3c327e224c26e1c7071b6936f68cc918a9b1b1b74a714a878bee176c3dc8a870f753206afe9238984b0f6c4ea455782d2155a5bdc18324992dbe2368674956f1e8c2e185c90f7247141aa4aad8ed2068c9234aa1807211b4031956e863b197c236831d085d2a6e065804f00092a5623893e69523058452649f38c820dec17786430c6e27ca543c69d0f4a1b4c0bc4a838ec63142540c06924b921e602f8878926f06f449b4a7380fe481a538d32d24ee5112536c6d30d3e194a533d0cd1f8e04a47724a618bb214a430e4a5d8bce56bc3064a5182764a5a522c46128810016002919e946300147334a2b800a38420d2c005034923ae00288ea944b0014aa94a1b800a5552376c0050dd928360028e2c9407001461246b7800a1ada3b6c0050ed90d56002835493ef0014ad6457f800a15fa375c0050dd527ce0028dc28e1b001438649e7800a36f23b3c0050ecd06ae00281aa93b70014a9249d7800a54c23a2c0050e89273e00294b8938b001494249bb800a49ea0bcc00502f1194e0028652805f001401749b78d0e018c32e8037136e4ce44dd809506d64e8ca1249bb8cba4a724dbc687136319749a149ad8bf61d843da497d827a396a4b2c0552715257609993fc92ab012c89b4947a7ae10ba49fcc8702022f8a49bc03700c2025248fc15303ae01240c6487786d24f2a35ec00505161af2431c07705024c5233acd8d10ee3caa322c0632c3518f634292ce8c1711847cf45af8cbe011497e44f9827e4852225c12305c9109628b918e88470f641e18203101e4f0c73441ff82c607fa070d0ff20dd037600280dd01c110868218ed5037a3fca15ec16116dd07f60fe85a30b3232020fecb7b0b2a2de2014d5c30051048600286752b59044e00b92be805b1c743d040299a9a16645dd40238b462e32002c12103fa1094002401b9cf6465c91c400d86f24e82002c023022600b44608867101a0034002802907b604840fe87bf0036273c1e182030c22101c098894714c244fa016c00d000a00a41ed812103fa1efc00d89cf0046108c8cc88fd24c21ec43a7802d041e462c0bd924707860af454d8a710ace0e1491882c3059628c219bd18d126205749bb42bd8046044e2db812103fa001401487bf0036273c2108f750a161844461880f21ae42dc2a7918c805b23f4016801b004600344dd85b7000a04840fe802911fa49843a78423248e1b1ca9c81dd0f2500b609081fd003600344dd80230b6e001401487bf139e42444e288c30b2a32344078975136246349ec836702ba) (q (ReplayFast.packedGroup 6 0xfc414e83bb24460482729c3c3246139461c8906a9c970da46e34e338786219c4349199101e462c0e08200813701b404d4e2b88ca47226fcc46b1e193776031932691ff1d8c47f4dd380c64972192c3850649218e0248f8c834f17f40d347bd87f21ef2252c4a510c5280e13e8fa483b307647a149558766280a337c66f12a91bbe3778dd29bb7122c9394dcda48238aa6e4c25326e93706ada8dc08d8b0f0436246698cd255126d8c03d287536b61ef91ac9b1b0e14a354d7586fe464a3b5c5fb0ed61ee2697c8c12332505a559c2f70e6d2a5e1f782dc95234efc30749438456089c4a14a639c6623024cfc3d1133d29660718e9294a702645464a4d82620b92520c3f9077928f69bf82c329bd288638390e680430e3c0104a1d807a35d49294a0985da4a3a4ffc06d24ba439495e90d89397165495149bd87b237a46e249a98e723c4a4d1c36905da55924cfc6f92b99266640788c3084908a62f192328133089c114809893170f448a3495181aa25424c2c2e112a125c61ed897092ff0f143e549718f7e3bda4b3c3db07ae28f24afca6907ba289a4a8c63f01ea394a4a5c38527c902661fc8098928755cc1c2835c9267203c4618e06923717dca78491584b60064015891502de0bc48014915871e095247fc22704560fd4a0e48bd87864aac94048598bba508a2a1c22704520fdc2a146518bca1ec2326c5a30c1d191e43788a308490bc60b182f08b0b51e42c2463f8bce392a2e7c18120a116162c283e907de0fb450b89ef133e27d49ec880d2332466ca4989668b0b08a411583cb077a17246c6808a8a87043416a452188d6474a227c52b02950e1e29b855686b7168c8b042f182d225c2145d03d20761eac81c425b8732095212bcdc9270506e61ea83d7144104562968df881cf1d4c1a0402787b20f6c4e540218c8e18fc00c80210056194408a85930b6a16ac2d985430876113c07381b904ae262c4b88019005605d42ed81690882376c80e8027085618744c285cd0dee137a12bc1150b6a16ac2d980e70b2606e431f801908761944015854302ea176c0b180210c8e113c12d40278c9a009c12b425b8c9a009c7fa8ff71b9a11547fc82578c2a51620dcc11f003200ac0ba8225149a25fc54b81650a6e06e41e285571fda0c0c0ea41b9952e14dc4bf8a4d0042191c2278019005605d41e28165044e08942ab8fed1fde3fdc181864500c61a4c9868f2281cf045431f80190b6610ec01585b502ea089407381b912fe2a444a18ff51e623fb406a83b8837304542da802b0b66006401080bb0c8e16ac227863f087605d411281b912e205a412b41b9844a06e40b2825784ae3fdc22d8ff484af3aec75c8eb108b23afc3c487831d6e0c0c76041b9926602349dc411584ae006401581b902de096c1e28169293204541458ffa822b05a41038021004e24549ec880d2332045417883d112cd0a2e93e8599101a466414542f1845208ac07b8ddd1b5a57ca145c5db28e652b44a88e6d1565096e12d85db0c3617e4a4c891a84b700ac00c81b902de095c2ed825b1e36257a12dc25b0bb60a2c06a8f1b13790a2e0b0811f01ce3cc212dc5db0fc63c6c4cf40e78032009c07387e3070d06e62ed8f1b04b608a411594ad0c36173c14581b9070a41c4178835b07e252ec1de893b07a200221adca8d0c9a191c0108027144e1c5408e870702023f2a178c28b07b2095c1e085db1e36096c0dc838506b60084a3986470c3647b42ef85cf045208ac013909d213215942b19043041a42948cc835710ce52ec1de8403022a0f44a9682f086b7176ca3994ad06b506e614585db295a51cc12b81b906b72acc1e285db28e6186c2ef861f295a0f9ca5d85270a4106e62ed94731e3652b432386510eea00ac01081b923da3e5c85d90d50ad64122145c5db1e360a2c2ed8f1b04ae096c00c802b02ee52aa145c3991331096e1b3825b2976095c2ed8647044e08a4010822b28e6186c2e783bd23da0f444e8828b016e16141ad800903ae25444a1844102d23fda2c2c019004200ac0dc817703dd096e1b385db0032008401583a90f4a05dca4b861f04b607ba290c52112963a2c9ec45219d1a12cc4ac895127b21e5c29b90fa864b068c982425784ae0d9c2ed9473295a298c2ed861b0bf2187c2ef832514b214dc4d483e70f2e0064015817703de05ec1068823118e149c5294325803200840158971036205d49564257804200ac12b8971064626a4a4b8a590362060c2cc90488647176c78d42578bb6095c78d89a884af176c3238021005619441039473295a296412b8a63070a29043ba81b90ea6063c827425b83720d5c38e879284af176c323802128e629648f6909908824aa452642558d9251fa07ec3c5290503ae290861e8013047c1138019004208ac1128027065e00244e8825501d61ce407e825706460d6c192832901ce075c7a68f4f0176114c33286cb1eba1ad412d88d500024df2192c25713dd0c8e12b80eb0e720954112832513dd095e12a89d11e5603f412a811f044e0064010822b004e02ec45e811504aa08ac11380eb01fa047c00c8021017622f412b8229044e0fc416a4257844a047ca9a825701f203dc4d142579f720c0c7d940fd84aa0a2c4e840eb84aa2744113822501d61b2414840eb93fe002412a858511fe047c1d48647044e006401080270176) (ReplayFast.packedGroup 6 0x8be1e6814b020a0aa45154189893a4faa05ed001025641fc84980bd219a4f7c9de84951eca430c0c490d5045e3b94140804d12f908be020812d039601946db808f21d21f849078d910f0a42920c4c041263e3b940968065031209fc85281dd1afd02f6800812b20fe424c020866d017a435424c931f1dca04cc0c4827f214a07741808435087612f40298f65045e20a441687f1259621120c4d31f1dca1a6c94187830f120cbc87490a503ba216a05ed001025641fc0c4909304820afc7728281009a02f215fc593011204cc23b81cb15e62b2413f81f48483400402082be8313010412090d503120afe229849d09063b9486181cb00ca13bc7d38f748313090486a82bf1dca0a040c49101207e430a15fc11f0a16010404484770396052c04b82d10fc243849078f928483047c2858499263e3b940a582d127a2438486186610c15088632290a483bb073c0e490d525ca4002095c03d212502960eb9000807b00f486180a51dca0b8c85a818921ba04ac7e3824121ca0b040ee811f02720b947b241dd85c642d40528ee5007a430c0958fc7048243942d790cd03124374026848500f208b4129822103ba11d486a412b814a3b9401e90c305c642d40c490dd0b5e433415f932d02564c722d7c0a51dca00f486182e3216a062486e86870cba16bc7948fc68b5f0294772803d21860b8c85a8189009a121403c822d04a625f409e913d05190b8e17185af21990b8e1718fc7014a3b9401e90c3106a4394a14845309224e3c86e483585c63f1c0528ee5007a430c34688351af63d94023813926e6437424888ce906b00f486180a51dca01e4229846b241643722d7c2e31f8e01140528ee5007a430c9de8ddb21ba439408d8825241e233446a89ff2656413c237843721a90b8e0528ee5007a430c03c82e3219a13a498490dc85c702947728069007a430c6ed90e505c64972219cddb21c9029601e90c3006e029485a85af21ba20d423690cd277a10cc7e348358b5e437405290b50cce00dc01e90c308663f1c9de90cd02663cac55090e5098620d2219c127086516be05290b50cce00dc031868708e616bc47b8f2d0d33438487286258e324332052c03700c600f486180a521ba1974343862524ba4cb48728fc72852114c23f8f2d2199189601b8833119a483c31294011f26114c7b282d121c1029601b8063007a430c24180a50d323f1c15f88790fc21f7c90788cd1f260964870862305a208cc7b24699807a430c9de9429219a3cac87240a5807a430c241866d0d32018c0528fc7277a50a486690e5026611dc92e90d5106e3604abd92cb2002366482740a591c2435423b80a52199238601e90c309061a6401b957b209e36cc349c789214910ce15f84331f26438434990dd0e2e1c7487290cd08da3c32349c68708e626c416246458f124352219c063104a20b446692cb24ba4cb443c90e521ba11b4144c71b2199029601e90c3277a3f1c0c493df22963a3c470403d851200f40528ee5006e118422d8465219a42d486a93df25ca3d94800812d0f123b9485281c90e364c8487240a5807a114c144869300e2029485a804508aa115c86690d508664ae4852864510661e6e90793c90f0643a2322c2590f364eac15c8fc7209e01cc9a09250814b00f42298289009a58aa01ec28900e21914772803d219a029485a892327be43847b2934f1eba2092052c2890c8a3b9401e90cd094610cc21f80a51e9919163228f6321993dd6870871721c9191601b828909de04cc87286450fc2483c7ab4f63806e0a247b188251ed33e4c38e90e09ec701c47aec8cd24ba238638d90e4851301c486e865d1eba238477280371e5a36c414490cc91c343747ae8693007a43346c488e09ebb4374349822d04a6114c233845f08b2118c77290cd216a435421988e1009a0884a008073104a3f1c466879a91c3437411682531eca0a24229846708b2118c77290b521aa10cc02384d51cd20882144cf650cba1a4c03882891dca00dc31288cd04ce0b147e382b90276032c08b807b209e3e8c96d46258cba4b72144c65d26d608c646693af265a3f1a01ec69309e23f1c01e90dd0cba369c6c488d3275e3d9201ec4f11f8e01cc01e8f65275e04e4412826f216a1274168937921c20a243308f93214a0104118900106064f6c874403d89de43946bd90b51ad212f401e882911c21c5c31290e0807b00f47abcf93106b1c5c87044338d2604fc09e8f651f8e00f43cd8835086620cc25e90b5241e35a408d90dc814b02948008f558aa2153c874878321a902963498071123e20cc43f9339014a49fa467c8cf1e9a01d492880bb21aa075c7a14f4da1863d3414492b921aa3d3e2c68f9718e93d3682790a505c622e27a5d20f04dd3d0e2a7900083bb01e411682530312121486e80bd0176197447b828d03ba01b48274f2b82663c3632292771ba52a0613c82ab212641fc9648a811f8d3bde34291ab0a9e234c800925910c619d6878904e8ad319d42b48f6515364002770c1cb038a400454d904e9da31d7417b835e889b1e3c22687949d9f149c30f400780720534003818d0fc20252760c017002606d2758c14f067206fc0c94e9383f2273c1dd412187e254b40904e8b98be32146418b7d126724cc6cb4e65853a4d92134d32509c504861f8829d05aa09a41e88121139e07e4732412187a2))) (q (ReplayFast.packedGroup 6 0x430c852822701d6439402f86ab01120a548808fc7024e13c40ee90cd092643520f3d093015e430c0328685044e017c22980350cf6046c85281e71eca00cc096942f0126438496588d90d5a43a40c586fb1ad5079e861808900be1aac0f3904f038607f425784d527fd07f6342805f08a6124c6f390cd21c24b8452241e7806a015c54d8fc7024e077486a81db2485077686186850112017c22986ab006a164c0e784af012e1354965818b0313236435690e881d71a1402f8453006a03ac86a81cf244a234c46c9259259643c427f8d95209e03247e3411b84ee3d7a075c05f092628ca057c0af2125032654d8f64815f017c23f90cd015e120486a86a708a62574113803500ae073c0e290a5209e054c6c28349005e09d48fb8a0d2a4d02be02f847f219a120486a86a708a600d405790a5212625740e2904f1b0a0d242c18275286e4672057c05f08fe433424090d508a6073c4ae9092811f04ac839406f80ae490a02fc03500ae47bc37e843a80bb04ac83f4035806a424a02ccf95219901068fc907e806b017486e805f1f8e01048398035011e430c02c855d00de43540578497219a03ac064907f220240fa064c463019103ae231827920fe032696b927e80df00d402090730cf6497a02cc04120e619ec01a925f011e430c01a804120e619ec02c805f1f8e017486e90d508c602bc24b90cd27fe01bc1418279214a41fc47286b5209e0324469406fa1ba430c86a84630d0a4004075904f1f2e01bc0e0888311b21ab4874831b03de2de2075c24f049a01cc70a80eb27020f3411287910e860c5472086fb0e1a485c066c11704260332075d0d5016603ac0fe40c9816a09e405b92c720fd02be02080c8811f00d4020821520e500d6020907300be3f1c02e90011dca00d4047811b218602bc22993ea815f41fc77290dd03ba0624057869f21c90776772907f00c6077486e411b9dca023c83f806300ba4374800803508ce046c0eed0cd02664fea08dc05d21ba119c047907f00c6400401a804120e607740f390e111ea50bc46c812d0235079e800803500b2017486e95a12b9643520eec05d21ba017c7e3804120e6400401a808f20fe02bc87286570e324382057c68700c6016416088f71f12195c7b290e109b60aac528408f80ba43748008035008241cc05790e10cae07748728681011e430c233942f00ca1ac4099812d11b2433408dcf652596509c99a90d4811f017486e81dd21ca1a0405790e10cae0104839805f1f8e4004353811b03121ac486688d92596023a0eec0af21c2017486e804120e6017c7e3900122021a8413b90a50392079c861811b031207720f3c4670d0a4b847b5418988fe0cb2057c04120e6017c7e3805d21ba400405790e5220209dc85281c90e32433423c895c815f017486e804120e602bc96588d9031250648664189aaf257b2057c05d21ba010483980592002023c86681e72bda5684861845321aa019499a408f88f204cc2778d99012e430c82781c927de4292020c05f1f8e017486e90010082023c0c490e10ce602bc46a920f2802379c7b240af9dca437412080af2185090601e907f21ba08b4353811b05121a9c03e8227220250dc16986d3052a0d1c8f6876b0e290626772803d20fe4374020822d1f2620b490792cb11aa02bc86186a702364b3c49b8681209e4394880953d286d046e229832c815f119c31e408f807a41fc86e811b241e235404782852185023e03e939080bf062402f8ee5090a125c047405f8312114c057907300ba437402f8127286a09047b28de721c10a2699490e4831302bc839803d20fe4004020818921c23e4c90788d500ba437411782858cba1a14357424180ba43740579073200201047c9882d259600f483f88791b324fe423d904f218635f486a4189815e41cc01e907f00ba4374800804103120b0c87286a10572197433982d11eca048c0639401143a20b425e92cb0872004c026827123ee3b9414a8d990692413a0c4c03d20fe112c7b28189045f47e486141898d0a197416890e126f63e4a057d0010cf602bc01d80351eca3b9410a90c309e2433424b88d0815f19ec02c8e1503123b94117827900ee35dc0579388845f0624772867b00ba437483f932d10661fbc10a90c309e2433424b921111a212f4ac18f64842b19ec2c741898cf6016402e90dd2002049c0a681c9037a4294827818920fe4cb441b92cb2c4258620c4c34904ee4fbc0409283015f430c35080ae829b05342298189218611fc0eec95d21990626093942f09fe13c434c414d94e241fc093921123f2430ca1784f121c2134c866405da1260174861848327a241fc01e80c9a7d641ca02ec05d1f8e032405e90cc819301747ca40bd8e3602be27f90e4811f430c27890cc80bb400405e807b00e601fc03e904f1dca430c83f9093006a017405790d5093246948748693006a0c146d0808f219902f605e90730192435424c93ea811f07749ef8f65025a023c3f2885d06ea43b2064d2192186424c05e907303123b9470a93dd20fe40040e5803500c6164c70b80af24ca1194827855d0ac2157c04a87df119a374c872828900c602543ef88cd25ce0cbc6c582b9262e085410987170576106c111805901e6142c275822f050a07d40da92c7029a052c8ea80d101922182117c8cd1b160ae49c983a3079a08bc8fd8e3f29c9) (q (ReplayFast.packedGroup 6 0x1249a990d51f2e075c921403580be433401990b51c2a022401c846d006a413c030806f20e64f544b2940b214a01f487481c314ce198c04887e123c210bc26184c521c222fc7b2406f806a413c02f90cd010a01bc8524085806642d42368f9d0fc2483c027c033216a00e49f04035800e157434d8081006a47b486140359c2a02044b29073208242940a98033216a017c866846d00720224113843f00ca2dbc2b48f651f8e299c0278035012612a43f081db0319017e003869b006642d40428ee50072017c229849f091243548618f9700ca410404090a52506073c19780950fca21741b990ed0802424a02fc0851dca001c2ae8033216a385448890c308b6017c86a878321d202bc82780c920e6259403e80bd1f8d032601990b500721a4c4138f9c815f017c86a878321d202147728033216a001c2ae89112186116c38e8e1520820204852896520e60c0c4208c5880bf02147728033216a001c2ae89112186116c38e90e1044e38547cb9041010242944b2805f039e41cc7e38da901910216003855d094a128c9a990d518923e5a03ac78521d1001e003806f806642d43c4878521aa01662a690e8806b433409480f3006642d4236808900e9001e01990b5006a3b94003805900de4334533846d00eb0524579406f80b23f1c003805f817a08ba02cc007006a3b9401990b51c2a01f4880896521ca41cc02c90cd277a430c22d806500bd016688090e509de08ba003c0351dca42941138033216a38542298059218612342448085260e43548668965065e073c839806f212635ec0998f65152a2a6c02787df209e07cc3fe8061000e064a037c033216a3b940e790cd14ce2a543f288b121da18242d44059806a3b940328453006642d470a805900fa44044b290e520e6017e34584431e9621fa02ccfc700b200d47728453214a142c24f90d5039e019401990b50072385c27b84fd2126049c54a854d0fc21f7c87491e1241e4964a05834b20e6188c7d3944b0a8a251a01ac22700ee0124aac80351892054c43184a3092200bc08390cd1f2a430a01ac0772ab21a6c8fa83f11c2a4e548398049044e00cc85a835f05ea00bc01a84530946124486690c309e23f1c06580579af63d9201ac4a521aa00cc85a822f087e115c2c68c748067385401a805700663b9403790c300be4374972849d1ad243549ed90e900ea41fc34d93950206280c03b828104e247d483990cd214a02fc624800d155a0c0c22e8f971a2901d6849806f006a017c86e92e521aa00cc772849d00ea31247cb858d209e00f483993d51b92429203ac05f21ba00cc7728287011d017e03a907300663b9402f8497219a126c86a845300de430c3428035015e234c92c90f109e2413c7e3812b20fe089c54d8d891ec902be03a90730cba017c229806f254a430a03ac05f00663b9401a807521d20c84a0580b702e501d602f845300de430c34280331dca126c86a8075209e43c444188d90d5901d60198ee500be125c866806f2186385403a80af20fe09e4a0686a1207d02be0198ee500be00d40a981d7105e43a432c807508a601bc41890c280df00cc772848500bd00ce03790dd01d6413c01990c301064862019c03500de4374057907327aa429402b80eb209e4b9486a81cf044a11940a68fc7153600147b280c5006636543f087ef27d64ffc24a84bd219a04bc06c414d815e41cc03790dd1c2a00d402b80eb209e368c83f92e521aa11949ea90a5039e424c1338127287220da075c03500de437497290d5015e41cc9ea90a5039e02240bd81f301d6430c2c68f9702fa41fc13d8b7881d700d403790dd0cda015c241843a815f01bc86e80af21864f4402e40af806a01bc86e92e521aa11940328037015e413c0e280950fc21f7c907925921e21a2c7ab90e4815f04ac83f8227006a01bc86e92e521aa03ac25e80370112015c0a99041010242940178dab015e03143f090e90fde4f6c24a90cd1f2a089c54d90931eca3a9c06c40eb806a01bc86e80570cda10f2057c665006e36ac181941280df00d402f845301d641fc05790c30d0a01bc0c590e9029a124c86a818920e60dc446481cf038a234c852904f24b202041a48a3b243d062603793fe829b01bc866814d27fe41ca037c0eb20fe02bc861806f219a053483981e700fa3e520a6c0eb20fe02bc8618d65212501be02f8453006a124c26a84d321aa3d94870814d20e636a40dd81c500de413a0a6c05f092610c4075907f011200d402b81e70236007c04081f302e103ae02f8453006a1a1c075814d0fc21f7c9079259031207f4249847f09aa134c86a90c31eca4384878934f209e076483941fd831205343ef88cd058a0ae40758089006a015c0fe90730632359c84994b1265a05dcac692ef1f8d07f60a692cb11b21a1c02f8453259d06260a692cb11b2017c229803503163694874414d811e03ac02f8453006a0c648498ddd1eca4ffc26a8173219a06eca2040eba126017c22990a50d56022401a80eb1eca053483f82930d0e26dc6ee90732596502c0c4414d8066017c22980af21860194a1a907303ce01f40408fc7209e070c0a640eb80be114c01a81fd01d602be04280ae83fb1aac04490a520fe0a4c4db9073044a502c8748659013615dc0eed04f15363f1a075d0c3214a03ac0f3807d01023f1c8278127038607740fe90d481d7) (ReplayFast.packedGroup 6 0x4cb44fe8ddd1f8e3b847b2403f80023b94031800521ba1a1c01990b5007200d470b843f09c212b401f88d311b23a8c45588cd24b24b2c82790a5265a0d2c04981e11f1e3f1a01fc005009e4372000c035000a437401990b5007e41fc00090cd094243549248001219a001486e803f20fe1a1c021400180024384849803f20fe00f4839804b000a43743438033216a56742748f651f8e04e415592a08003001486e803f20fe1a1c8498035006642d432d86b10aee23544698fc723c201cc65c8f65275e04e406590c309164334888800125ee028a01fc035000a437401990b51c2a01dc01f867f0d0a430c245848f219a4354024804521c2130c1dc907304f24e2433c8058808b001486e8035007e1a14861848f21aa1a048728033216a153487487410afd00fe01f8035006642d400290dd0cb61ac48e984bd00864334261959d21c23d94022848f218613c47e3937325920aac8394045806642d400290dd007e196c3588043219a23548f0920f21aa1534874806f04de41ca021c033216a23544699259006a128424590d5218615342a790f121d2400482781d7123e054c4179072807f00d400290dd006642d401f80451eca41cc13c94a321c2010c26190cd0942122c09f90d51dee430a021c033216a001486e865b007e3d94022907304f2528c87086b111aa010c800940b21d200d42a686df21aa1b3c24784a121ca430c86691011f2900d602e909311b24b2c46988cd00ae430c01990b5006a3b9401c800521ba21e47e39429065a43943538f8b20fd015e02b8033216a00d47728039000a437432d8e1700ca1a1447c84e1235606ec86a88d511a623648f0925925961a3c1a58093096615742f4853721ea16e43fd90cd0f0e185c446805f099a04b4849405f8dba1e7a02bd0a5006642d401a8ee5000a437470b805d11b2015c86192cb1e92413c32a879280bb00cc85a800521ba196c95286b300aa430a02bc4e11155015600290dd0d0e010201ac057006a41fc03b8055262a40048498033216a15448748787214a50b4876405580aa430c01a907f04f241cc00290dd006642d48d58f4b11a9015e00290dd00aa430c342803520fe00cc85a90d500ae09e4839854f2356400446a88d3123e496433a4057a1aa015401990b51e9e31247a14049806642d40248f4280ab010401ac03521c2001486e8033216a196c84980552186477c8728625000a43743438033216a196c6d388d32b3a08c47b24055825641cc849804b000a43743438033216a01747e3805500ae25f47b2959d2199017601990b5000a437432d84e900d2433447b843280ab01e40959073006a4384849804b000a43743438033216a196ca1490e511ee4cac000806d11a6474c82788cd097a2a047b2959d086e433486a813d0a9e029405d4035825641cc0258225000a43743438033216a196c35888d511a647844668cb91eca015486180570506424c852932d21fa3f1c82781391536494401a900080af001486e8033216a56c40fd8139219a424c2748fc680ab00cc85a800521ba1a1c32d86b111aa478465c8f6511a608c4849404f806618cc85a400783be37f2002c00720fe023c0028ee50cde3a646b64005800a429401990b5009e153403a404f84420016003907f00c600cc85a80391c2e013c8398055000a20cc41b91e12596220c6d7809521aa06ec0e481c32002413c0a988f3105e430c874927f0cc617a421784b30a9206ba02ac033216a00e4003907f08b611c423690c321aa433447993bd00aa413a002c00720fe018c01990b50072001443a887b24b21fa46d78095012643540dd81c3023e017c82788f3218649fc2ae92c6800b013c839800720fe018c01990b500720014861805d209e23cc04190d5241a153486690e900de188c32f825900ae4382037c033216a10bc2a784c3098a400487085d31ec9017600290c3000e41fc01990b500724eac314868d085e439438b90e1098643349de8055a12636cc7e34005809e41cc003907f00c600cc85a80391c2a22e46c592e7209e0ae41978005110a1fa40378095012640040dd811f00aa054c0ba8313063e017402fcfc7024e424a02ec07b019a0092002c00720fe4b9c1988d8b1172013c839927f000a438438b90e51ba6424a002c5e900c600cc85a80390446385c32f842f0a6e12cc00288b30fc21f546d7857080af001c83f87172436424a002c4b30bd2413c1128033216a106470b853711661f542b8854f2002015c02a87cd018a03ec0028fc680af14ec0a888c6809f0174003c033216a001c140827b04fe3b948399093214a00e4027845b08e211b486190d5219a23cc9de904f1f8e070ca22879b0fc1013e02f9001006642d4003827b20e6199c1408ee5007209fc8529093044e013c86180651b623d9404287e1241e3e4c02b90e1219a1c5c81f4085806642d401c88791f3a077202bc033216a001c13d907305023b9401c8f68809f015c3f0920f000e09ec8398281009e3b9202bc05f200200cc85a800705023b9401c827f214a424c13d9073044e21e47ce8fc7209e4ef454d80572199017e01990b5000e0a04772803904fe4294849827b20e607243e9882d259651147e3806f21864ef4866805f08da1fca037c45b1ed5001e003900100663d5485a405fa19a3b940999092806b153c86a4007800e157401a8ee5094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253448e8c4d0bea06ac4a94079835e4aa403c8ecf152501e60dd81af2552023428a8281137e149c62680790bea167c4e140798832106c78a916d00f2456a0f4c419083642ec8568449240e18dc0098438835f08541119119044617dca7881af255207a210ac2230bee53c40d792a904ce07a6a4c821503d209e448e892f0a1a08ca133c223035e4aa4473874f290e5264133841f0836107410a85970bd215b473c932e842b08544a2426792a607a454c425984b226e2111c1af0c3e088c954853104cd088e11181af0c3d088e0d783230a164aa4a5485310446249c1ed81e68357167c0d5426784ce2a7a140c3d903cd09fe351832c84271e5c20f841d042509ee2ed861a84cf07a44ad4241a56e16243b2832c8447088c4dc41e781ee079a111c1e9123906be0d782410b2617dc2da8267009e088a13cc3d707b22692133c1e904cd09de1eb823a84eb1d3c2b642718276501a0f4c51b03d109be20c841b011a11f212dd3a70aa906be0d7825b0b6a164c11194a900ae268212dc5b50b26096c0f44267a55252a4500425ba552146c1108980835f1e5c2f9841f083a1fec44d85b5035e52a44b44079809a01e405d4259846628ba0d5c5ed03561054af142558f2e107c20e85eb0fd63232124c19d153109062c985b50442265211dc3c306de4ccc6cb42338202079a118c5a5044108be1b688bc84571da44d742278b6652b2112c7390aad088620c841f0441088e20c841f122e08860b191152501085628881e8842739ec2f787ea83fb04ec454856e83f7176402141e98832107489a8e7e83cf106c20e85f123fa083a0f2c41f08361d4c2ba41e1883e10742e08823041907761708e3883b30f64318862b1202206c4348d61041a4bfcaa441d787863a32092c41f083a17044118817041e049410141b9a89e21820d7c5930832107c0b185548357107c20d81830add069639c8f90831b0f3c3a48e9a8313178c437817d914618320bcc073043d05d60ba916908b645ea0bac47308ce45620b8d19911fa28f20b7c2ef2099054e05c8151a3ba25fa0a6c29d00c639ac26e413f9b2e442c1a0413b883a107c3e7413387e253d2096d097213e116484c412b8bb61e1c3c087a3075250aa093cc930f7e322a08dc6591c49040e16980cb1c8903ee2ed8d7121de10d2075c3e50a2e370a06ed5f11185033637c872481932d1c68b40c58b6a3c6a05ec16902c62e8a01ac65d0d5d00260048034815f002474940a5801229b2051c0091e1502660048a86812f00244f9409580120372049c0090e65023e00481a4810b0024475407d8012289203dc009143501d600486ec80e70024506406f80121ada036c0090ed901a6004835480cb0024375406380121c32030c00913cd017e004876680bb00240d540598012276a02ac00913ad012e0048744805f00244e7402b801205e2013c0090ca50086004802e80330eac3ce8736801301543108055122a016402a8009004e008400c802b0456089402583cf02e25742025c019005605bc178899f0786089c7f88dcf1fde28444f787bf231a285c406804b013227d44f482ed29f501664cf89f8804f096c02a402180420952004c055133e1614004802700b20f541ed809914f501662c2802714d20f8452940278372257a004c585001223fc02c83db004e259c2a1895880b324ec54683e707ca26cc2a18a2680af17e4027404b87ea012a02ac99f13a1013e2ed94c2809748f43b191bf128501261e089bc808b179c71b40438bf2149c30e404187ee21aa01fc23b1b7100f639386d30e5100d6088810f005e0694aa140338d920036149804b051900161a9834d0779000600290dd006642d400084592186114c02a865b1072001486e8033216a00042398ee508d6433422c90c3006a41cc849804b1bb601e423790d508a600f42c0904f13fe41fc3538d9d04f20cb472793b7017e00340908248807b001486e8033216a00042398ee508b2430c2299354806b00f4852800108a600cc85a800521ba1164861805508de43542398ee5006a077c0f2904f2002492c41288cd2756010201ac00108a600cc85a800521ba11ac8668459218611cc772807909f23d94849800521ba00cc85a800108e63b9423590cd08b2430c6ed90e508a6196c01a403d800a437401990b5000211cc772846b219a11648618ddb21ca01e423790d508a6196c0f484f921263d94a2e9073006b08cc01e882920fe210c353955f065a3f1a000d093007e41fc0008ee5006642d401c804311b24b2c43c8fc700fa00d40028049219a12ac25881330d4e0112024c0011dca00cc85a80390086236496588791f8e001486e88d523c21a3c25e920f009232e41378f6520e604ec028928a8093142c01f907f00023b9401990b50072010c46c92cb10f23f1c03e800521ba23548f0868f11a6496411380351c2e4384297871921ca1a0402490c3090e43542a6854f21d24004338804f025a3d949438a9b09ad013e02188d5006642d42a7900100023b9401c88d9259621e47e3920f007e41fc1138097152a3b848528f650236512c8394049807201941a5809309f613d429b812d27ad0116049806123da16048274043800a1ad486e403f806642d400290dd0cb650940008ee5006642d401c800521ba196c79690cd006a00fc861848721aa00f4839822500c6234c46c88cd2596) (ReplayFast.packedGroup 6 0x6341bb85e105ca27c453c8e890b8601bc97d89ab04fe290a1bbc2e514b50dd69a28841079e1d242e285c30de21b9c55b806907621cdc3da870f00b10dce0c6831b031a16542d08a5b15320e449d643718b2a0b969ec81691022227c1724355831a2ad42ca8a19083e2a7474c87390aae29921a6c7650eb6009a110c18d0b460882112c2a3011d06361128043031a2ae43cb841f083a1fec44d834d14be3a64509434d8086284c54e873906950896021818d0bde2ae20c6c043069a2a241f78355155e06342cc8d9f13210636021834d15120fbc9d98043031a29dc1aa8aaf14be4f64ac7880d06e2271a0c6c043069a2a241e5841f031a3a6c1128a5e869b010c1b989c707b20d5455785ed06ea29dc0c68a5f27b220348cc820d24720d3451b437586ea010c1aa8aaf06e6271c2f6958f04fe297c2c985990e921e3c1c8899086eb010c1aa8aaf06e6271c2f6841f08361d3c3b1834114ed0dce021806f1d12284a1b8c5e9083e106c20e91e3114e15bc0bd85d50ada03cc3a78dd90a110d561aa8043153a284a1aac0430ec217ec3dc83ef151248f453b87391e261d2452f43538e161eea0eec3d703b90d361fc804305ba2abc0c794cd14ed0d2e20c841f02d215621a3c5fd00ba087a1a0c18f1b8a10542ba407d8d8e1e4c03e923686631d3c774431b8b460c6a197c5a113710cb62d1897a8647106420f85588643168c4ca8a97063716544c6431992c216744e141e1a47228a20c9c00f0016107c20e83d90ff6078443381930672101218ac59515690c4e042821a83d3107c20e87eb07ce07a2182c59512a50c0e2ca89c28603165454241d9883e10743e781d883fb07f43d842f18a560512172c419083e1552171c419083e49bc30742d387aa2a42168c41f083a179c83642c5883610742f1850085871d842fd87bd11ce2692160c70f13590afe40188f10ea90aae1cb85b713110aa6287860c852b0424082802084ff107c20d827e84b7106420f841d04b50a26084951484eb107c20e860f04ea23041d087fa850b106420f841d1ce641b213ac41f083a2a441d2906c82df0dec0b7426f8f7e10120f2ce570a1103ee22890c4811305ec46d40438112010ca4b80fb293e2ad20d2c1690aa903ee04480fb0bda079414a81a504de060c4ca426f8086022407d81e5052a17b40d2818f20e229f20d2c0430832107c20d856f115222740d2855283cb010c95485970b322a7c4c094ed1506293cac78a6e81f7010c95480fb137209bc2cc9493130103ee04480fb0086165c0f2826f81f6010c20d841d1af209bc76641e5939a48b41548dee8113010c20c841f0f2e0a242f582ab113602240f28597050a09c42aa855302f61d4c0ae81690e723b344d7911f135507962f58797027622a402192a913723b340bd828503ca1664537948d1301022614485eb0f2e04ec40d82ab101a010c95483e7140a02244c08dc527b229bca698a4e81130f9c14485eb0f2e04ec40d8a050556226c44380fb0086106420f841b0b2e11f414282710aaa02240bd818f0e9e057413a839703d50a263cb80fb0086525c20d841d0bde04ec44a85030a0203cc3818707146a0fac8f9947081f7142c95480fb052a2a7ca4b92a9153217ac1444295a93e010a07dc50b0086176c98880fb0a1a580455540fb8a16176c30e85f901f618742ef82898c3e164ca63879700860a24138807907d20dfca45874f02f65042144c7970832107c20e88b304e2227c3a9855502c625da07dc50b0086525c4e1828901f509d6021897702d20ddc4b940fba98e2632021d49700864aa420f841b083a29fc542859701f625ec13a8a8f0f2e17ac14a89b5291a29ac3a99330852b010c07d897b052a525c5428275151e17ac3cb92a914fe165c20c841f083610743e782850556222415f4295808603ec4bd92a914fe145414a42bf82f6063c44d847d14d6155404483852bc109d602182bf136a53bc2859497150a4aa453f859704ea040451483f929e650ac154c7030e9e0aa213ad49700862a1415f89b50bda53bc28592a914fe165c20f841b083a140c108889714d61f5413a8c50857f010ca77850b292e2a149548a7f0b2e106c20e88db26de09be0bd80f3076903ee0219497150a058c20c92a914fe165c20f855511360aac54788a1111606eca778d830a1609bc49e8a831df204ac2948a6b149205cc07d836b20290aae20f841d0f2e17ac3fd42a9883e106c20e85e90a0254642b64271883e106c1384295a97624f2144c3e70be61e5c20f841d0b82078440b81811b2e29d48c88a5a850b1e5c2f58078850335c46c7879e83cf0f8c11941b9883e106c20e81e701ee17c41d281b88447537c0fec4f326fd01e620f841b03f9010e03c94bb00f2010c111822084ff063c6e284150add099e39282318e82018a0d7d3a112e5010e03c81af130e14a42ec841f083a53140218a61132a25842ef87970ff61f3c406881b22ea541c9bf42238b26526203cc1af00f2164c10a85b50442261a10ad2a90357149c2ec86f70dfa18742e68e612ba6137a029c05325a101e603c8ecf035507a60f085671ac106ae0d792a915262a8c2cb81e880f301e40d785f5035631344a689bf0bb618642858280835717d49548c4d130e3c6c0ce85c50b16162413f935680f301e42fc81af255231341188a9280f306bc9548079128a)) (q (ReplayFast.packedGroup 6 0x205c10180d10402079c242845300f204ec46186110a16208c0dc855d000606342f3807903ca04ec46186110372377c0d74003823e050c0c685e700f2003c005800301e6083c1058ee707be07044008090835f06bc54b893c842705742c9818d0bce01e41ec84052316083c1b381cd02f603cc0f88145122d079e0f381e987a21f8c21a95b50cee1e820f3c18d0b4228020d7c193035e256a0dcc0791c3608ac0f481b9031a0c6c2c985e700f2107c20e85c10276208c43888c30c22079c1ec918b080a04940bd8367060a07c405980b11e0d079e0c681b903ce084c18d422b837206340f3822b063507a60dc818d03ce0c6c0f4822b8786084e41f830083d305740c685e700f2107c20e8201101a386c3fd41e783260c540c641e580f2386a0dcc18d00f20b442f3860f1186203c44e88c1114e064c318841f0c56106c0dc827f2b221d5447688e927b218c420c841f0c4e1cfc2a941b980f2063420d8377268a21041428e851d2a120426c41af831a145c0dc419380f2107c20e818d2a5624042f281e7102e07940ae8201073a1ebc3a78193035e0e5c3cb906d0b261fec44d878f0e720c8a0f2c193035e0e5c0c685e500f2107c20e952b0f2e41b42c9881b0fea079412b832e83cb064c0d787f503ca107c20e818d2a56240403c87970bca41b43a78d610f5e0c0c1f0822a83cb064c0d78397031a107c20e80790f2e17948368593131106be03c841f083a0634a9589010bca06bc3d7874f03ca064c3cb906d0b26079c40b93d90b4225cc4c0838b131106be0f2819303ce205c0c6841f083a01e43cb85e520da0f9c1f283e112c225bc4bb837f06364f640d68769035d07960c6841f083a01e43cb85e50b4641b20c9c18d0bca01e420f841d0f2e41b40c9832d031a179403c841f083a54ac46186110a161e5c836859310d224041e183db24c210143d8874f06ce1c0c0f0c78f0f261c943a081d98d7201620c9c18d0bca01e420f841d2a56230c30881e7102e21a40dd81e104260f0c1ed9175080e064c09881e51239064e0c6841f083a54ac480926100f21e5c2f2906d078607a40c9880503b107960f2841f083a0634a95807907b621a41e18405135e0da44cd89ab299608dc4d04213831a179403c841f083a54ac46186111036240411189b483cb06342f28079083e1074a95879720da206c0f2817b0346462c18141e5883e10740c6952b00f217941ed81e7102e46340ae8869078610141b3879720da164c0f741e1831a107c20e80790f2e1794836859303ce205ca95886903ca066c1098217066e01e40f0421383ca0fcc0cd818d00f2107c20e952b1186084c212893c842706342f28079083e1074a9588c30c22079c40b886912020f0c1ed9261080a45d4203874f06ce04c49e293d9126907960c685e500f2107c20e952b118618443cb906d0b26079c40b886903ca1094289893d127225141e183db080a463412a836702ba254c490819d283d07960c685e500f2107c20e952b1186184428582130a2607945118a6f021a43ca0f2c18d0bca01e420f841d2a56230c3088513042609540f28a290c962a120f2c18d00f209541f0841f083a1e5c2f2906d0b26079c40b952b10d20f0c202918d06ce05749f9824903dd07861098a2880db01b4959407983c201e40f2881703ce204444f8259031a18c420c841f0c4e1f041aa890d11d208cc532873f07720c842a94233831a0b941a585a106421ce4b028a9e83cf063420f841d0f2e17942e041e580f24f640f28a6510821be450c41e5831a107420f85e50f2e1fec44693d903c21064b0081e50c120dcc2d181e709921b74420949312e5079e4c383b914a907960c6841d083e17943cb87fb1136106412d855302c61ce454e949312d1078603c8259031a2a3c3cb85e503c22a1418081e504e21d4c53541e5883a107c3fd889b101a106412d93d90aa605740b18a490e7225ec1e78e4683c3107420f87fb101a078412d93d902c629241dc897a83c3063419693d90772292203cc18d0bc60dc412c81e500f207841d2823283c309643d4837103ca1f0448588e3031a079c0f0837506060b944d541e78866206c1ba880f085d07860c6862f04fe37141a08609103e079c3eb8689058901e620f841d0b82208c03c8a9705ba26d41fc81e080f3107420f85c1104610cc6e289b5292606344b08319030e01e2219c9c3150a48eca49898c83cb1ea420d841d2232239c078806f0ebe1c0c3608431086604ec44a81e4886718ac313841b0f82243c46b86af1cf910c68f6845100fe17521a0c18d0bc2107c20d834086e309641b8442fa7b2296a20ac78d0d822acc0134371831a0ed45358a9706ea29d41b88a42876b1d8c97d85cb04f24acc914870f0e160164877802684f30bdcae04259831a1efc12c83d507ae0f641da83d507ae0f6413c89af157e288a13cd1bf0ec61f2413c43b5939a28fc53e835525be088408889951b1a56ec5564259831a1efc11083b504b226541dc8a6505ca4f642d08811153e227c1a587391ba227921dcc5b1249e21043a4839100b21d943c74259876a08ce16e83f9075244643b0818d06ea534411982e527b2164c30485a11022096444f86c72aae0d2a119c18d1356287c52a850f04650ed60c687bf06aa0ed41b983b914164f6454e88110e72227c1a543b9876a16540c643b586ea) (q (ReplayFast.packedGroup 6 0xcbc3df8137157e332209bc257008a0cbc3df8cc9001e0cbc12b83150a2e0b3409b917484af011419787bf001e29e42e182c904ae53c412dcd5d0022075c6194257801e0b2428b8a9d04b60b4474c82571aba57a4619831901aa278212bc739076a095c68d8f131a69095e1e1825b0a2e035473f827110260b844c287f904ad0dc6744806885932a7453c85c90df20f44164898b053a0fdc33c886b24f21cc40a642c986e2357418c82c919f50dcea948e7e86e3239c078872d0e1e1c2c3a38026868303e4716432f801e351c1a0832f183a003c6a38cb314f2170ca788ce70c7e206c407897f1d323432197c00f1a8e0cbc1a0cd4f19660f4437c8a9d1d323a243a08d0d029a25fc1828ce6865f2afc0788ce70e061c3c38585e301f232cc7168a9d078a012c686432d84b633246478bed193a0ed491c83c11bd232a206ec5a108561834a4884ce808b003c1a080dd008a3c645f6404581ba011437b8341001e0cbc1ed832d1882145c1e184252bae2304465870311fa21c493084050e9e0d9c0998ca906d2210464e432d862a145c196432f81ba0114072ccc910b2239c078872d0e1e1c2c37e802681bb1f8c02240b9a382262c33c83d10dee470c028829d03ee03941fb93a510d62c5439880630dde009a022c341001e011419782cd1982037405c432d8f520cb2197c34106e201161a0800f008a0d52114c0692bfd011600785170df20f4474c8e89153a0f0c3a0814d008a01bc18c8228808b0cbc28e8c2b19e60f0c022432f865e0b846798bfb01aa108a1b8c00f0a2e575c38186f913be433a1aac0ed059a3d9a1a0c3411a8e1f8c65943418682003a1a5c0f9078a38b21a0c42506732304461880f111e0cde2f180d50f96495c45b84b30742152a197c25b110238e46154003a576000a196ccc90786576a191c3d91d190c861bd93a084431b241cc92d50f2a08843c9431b8d4a1dd2050c25f014254ea18ccd4f05c233ea18acc8f05c232ca182cf6f10190c0e28e895086030d9c3ca427184e233ca172c42b0995091e1ed824685c709fc14242d181ee03e45fd42cd81aa3302164ce7f01aa54a2162c6c90f190b0e1ed83d51a7900461ed83d91865000e0018010857f000c3e34285800618d213fc0030fa109d600187cc84e33a345fd425b87b20f5c5fd4259991e39ec6644257a5622fea12ac781018508de06a851b0b4a16f2072c3f703ee1bec1e6829d1b764e746f880e5046d0926143872880e70bd4039422992e233ec1eb8228848f0f5c67d423780c6392476d423387ae2304465883b10e23db4164422b9c920b340da4221a7d21a9412e8774842716d4a5641fd8bb603120f3c7070a1e52120f2c75f13a5078640d881d074e215caa7400f801e52a4584405580aa1ca20dcc6c91df209741c1828d27d200cc979910e835f04047d7400f801e2d4c58481af167a0dd41da8a9d164e26a459941af8796003c5a983ef251a2bda007c00f16a21efc59e83cb16123a6437c8a9d164e51542088739078a4f640b48b330766204417682af109a50520c8c5e50a1e0266259923902021c1c8d04091aa9648ea007c091167a02640c8800f159a06bc1eb891b1631026604c85ef16a50246048872b15c5064604c85e316a102660488ae303222d443958b3d03722d4c0078acd07f602641e78b2706de246c58c83d7117906e60488ae303222d442ed81b9018a2b320dcc19116a20244571872b167a0f6c0d7cef901fa2c9a0abc157010206d20c9c06305b5064658487e31696143c58486f90c22230c40793d910822c9a0c6c50f0e0e3e6a0a1d4bf0f621844307874f0e06142c2c981e081232c24a54809116a104a614e83f90e261f248e7938d0e6a1a9403291c2812304a458c809116120a741fc87130f9252946f991cf01e61a948f68143167a139cacc414387f250ca09dd1dd22c504a610382b90202049608c8fc881232d4c048801b163103ee3a4840e81232d4c07d8b2729122cf40b493d91b8e20341b38369012103ee74c8b0881230b2c599407991fa07f2007c5b51b05002e35184308007000c0c9800f151e08844ca818d0bc6107c20e8355077229949ec800b1019010e1238e548007000c46d804311cd002e0f287fa8007000c0c6800b060602440c98003139a003c4da83c300f20b0c91e83d7135e1014203836d06d20b844b089ab1336268448e8237299502460c98003139a01e40c6886f1146178c8b189bf29a20ea416e400b8006002c04889c28017000c00789b5032601e40c686310016107c315841b0bc22b4c13a88c11186229c407856f2b22463419c82bf0321024600182e513560f3c03c818d2212000c00789b50326273491e89af07aa0b944d583c300f2106420f88c31196203c44e8871231a154c202815d0e720d9c19383b105b9010e03c841b01f5003ea49818d0bc602440078079031a010c20f841b083a41b41428e951d0a120454b85b88123003c0c98079031a26540b185e305c5000e0c680790006386c168400380f2106c8628079083242dc0c685e700f2079409d88c30c22142c20e841f0b82208c0dc81e7090a000c1ce83c3041e03cc7738129029206ba007c19306420632001c1e7090a06342f3807903ca04ec46186110a16107420f85c1102e21c441182030402034400183d9024a084a001c18d0bce107420f81e50b82) (ReplayFast.packedGroup 6 0x384c9ec40b9860a02e47448a9d01ca1d0427a832308362cec5898add03222d0220dc7bf163a2b9c709848a86470c147448a9d0e8213d453c85c501ca0c8c5908b3b16262d041f285e30a1e1c1c9ec880d101e23f446187b30c1a1d3c8b98c72864702e41828e89153a1d0427a87390f7e2cac7899523166d0c1630183231d321f8c37c8a9d01ca108c2f28517060a135426981190a663f0c2d686c708364f640b4880d10263eac8cc818b26fe3eec60d84c70269106e6858c0303223332182c7e30646145c21185e514f2171c2e185c51d32039474486f9060a16c40ce91732a5e16243a7834d083610fc15086db0e061ecc48287d70a0e140407c84b319c90c1628b85e5060a3f3482383c501aa342a1a5c70706950c165d08bb717260c144bf442381723a2454e874109ea3a6407287e30646352cae287c1093633ac486880d1026237c8f188910846178ca2988b7099a1c1421686e089f3168471044f79b1a1b1c19244e785da0584aa0434188f611bc782432381721efc74c87e31d122a74072874109ea0d0408c830307823ddc67b832317fd0c0e68f8c0d0606335a1a0c0b91d122a743a084f514f2171c2e287391d32039437c87e30f7e145c27385b122e654bc1a682a10db61c0c27b83c10bc63c4c69c834119c113de68f8cd70bc603e41e18e2c89cf1ce40b995230832139c27b81650b463fcc3c38ffa89ef3c4c5d944e79a3e139c5d544f585820d4c01344f38d8e04d2277c5a714b913ae3638d8c89d312cc080879889cf178c83a430385c20c0a26fc1010885136e2fe819d02f1135e080956289ab04647df84d381ee03e45fa44a98e9212a2267c04d095d132e39086b9004d12a61939399248512964dd934a89471d2c3608794893b0f541eb8b1089030a8401343378d461a5c257420b886a19dc6e0415f933245d206cc163179502e674c80b901b22c842f193d9101e230c8b187e3167503660af8abb017203640af85e322c64f64407886906861b1c3f184851b1a2cc20afc0b902be2b641058b2b0036128a105c7e305ba2c941fc850f161e07be080959882bf02e488c8b2b01ca1f8c587818d164902e624080d90b5a07bc28b85e30c22230c40788c123c6466405c8c0301ee4d241058e6d19fe05ec24d85fb02bd02e60f785170bc6184446088c3101e223c19b8d0b2232344407580b9199912261708ee282bf1dcc829815f0b1907be0f784819576109215fc3d501f907be0f78f19084a230c4078e7f0fc6301a0f7c4251186203c73f91190fc6347c07580e50911059e93e8baa82bf1c0c21f850681b3127406c8b391642144c82240d9893a07bc25284810bc612a41ec80fd01b20d0c2898ac9064a2cba06cc3d910ce21a48cc880f2316083c8ba918d00ce031c0b3815f0a1e144c06c8941057e1fb2254c51315bd120624e81ef094a142c2fe848110d20d0c53c8a9d090a07a42e285b1033a16242c5952f28b61ddc7318b2e8903203c2898480894b144c59141ef893a12942f38611118246648c588cb10e2230c40793d902f60f0c8c6954902ba12a41b381bf03de2b12252c49d208a1292255cabb0c2112a62d8857a894b2b642f18611118223f488c8b2b1cf6128e0728b0e893f4f64601449d8a2e180c3f184388343162c2c381a12441126e9ec8d1089331794a73449782c62e8224ac94b0d923632248d3d91a1109060ce85fd0481010614e804089172cac0b4918c891339fc66844879a9625fc688448582e615ec80141578a3a055a241c5a316c512069ec8b2288cf119c24084591dbd120685e84731db1119e85490af08ce3b5a23fc3c127b20da49e7447d82d23462232d2391625117614e8a4085af0b5c57644438bce565a1d2c443074a4b12225d183206615448ae44438c86192496244398a66433a148c29127fe12b2192caad23f20c9221bc3db1182232c5ba887104dd10ce1de864305f510c62878aca885f17149cf42b58db6009a121c2431c5e0ad2211c0f919d5016e060805a883f45bc6fc869122a110761ed841b87ca57da20cc40717660da45d5440f8a3e14746a94245848a0ac20bcc3f702f1101e1b6836f1a0d0e9617d8e5e82eb05d470443778a7a1cda1a1c3c110ed0cbe37c91c2865b0bd443543198a1e2d3a0f3c3e30202079a18ac3e503cd0b5e1b48aee85932a7453c877b29c1096ea4e8010842b2a7400886f907963a6420881d78766188426e41578bce1f6c31f40c58686488c03182d6808b168c5e74011808a085402294a9001e055c0628cb3002233040eb8bec818b01142ed800f04b60314a548c41062a0b342ed82c919822e2473f8813102222444268ef90372133464e8ca90dba05843cf873913450b26a548cb284b701140ab94a90bb632cc06294a91df233245c48c9d07b608ea0abc00f008a52a416680ed12360b2402294a90bb603c40359310829b0db41b78d02826f055c16a4045808a053409b4257a982206a0a6c7e3198d04de0228d4d001e356c06a8e7f102614443fc881919f208f466380e587a21be454e8e890e820532022c00f008a04dc3f194d1079e039412b8cb30f7e08a46644257862a32cc3df832c81cb1f8c65987bf01c904de022800f065e1efc12b80ed059a04dc164825b04531c4c3dd94f10b861f243af875904520b4602c90ee8593003c138c11905a23c9a09bc04504ae)))) (q (q (ReplayFast.packedGroup 6 0xb24662439fa2320e7c88c84830b5a1b1c06b853981fa334468f85218b46265a1cfc5ad172e2f2c73d86c71202035c1cf448387ae0f6c67b442d87862a42137c36d0a71083628785131a81034e06981ef1a96179467283e5176e000c28987071a8216b436380d70b46058c6858173206a365c1e2880d102223f4426889f0f661d3c34187930f160d9c39c81d5061e156c32e80370a4107be287800281af1d2492788410f161d9402c40d38006446491e83750bc601742878c1b1a4e342c05cc5a3155101762878bb68007000c06987bf0172017406b8bff041a2e7206bc0d30172017406b81ef041b168c2f3823883df0dd42d190c917e5035e16e83a9135a48f45c8837503de2e3a069c0b900ba2e4c5fa85e7085902e6001805d01a61efc10680d70b4602e206bc20d0a86035a05cc7bf01722e3206bc0d716d10836106826f0905150e2f38eaa89071d842fd8375090513a63639556890748e4274881b073f53045d2420d873e1d842a185930b4e120c363820d0f15150e2f1823889bf178c306439fa47a2d7c4d682dd06ea0ea45ae81ef82e63c4c0b487391ff21c643d040d380ba034c0f7826f8bce48e48cc88c10b4618320f7c05d01a607bca8785a30c1a230c40785ae83df01740f780d2841b1d1c2d441ef8b460dd48648c0281a72d845db80d303222ef2069c5fb16c21d842744003873e09bc1ec85e703de137c2ae86111182230c4659199101e21c410680d305fe000a069c2ff1739000e1ec85e7172e25b424c86112b32230446188cb2332203c438820d231a45d4498814f00ce3ac401d80d3000509be1cf81ef09be01745ad8bff0bca09ba1cfc1ef00ba137ca8786111186203c9ec839e85ff0f0c8c681bf2a9107be2a182ff03dd16be2de859f9d322f9a2a1c4df0a860174a878a630c21150e02e84df2a1e184446088fd1cf630820f7c4df00ba150c0f78b65031a2da22c4c01b1795150e26f805d0b11137e2cf84df0b5e2e5c91e827319b9137e26f859f0bce1844461880f250216bc26f859f07b2179c30888c1233208340bd88cb10e2478c2fd8761247a26b45c88703068612cc5c78501268a10fc2a145af8b3e07bc26f422f87aa08ba2cfc4df00ba16bc91e89ad06ea0b741d490cf0e321e8439c8be51e262f8a26fc05d09be2fd42f38b930c2223048cc923b247a336226fc5af247a017426f85e30c2223048cc859f24762f9a2decd97180516be54e8e890b531d0427a459fa472303a26fcb6107c6137a2c8cd97192d035e2f185a30471017606b805d22321efc05c8b8d0bc61616011823881731efc05c85e3068f0d1c74c85a30c1a14ee461880f0786059e6cb8166868f1be474c858f06672eac27c8bc484732bac306405da232035c02e8239172e0bfe2f1826f95d6184211cc5e30c22230446188fd101e39ec06c918c80bb446406b823900ba02e211cc2390bc6458c461880f25022dfa11cc5e3031a458c461880f25022e320adcaeb0c9901761e8911901ae178c8b188c11186232c40788710df201749408b9d078646348ba879707b6126413780d10e9e0d9c159829710be0bfc1998b8f235e2e4202ec6f90bc6458c461880f07a20634940918d22ea057406882b105662df411c83b707660a7c1a3805d02b60a5229cc3c32795036e47e91e307ca1c1c3d985010e9e52f206bc0db01ae178c2d18a8b1a16131e74c8cb081af036c06b85e3085b168c545839f999a0b8e74c8c8a81af036c88c85fd01ae144417140d781ae44642fe82e38b4612cc2f1860d1516230446188fd23c6223c65b8c9707ca1c1ca9587b31082140429a874f0dba10fca578587085603fe2d68cae81af446474c86f9153a1ce42c795f90bc6183454580d71182344496f91e30e0e161206bc4b30bc6183454588c11186228c6888a4719fe23f48f1880f113a058c0ff927d07ca1c1ca9587b30a9a156c06b80d3073e14e429d875101fe131c21686d105c5163e29793b481b7036c2c6c5111709036e5c99119177a1e5c38380da81bf00bc15940db8bc62edc2599523175a17f42c680d1170a3a6406f80db174201741028219101a03cca53458d87ba2e1437c83d11d322a741598ba10e720ac414b82ed078a05a4116885f10920c322c5ce871cf516265db8b9316c2079c5de458581e615322c1c50f16751606927874b004d152eaba93468623022c18883ba872702dc365839287471ca439286b90746152c38a45778a661ca22bacad115ce581c59b4571a8660ecc1e486212a35159e2b38b1c8ad305cc8014349a76e4cfc1a4858c809b013421e4567a4722b9a2b0c6fb283515362f194948a970a8471a439387260a4a055c08b01560c4636e95b6855b0c4415645498b864b622a1c5c50b21123e9498588891b123424795d48a53347c06a81ff175514561478fcf23ed144605c80c30a221e1c54e45118172030c74480b907920e2c1ca84af27a61be454e85c50b8613743a087850b0e0a84013869f0e4112be3ad84ae895b07d40c584ac895f1d943bd8510894f129c28a84ae86471e4c19187948a2b0134af3451180ca1e82281d3cd0b0d13f60e18eae836f06dc7578ed5039a3b720e7cef5200e073c0e68eb489f73f5485d44d5a3d24a542c644d38e4e00f438a448b9bce12c2211c5e7142a18fa20dc5a117290c8e33c834c81733a643f180b8860b) (q (ReplayFast.packedGroup 6 0x16b406b4635835a253a17fc2ff0bfa3f040014443805e0cba17fc2ff0886000c0728b588b0b19cc33b87088887000ca7e82ff08861614001444388861efc17f800301ca2e1400183eb12ae2daa313d3d9170114f629e95c088870bfc30b84430a222b0478c8b8488870bfc00184430b0b03945c644438a1e000c1f38db508861c0c49480f305b247e427f90c485ff000ca7e863505fe1614288861701da191406a86270b4608dc7ad85ad1851189e17f87bf0c4d191657387bf15b918d600194fd0c6a179c321c51d20e918f6388935c8c6b0bfc2c286170a2218c2319c1731e6118c658187bf161918be2ec8ad4899f1c44267462b820e042c01046298706097405a93f68b0b000c17f94fd0c2e161407286270f7e2fc2313c00301ca2f9a2c2c0030c56189c3df85e729fa143c2c246278c56000ca7e8cb7000618ac31385e70c5220348cc923b270605ec6518769064205cc0b1850f0c1a3fe429795f88c53164492788410de201642d180630d72183428587268c4f179ca7e88c111864664407923b194632dc3b4938302f60c842c842ff8006185c31582ff17ce2bac29c42ff8bce458c46088c311964664407887105fe179c4609199247653f465b8ca305960dec31341c7878618a47199549101a071c6de462b81ca000a314d18d078638cc0e695488c4f232c43888c3101e23048cc859105ff0bfc8c54625a50232da311c585196d185ea4480028c13143c52e45a98bce02e22a1c8c111864664407923b1b2e3252277c80f0835139e287887c885f23048cc923b1959106e6cb8be28697365c65042ad9182230c8cc880f247605266cb8d0681df03441564047828e052402380ee862b03cc18a40a38a161ca2001c003152e0d2c00180a3172e33dc2f2947919a2168c395945517f22aa466e40a380060d2ca3c80a3173a335c2d1872b28aa2ffc67085e71551028e001834b0146106c3108b6c88370d2c288800328f203b40b985811e1d028e2f2800328f20d2c05181d70e56515420d8b950bf62e3a20dc41b0bca10bc306851917ee336c05e8e01199d10be46091991912466c5f0434b80062a5c1a5842f0a223314217834b00060f2c2888b0d0a3a008c2118bf107da4a34622442f89ce0d2c21785a900061cac61783e30bce2f2c2a180a328f213bc5548d1e8b532f2c2d380a31aa5150e2f38a5d1516060468f91911a7110be00194cf00061cac1a580a303ae2fc42d4842f0a8614645e2442f87c6179c2d494790c1206042178aa91a311826a2a86088c174bac91d46098bce143c91c842723321c0c46089290c1a169c69945879c26365a281c50f2c1110c62878a8a884f179c213434b80060d2c21894790a06161c1e5851117d60fb49468c3e8b0f14442f28b87194e02e464d4503a8aa000a218c34b0f52000c0eb80a3170e075ca3c872b0bca168c2188beb0b46075ca3c85e502c613bc7008c9a89df51542898d2c88633aac5458c06885f1464277428b8a0605cc145440d8a321474582434b800651e4217840d0a2217945c0834b15811036287840d085e1794218448395fe168c545443180060f2c1f6928d0a2241d4574440d885e144400185e528f21034241851d086110362178511081910be00185e50e56075c217840d0a1e120e04c8b58814716b4051442f8e92493c420838b0baa016436487650f1910362d1850f0bca2a2c259870719022f8a0ebc3cb153a1be474c858f03ae2a743a093d30b8617147448e9907964a34206951b09061e1c1508587085e1a7c0134607a5d6466a2fdc51909f117de6cb8c9a8bb303547b345898bc604ea131c8c123c611e206fc58916d101961af8361076e0bd417b826504c6019406f45d587961d244208e9927660e2c2e9c3b10dc9140e3a4838b0f1d10be9e992670b8a170c281842e8b8f2fc474c8c0c8837168c20d45a98b4616845e24589934e3032247c48f0b0d133e35d872681471b1c297858f12521bc42be80a3014a133c21e45838a9a3d9a2c0c0d515f9153606a8b0c8a73178c8b1451599c2581c5ff44e7952e000a257c1bf1b25129e1b68f228933145c2c1448387a212ba207c40f16910d263df849884db0d2413644798a1e15321f0c3c509cd0c7e18f920881f70e2c07d40e787c2039a1ddc7bf12e90cbe1e8832e81cb3a6407242158a22085213cc75d04f1025e1f880968157047c05542ada39a0a741f583bb07920ab2223c5ef0f59028e36980a2882f0f6472d439f8b2a105a15ec59d2a09039e0c380e683df0fdc76d40d983760af2069c4791e59000e0f7800301b2034c1cf86070c121efc2898bbf1aa6446491e8375184634b45548d12873f07bc00180d90a26178c5df8ced073e308c91c9199118219321cfcced0bc644646a98e7b120e228c32640d981a6111c3df800303de145c2d686c701ae03641cf8bcb19ee347c91c83c11036203c0b3439f8006145c285839f0a222c1a06cc1ef01b2000c2858ae1073e30ba223c1ef01b2034c001850b0a2e16b436380d7088e120c25385390b122e5a253cb6517f2148461744478b5a1b1c06b8485073f1b1c2d685fb0ec21ed43c58793247a0b0438585810736129c05a844723b24ffc28a4319a3ba1932164c7bf0a2e0c6206cc1ef0bfa034c00191190b5a0e7c30487bf17961b1c06c80d7231a05cc68f881106de202c80b81d302f6) (ReplayFast.packedGroup 6 0x2afc6f1412980da05bc0948be700da047c1058262825301b408f816f04c600cc1e8811f1c3204a474c834a82df08940b7426380060d52105c59d0a3a1784697860c82df047c07685d8825304a422e406d80da0dd4019406d80da000c0b7820b074217841e4420b841600ca115c5ff07f6490446d936f03ee0f2c5038d87059e0d12105d36f01e617fc90e870304c505be019800302de082c114834a841734340b0856882df533c019415ba5f60dfca458d750ec648a44f185cb07561a843e4870b022638f42c684150b7253fc05a89c0820f23044619199101e05ba036c06d080e120c0198003020e0044596859d2c0e2b740fb83fb0bfe236c9208de1045637aa083c033020e01bc36086f50cfa163c10541078066000c0ad83f91c920a741e69365294a041c057802f2b4628aa0adc1b304e6056c0c3905089070f1c019440780da00cc0018225080d056e66c815b181d09ce2878272880f121c1d084830bc2167430788c3101e101cb0385bd09831c4c4fd4487802224cc5904483874217842ce860f1186203c20388c1114e0d2c0c3859d0bc201bc47386f50e9e163c2b98d9708823422203cd9719fd0fae6cb8c00844b5274019416fa4720faa036c16f00660d4c3a6806d14f105be0b78033000655a41d085e10b3a183c461880f044a16742f0860f1186203c46091991cca03cc0868d9b0b790e862c4814882df00cc0b79569237e0d2e2f0859d0c1e230c4078d97069505be001816e8697300c0ad8ccc8587179c5319162844b365c59041ff8a6e49f40ff8163074105be29c88c3101e55a40a4cd971a19037e0048c5e806700cc1ff800301be047c28e80110c92276206fc0df0066000c0a4816f0786332470388cb10e243dc656416f81be00cc0018149199217842ce860f1186203c0b7834a8293089474c8407058617842ce860f1186203c21683d502910b0e1618482844b121c26085e10b3a089430744c1838e30cc1cec2ef07e607dc435829f079a397c1ce4487890e13042f0859d0c1e23044619199101e578c27785150a760434090453b9b2e303228acd97165513be6cb8cd68983348c2c48d96890f0f5c24185e10b3a14ec307448381fa348a112c22511850a2e1378ca8844b203c0b7d18d02ba05ba06fc0330b46120a04bc86f1146458a019c0df051632dc001809701be00441458b411d321674a90851d0c1a230c407848680130e0c12e8033001224ac11293f48793167430788c3057b203c2c8416f8e9205ba145c003012e037c00895210b3a183c21788c281bf025c14580de81df061c0c18c1681bf037c076858281bf0f24001860301be0fb49d9928d1d15037e15e82150b3a178428e956928f203bc06f42bd80060af400743a18aaa0e844f542bd9c0e230c4078d97165616748a091910ae905960b282bc8517025c395828a885f2274407859d0a6e058c0ff952b09821552145c00306aa0a2c21780ed0c5d10be0018355079217942ce860f118223f464688c3101e0a2ca458adb01aa07fa1aac00f042a0d52139cc1d04e634a21cec37b0e9239749cc805f011e4f12156c8c3101e365c1568c0c81df167430788c3101e38340ad842f055a0e7428a80ef0405133e5458cd287d7365c6044259821a4d3410b4097800609641f580e51966381c46088c311fa203c2c88cb7191a328c04b93451082171413c805887d70fac267810d28aa085c3109471075a4d32267c0e52bd24eeca2a864d0953230c2a184ee85170f9c70642598006180c145872b04b2353c2ce84cf196d0966145872b0c060964703859d1182230c47e880f191a133c6518c8b0b2255b41bd83cf05de1d3c2548dbe899f3a6437c858f02e616e452b425985161caca9084cf04b21932267c6031d321be4686858f2b8605cc2dc81612079096646088fd04b10a2eaf4828b0b5e51542678e070b3a230c28a880f02b6365c2e344cf8b46133a2d7cc2119d6056c6a7428b8b5e0a2c70388c11186466447e880f13ba32346cb8c011d322f92145c5af03660a2c60e85cf1a510a2e301861717f60f942d1816329422754381874f125216e414546178c9a23044619199101e466c6cb8d031d3232a22d7d4550c2e381c46088c32332203c4ee85ae8c2f515460e8ce70c9a23040b890948b1b1e4c1af835d0d921ae471e44cf9a7a581c619415b87c6383206bc58f099e00f43788059069a1d043c5400382b6035c00180e5170d12be1b7858c894f219c8cc8e7082b7035c2538511095e000c0ad87bf29fa3312257c617094e144406b8cb0894f035c001815b29fa12bc3df83c30b464a0440691990c8630bc1fb810d25be4bb469c817b094d190e2f3923b231634e40bd8769131e31fa257c00301ae185c0728cb0838f0f0c2f383d9038e183c54884af062d188e6cb8d0a82b7000c07280d70c2e32c42f1815a8b1b0db4680448395d62d1217fc5e502b50b266cb8c0681af185c24180d7000653f417f82c90931120e17f8511000653f42418b8d0906185c06b87bf05fe1632241c48305fe144400194fd0c86178c311464385fe144406b800329fa18c42f286428907000c17f851129fa120c2a685e3208d120e17f8511000617949dd90750905192e1b588a48c93230c4078e7e84c7178c131916281af143c06b45ada9ee2bb206bc2ff0a2203b42ec82ff0c06433c24285330d8e))) (q (ReplayFast.packedGroup 6 0xdca0f2c70f03c9084615e8057057a08445ac8ef917022e142ed94731df214c45b5820b17062e345c482278ea639da108cef90bb62a0c1139473170e2d6415482c5173e2e8c5d384b30202143410842c59706563c5c442bd857a2e2ca4d8b9b057a2e2c3958b67060a3a645d442bd857a03945c542bd97362eec5e482bd058a2eec1da8bd117163a6437c8ba902e64f640b4880d102e478c1648acf05c23fc2164c7970b1e2f0c25987070bde231c28685370a0a500c5e642bd97760af4162cbb117163a6454e89a917510af65b38bc9076a2f4415e8acf047a37b45d482bf9036203c4bf42bd97163a6437c8ba90b1e05cc5e181e902d2544a09bc13710d50aa65c78b912b1e2e62138c57b1fe5098e8ae917f08e23c5a01fc3d10dfe00fa117ca73045d096e14e83f10659095625d8158847f3bcc8a98f02847305a45d0422f8d3e47e416c422b81aa2b020adc06d0066000c0ad837511ce1d3c09485f7101a229c46d817b125a33020d7c6c1071e08fc8f5415b80da00cc00181af0366056c0e9837502e6258a0adc3750452056a112d4cf00d9056e6158cf30b0e346a0a4c1490c19041e0ad806d04561784083818711ce1d3c70382bd1181041e1158107035e00cc1128d268457041c0d78033000634d41178d4682b7041c0d78033000606cc11c815a820f041c1e3806c820f06bc0368033000608ac08382550b3a17844998d011a160f0c25782d284ab34d468d82bf1a8d08ae0d78003036600cc115823983a64142115cd35185616a468d41d3830e060c60941af876a01b20adcd47038e30aa07dc3c506d63c8a036c06d0066000c07d87bf1aba16741e181af1a3e3a64077815b1a7106be6cb8811113e331454e87392a99059674c80ee81f7000c019806d044a0bfc6ae406d80da00cc07d9141098d03ee07d859d0bc201b4019872b1a96342c545850b1a16188c406885301ce349c408889f2a9a1ce454e820b18d50536151802081f701b401980030e56351a036c03300da03eca3c8c1a81f701b407d859d0066060c74c80ef28f2349c29b8d4b07be1d4c516406d81f600cc0368c1b185e0b24603880d10a651540738c1280db00cc07d859d000657a40368d4b1a3e51540b08e011a7101b61f389dd2c06206c685880f00da17da07dc0032bd200cc6a38c2b0b46058ca2a8d351c02346c05ace99198102261b783c1080500ce0198097000602242f0859d0a1e08e2044c37502e608a41da83ff02c6053405a85a3231a2044405808903a502d600881b301f63fcc7ec85a70736071460880b51d5d00ce287809700661efc00181af0b3a178430688c3101e05941ff862482cb000c0198097035e16742f087bf153a0d1c74c873902c906be28787bf19921efc1ff8011153a0d1c74c87390b7618142ab8d2282b70db44c94149a5d22302083d43f0455025e08380970e56239c078870b00060dd41b895c30292178416241498bc60d12083c0970452000c0838149002216742f08097093218341ba82628293025c08383c7293a03b400181490b3a096ca2a81b320923d1412a81af01aa2b840ad425584aa1f220d7c119035e160212dc59d0bc205ec0c3818313c610c4600414984b6003c07682cd291209c2083c09706ea000c0838097299e05242f0859d04520aa20ffc1870306303a0a4cc1d1a5205242f3860a81f7143c07d415b8b3a178430688c3113a203c0ff88c0820f025c001860302b6041a1a5c50f1d55056e17783f50ec618b41bd87c90b721632083c1070bc61d8c91487c90e06056c2ce82a98552098e46088c32332203c2de8a0507c6365c666415b983a109c673410787ea180cab4815a81f7178c26781070c19025e1318003012e1caca9080fb196e167421784e6858b140c2c8420b8d920e0c3938729007a1bc402f878d0e8215fc9f440fb8006098c04b872b1965025e1318003012e32dc65980fb04162f9a15ec8a72365082e1f38ca30ea62dea07dcbe701de277415e881a81df0f3c3a4884106f60bbc37886e70dca017c16240b980be1e3204bc3cb000657a410580970a9a03b4310948b03663d140778c40812f000caf4820b0c06515407d80972bd230cc69e80b91a45082e1e580030c42522c620820b27661d241c585d31081082e105834a86ab201c325434b8b3a1e5c20d84a91022205c306889f0a6e058c25f85c081f751549dd8749071603ec2ea93ff0d921e542dc848d2181098e13180031d3250fca9095c3068a143c30688c3101e10bc24d434588623432156c187027d05960b2851d070e2caa0b2c5e10c1a230c407851502ca14a2131c003055a098a167c3b32a350ab62ce8a9d01ca3a6439c806d0516082c68889c919d50a2e1c38c0284171674105406d8b3a039474c95e92ad2005c285860d1182230c8cc88a7101e0a2c036853a851727741f582738ea6061c8d94017aad22a743a080e51d3229e42e485c307a21be406692cd0e523a74a8d83a30d2a0ecc00b83a484c71be474c817301ca57a4301821502c6163c0f485b90b4640dc81082630986041c2674263a06e4084261860c8417060c1f38608812f167428782ad0c1901b691d95a5140900ce105806d0066000c13191bf044a0a2c2f1809684c7071c5f6822595d6381a105c03302530d4c53c8a9d0b863a241b887410f6a1c3c013406d806601b4094811f02df) (q (ReplayFast.packedGroup 6 0x36c0ea8d1d1a2e4a040b1821083ab00dc06d86f90b1e0752108c5a50856540c40841d583d206ec0b98a9d06de05840bf8ff507061e143c38ffd1ff611bc63b417f8376514206dc0370fc600dc1e881b901b60e24a3282cf0821036e01b8e9901b504fe164945f22e9036e01b81b90df204fc3cb80e50b1e2a7453c87390b8a084420e80db19d2343c6958d491a8a0f1417681690bde12cc383850d071610ac6a685b1048205fc08092890a0a1f1444a890d1096223c1d388df061a132414d86610dc1036e10880370df229e42e2858f01ca06e409f81d502fe036c68e8cd51a0a345c383838b074a348206dc03701ca04fc108841d153a1ce437c879707a20f0406d8d3706d20bb40b482210615075601b86f90b1e039409f85f303a9084601b86f914f2170c2c780e5037204fc8d3832502fe17bc1f3821119d2343c6a48d4d047704041bd4211806e1be409f858f037217bc0728a790b86469c0bf81d583aa347466a82111a2d075601b80e501b60c1467a40af8242042c22180af04b505fe60f817f1859061601386bd1c6105fe06d8c0a827f00dc094813f17a2524c6a8413f806e1f8c09f4175aa3a065c14a413f806e3a6407281291a4a036c6af4037806e1b8c01b947902ea00dc65a8749108203bc1ba86e70de232ac6659281101a229c09f8cc7249e0d3402c86b90f4e1e320baccc3006e06e41c48175196904fe2f5827281f7181c940402b80561a9416c4037806e1bdc29592cd188500de01b9493196a06ec0ba8cc281330e1490940698bba1bdc3cf874129a20ea437e835300d24b040134037813200dc39596010372327c6558bef06d60bb40c083df07ea04fc07d8e1f197a1d3c2c984e8806f2e2c64f8cb5013232ac17683d506de0f049ec880d2332214c1aa82ad19961e5c073885f198e0a5c01b810d07ee0b549b392ec806f327c1e08b8b27b220341ea82ed0f2e217c429836f04763c4c39d873d0e720c245078c4319221b2414d829905760cf419f817f030a1d3c3a8878b050a164c13f803703a90ab688c88e7198e1d3c156435597160dc45f740e781ce061c2cc835484cf1b9c3788059069a14f212ed19b1c46268a04cd4550132310a09ec5dd0dee14ac37e82670f3d026604c825d07061b24314820b05264fa409e87951cce16e204cc099041614ac0dc841b1969026620a8383041614ac0dc852f0a1602641449523240e426465e8441198d026604c8cd502c205cc7f9409997de330c2f98098880f05cc203441b86de327a20ac3b51995101e0b08ff087f302c48d443f58b4a03ea1f5c741211d0f368cc8e3a8793166479143a388062a9443443a186de46dc04443718be248ec65540db82ea0f4437c81b90b1e04a453c8a9d0b8a170c39c8371074237dc06d83a287174d6c44c82c481b71e5c6fb81690966036c5fe8cdf1346212416683a519f1036e2f784b30e0e0e2c2d88241182a309c4d1850d01b621221c5c5ef09661e5c1e0838b05da268c1a28849109e355442f8891052e4654164438b896634c469d842b07150e962d88241848254721d1c3c11a7e3564176836902d210ac1858849109e214444888650592156406885bf27810e868d38325186a309c618879702d210ac259838b8a6e0b34a1e437186e20e2c19283a084231c1c259821087433c4c9ec8e1319bd0e2e3cb93d9101a46642599239059a33e21b8c30519f90886424885110be1f6414b9195040905d60dc817506e208a41108cab193e332c1c8874907721e5c9718cc728ee32f2110c37102ea08a4a1081b9078232ac66582ed0f2e08845f78217225205ec663875310e6215442b83a712060a5c1d0935a844332ac1b4822919960bf49ec880d23324e0c9bf80f3188605ec05894cb0d920e6431e8d67044216c419195330c720942110c3990d92028411085b72bd63bf41c543a18e06260a1c5cd31031e3552015c3530f9253c42e1802a86e305d40dc80ef193e5334665879727b2203425982cd09ee331a1a3c0b10d9254da0bacc9103720d1c1b88c9f07221d249718cbd2b8e10ac8598c4301621b24a9d91e91de210040ba4371868e06e417e8cab06d2310c05894cb0d920e64a9d8d6723d23bf465e837125c50d1e0dc8347071603bc64f41eb820a02c401081ea87170f5c665830517de469ca91951f0bbe331c079837b8e0e12cc3cb81690a6e0b343e7880d1136240444a82050f66141428484c50ac615521b8c5b709590d1e64883b519560dc45f788db11ce05ec3a7834706e721cc0b4910310a90dc6182834786ea327a12cc29d04b10d163cb85370fd64d6a12cc2170c9e0fdc086819503320964017816b81620502010c16b02da0082196c38127e90bfe98d8d2485cb03e407b8b5a85a71f542b942cd8bd253e2164c4b30a1a0b92162c5e909661434a234133870604ca15ec35306e2239a0dcc2bd295206e415e948905920b14166872b16b10b3677c862116da189c95a8ac08593526406187871f210b16a4f8b8c83730af4a5481b884571b0437a87288423143464041b9857a08445c38b8503722b041158e7f102622445b58809259a01ac73542a9aaee58720dcc2a928ce2d942ed9473178e3be45d2958f175e06e45bb422f845e1122154c5db1df251cc5c08b8912362e34a338b590be61e5c29b906327b108461088b8716fe2e141158ac105c2) (ReplayFast.packedGroup 6 0x3a5c1948c371ae60b1a0d7c175022e07ac1e3833d00de46fc47381af16e50cf6167815a861b1b0c3ab42c79de231a20f5c16f02eb045c163830d25860c640ba952103d60cf474c83910e0e1d2437192e319464d6c48187d5068a51bc2598d40864b14dc2ca8325073d0cf60ba83359d3232ca192c4470ad90c368a08117061a0c6674c8cb6861b0b1c08b8e99077200441c88707079e1d24a6880ef25c632c4651838b195d0c16371806c858f045c8a093450bba01b415ece991709059e2598166839b1b8c0834167aa56157c2804117858e059c08b81cd060a335c70e88dd05790c163df8797058e059c1828cd1061a0c64669430d8f7e0b1c0b3830519a207340ce951d01e6143c259834911261d3c21f9246860b0b1c0b38117039a0a6464342bd85ce311a0e6c167058e2e3c0ad8117059e0f0c08b8167058e2e3c0ad852b19ae1efc1ed81cd0e062e3c37b85dd0e3e05cc3cf8783154d059e163811702ce0c1470e88dd11b64dbc0828085014e03cc078870300d2178c186850f08f222543eb880f118a4634306815d0b2607d41cc82bd18710c361738c5a8617236c9b78105010a029c0ca83fb0bfe490404a844e860b0c140b382c706161efc68f8117058e178c28784b3061a348c65086f90b1e07a468c85950a6e10ac3068e0520090c360ce95232a3a16c408484d505ce317a185c305022e059c163830b1c360c3468f8d23063312cc29c82cd11810c361eb818d0e0e346c62d94a11f36166c05882e70d92142c689933b2bb10c2e08b82c7033a548ca8e81090b6213541738c5f031a316a182c6f7022e0b1c0b382990a564b3461c42998a56038ca80826282cf0b1c0b3829902b60af45c0429982ce0b3c08b4167858e059c0368bab031a2e920b3c2c7022e059c3df852b0dee4b3462f416787860b1c2f1829917560c640b3429987860f5c38381cd05310c0607186fb2b922962163c2c7022e1b8c180830500860ffc1858e99024d0c2e1c883cf0e921e8c3d092e321d6136485b830b061a0c264078308861b15448c6430b99e610ac67743099186583a182c15b1d322dfa180c1750005010e1fd85ff00850ba62d18595173107ae1f982ef2a3e0de40cd9213051207aa163c375058d010e9b788db24820414010808500de0e4402142cf8a5601bc36086f30e510b1e74c82c7059e0f3ca6887bf0e920e4497195c7198a32fc2159082858f0b3c16386e30e920e4497195c7216e33142158cbe858f0f5c3a48841058e2882167c2cf0f7e0f3ca68815b05350b3e16786e3020e2e32167c6e3020e06345c342c7878617943818717294224242c9830082eb16c40ba816d02ea067405381ec85772e1c0c68b8c839b1794a5089090ca2073496942338b2a5822098c753191a22bc4964117822e04c41198e99161d08ce08b81311d321f8c0948b25031a2caa098c117042a04c474c87e3025233442ca8cd712f239fa098c2151d3217843f1812902621efc68f85950a3a582473f413185c20f5c2f085951ca5045e08b83ff026208cc58780ef06ea0ee424e8b11163a00443a987bf055b16544ea42338262045c57f874907220ffc07783750dc60ee497180110c620f5c5868b07160210343a989488263045c1198c8707fe0ee4008874907220ffc07783750dc64b8c42091230dba049cafa85e1078648cc15d8131191108ce08b82ad058e1efc1ff82cf002232848df80f111ce1c0c3a78c950b2a08ca167d11919410b1e1709094855b0ab49a285dd10821b743df874907220ffc1dc80110bc20dd415dccc525c614742a680dd197d0ab61e18647091104c6646875312020d24407813122e908ce07c851705c209a4460823310764ba419a82c6848717fc1c8806f0e964cdc1214297914609a208bc117052e1efc14d816f17550a6e1ba8e9917190a5e14b8ac51d322b0214bc297171e0b841eb82991c722e9214cc7e317010a5e74c95932129045e08b83ff0c0646fc0ad87e30dee1b8ca9180110b3a0a5c3df8ca0852f435c91b85b8822f045c0ad86e3052e1efc2424117822e056c14287e3190d045e08b87bf050a0a5e0ad80690dee17740b984190f3e0d6c0b187871fe50a16371815a84d3145c26f411785c2056c3718117119621c420487e31929045e0ad86e307fe09a408b851713b1045e00882150bfa1bdc2ee817329a2400c1d480bd233a4904291811708164a8425c427f884a2cda139c2e1158109a62d38e1084c714ac07186fb04d2296212dc52f26e1088676a909f212e11cc9fe42118a5e57620ebceff1e0211ac77d41d587564d7a0a3c1470682098a0a3c46908ea11dc784411d9ff63f640e28eae81b70054abe4037806e1f8c06d409f87a2038c38091c314b2523c295829f2736052c0a393eb013e047206dc0371d3200dc0ea83ff01b606eca2a8173287e075c0d98e2902c6047c7ef8feb0f8a244c42382e883ab036c01b81d50422343c6a48d2b06d60bb437c83c502c22a742c787391a8a0c2c21585a510a221942ad421181b600dc1108d1d0df20f0c2c78a9d1a2e058c93e8739042108860ea80db006e0f4437c87a10b1e058439c8d971022213444f83e11a6e2ac469841d581b606ec01b86f90b1e2a740b981e903aa343c6a48d4502c216942159021205640943c187790f8a408c814890f0d06195c89d41d5806e2a7439c86f90b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x351a098d49301df03bc65b8131196232cc1638c8a826344a465940ef996e03bc2ca85e11916162c2878cb081df085c327817b0262328a04cc33112590256010852b0dee02648d382891cc202542a440998bc603bc04c8ca302ea32ca077c6f70a564b3463840999e3e545a04ac0951ace0bd41f994cb0131037604a82f080430dd407782fd004202d402180dd2c1e230447e828c83b73c645864021804203bc0ed837517e1076e01080ef008a536c5f383db07220ee40b68bed0e9e0ab2077c0450e920e440778593077211349718595197507662ca8cc8833f165465940ef8bce01141c883b901de0dd40b6874f0c1e23048cc88fd1ac233246e28cac82f31534662402b8e2600acaff416d879e1d243d185c50f421e3471381d882d714bc171414d8ede32da08dc0d517d5012e0c78416804301140fb83f70096085c0cc81970722053408d81f500420a8c18f94ca823701141fb82170332545c1c8819706aa47b40ca810d02d6025408f81bb0b6e076ca0286c906a608847739003218a437c08d90ea829b011402581970722085c0cc81950c9e0fdc086817903ea05b40a64179808a012c0cb8391042e193c1fb810d03b64d341d68178832f085c0cc81950c9e04341fb80a7016205320bcd34d05ca0502025cabf008a0f3c0bc82ef03360de40cf8dcb253e0a8c1358021009505e6022860307221d240bc86e3050a0e341908197219e145c287851316850c866e88532850b1d240228391050a4b8c57a42858e9201141c8860325c610e20cbc5b7016e1b348ec8791050a10f20bcc3910bfa06742d8819702f205b49f18328857b035465340459d320bf408b8229008a1b8c0ad82fd022e4eec15e82db8f7e2e3204ecbcf0f7e2ee2022c2fd022e08a4371815b0006027417e811727760b6c5b48bbd179e01141ec8317031e03bc5d942db8dc6056c16d80030b2a2e2216dc6e300060274af4860f118223f40ad82fd022e09345ac83e7062e35840bd874f06420b6a022c59500890d160838003068a0c52195c3d907be2eb2126c0031711027617e811701ca0272088c6c10e510276371800305fa045c04e8111021e0fdc1e7874901de1e8c42085c30de2086c7609243146241ac126832a86f70bf49dd8116813b0bf408b83f7233a170c9a24087813a097c0434371a70e230a11fcef3047e454c715918886ab098435f829286a71d2c3a1895500c6260a193c1bf09f90b6e5c18c8d171909361c7824c829b05349a342a5854a0b6a172c3b71d010a6e28b8b3880970fdc0fb926d00960c9a142c63b0c6e1dd20b8c2e52891045ea3c828506aa045c1aa8285016a01541b883d71d3203bc14d960f06a605c44604371850a010c74c8b5886ab0a1415e43538bc2165418b818f1ca62eb21a2cbaf1cde2f2a1a0c5e72472144c50a433d8b420cf219fd3c7004d02d6a3c80b4867b1794289858a860b1b243ca41eb95aa03ac5f840b580aa010c3718305066a02d419e833f07220f5c3a48e9906ea4b8c6648cbb07861efc0f5433f80663a645c4433d9d322fb205ac6e3060a02d2192c15b178d0c560838bc6860b1b8c1dc800285d347a424742e38d8e16dc05995d90f2611440f842d38b422fa2167c30104290a3673d8bf083d7168448c41a38b46135a02ac05501ba07ac0d180dd0f7e0a3466b42118b2a0842146c129190d068e06e82cf051a1f8c0948cd119ae583c29b907711850196071852b04c60e6436480b105ce1f9c8d88145286e1da40d188fb07560192167c05501ba334c2d8828d042a1be43f18e890b1e334466784350b424912146cc8701bb0154a4980dc8487168428f860c844b0f7c108c18f14b9037674c8055008603745f041cd8d8e084206ec0dd06ea049a06ec3b901de0dd46478c931cde322204bc51901b9015602a9601039901560e683ff00aa2e3c04b8cd083bf580411241cd80aa2e3c66681cd0f7e335c034815a839b010c02a8bf3199a071c5c74055a8f201541428b93022f1efc14d4055808607345c983c306ea2e7402a86e300060ba202acb5b0bce183c21b81651721010e08b804300aa077c0f5d4931999077e8a082e282eb32343a989030faa0c9202ac04302ea17fc0ef81eb221a030c5c7815b00aa239a0f5c1df02ea010c08b833d1725077e0b78175808605d48a08b8f2c0201b20bac043022e33341828b928087090c0ef81750086045c18588db26de041404280a702f603cc2ff83fb2482436c0f580f100de524c47387030d823434685874f0422178423c8d09112e166c22082d284871cac12140558a56487438792350efe0152121c1170086090c0ba82cf03bd090e5d080331a1505d60ba94930086045c0ba8d1103be090c685828d1a1a1c1c25983151a120b1444a85372a550c5605986c70a5e24a42c795d90afa1bc4052428d83be010c08b828c858f0c54a8e428d833a16c4a91951d021213541738c56848714ac37b92cd18ad077e02181df051a010c08b82430a2204a4a1f8d111a1a54843f18d0b0b2a14747b9860c851b045ca498b208487077c02181172926325a0efc16f02e906be205961c82eb045c021872b02e90036146800d25e505d65d0806d0fc6325a021c175035e010c0ef41eb801643e46eb41df82ea06bc1218175035e3bb408b8175035e436c1c8806f0d821d2c251877125c6002c46d81db03be) (q (ReplayFast.packedGroup 6 0x52a098c6c704b501f605986c704b6359ca658c56805704c401085e302ee00ac24c81750c2100ae0bb8131005603cc010807d00ce2034407919911864dfc65b8229034d05de0c6802b012a55dc098814324c600840bb8169200506360c681310bc600ac0798021027a01a40a3820f1036203c24d801b02bd0636098809517cd051e1f383e319d504c60a385e7005603cc1ec820f1036203c78c813100424f6457f4147826200ac04a81190262025456a8647012a04c456a802117c60d0c5f281470a3e2fa46ea8bd2828f0254010904517c504c601581470261057e9ec8054828f179c07983d9041e206c407900b2b32142c9ec8021187202c42c986c92996359c12d8147193104c60af8131012a07cc5f5818d076a11fc5f2418d812a0632098c09517d614e446588710261057e034813d012a2fc404a8be100422f8c0a6ce7b29822402098c09500422f8c1a18be5068e2f4a03cc51d026100ae0158079029a12642f186111186203c581814312fe32c20a6c079005602540a68f19042e2aec29c8b06829b2b5408d815e80f301a404a802b00f22f9c0a6809517ce178c0108b411642065e9ec880d101e07e4ade4079812a00ac01081971e32076c03c8afe832f00845f88be303d62b541ed8be10a2e10946da88cb0e062f4c438950906862f920c6cbe1031a2fc20a7c513184500ee2898e588057053c01d807d004216840cb8067101a203c461802b2332069e91c853919c900ae2f388c30c2200ac47e91990a72088c6a54197804214ac09e819727b2203447e919924721bdc67186c700d233ac0d4871e832f015400d80691a21053e01d807d0bce183c461880f0042019a03ec0950042127c40788c30bc6183c2d08c1901661b1c12d8d6729962f6201dc03b029e07d403e807987b2179c03c93d880fb065c1e185e727b22034407919910d2230caa483430c1e1844b0783670a1601f401082032472069a101ccad0416311203ec5a1233248e403e4197a7b22034407919910d2230c8c5834302f604f40cb41f5804207d4650820300360152101c02103ea328410185a1229e3262101c3c307b2179c010842d0c1e0d9c4608437059632520fac02100d2326c01582c300a901e6406880f2332230c03c8610834f0ed429c8cdc832f00ac29c8c7f065a34e203ec13d00d233ec03e8cf080970da4025414f812a065c0a7809527b21654407886906860b4c5f684eb17c9053e04a80210b42453c602403b812a00842c9803b029e179c30781759186203c033414f8b26300c9ec880f118616c45698c1c80cf4f6464b403b82ea069c01d85e70b262aec307403b8b26402c04a8021007600ac49f403b8b26179c30788c3101e402c1ec831700ce230401083c3085a0804101814f0076031c4f68c9b194209d43cb8c2509661ffc1668eb0834f164c04a8197832e07ca015d365075a00aa0bac06902e9065e55d910882eb164c04a8021032e05d4a87860f1182230c407849b27b223f48cc80210446300a0bac1970a16164c0ba81f50bce069a0fcd19911fa088a0fac09517e22aec5a241758b2602540f985e702e907ce0108be2834f183c461880f034d05d60ba860e832f065c2c986131186203c29581a79e4208120cbc0210a56325c2c9861302eb230c4078f2122e905560bb81f902a9059e79e83071f410546586851d198904c60a8861081df15345a740998bc2059a04ac095223204c204ac13107f617fc04a817501de583c46088c3114e203c9ec8099028505d6098809507fe0044b0788c3101e4f6409dcabf0085026610d817b013104c604a8131027617940ba93d9101e230cb07860f0c22168428580ef1ac6126414d86f7276905d609d8197028641c40ba41978042358c64b4175804232742f2802102ea32520a1c021192d04ee010813b101e230c0a18d63084a2d020a1c0210276203c461960f01dd04c604a83ff0262010c9ec880d101e23f4461960f0022050c3cb85e507b649845a286110ca21d3c2c992b70a6a13b43fd414380864f6440788c3084a2c32098c095032e066c0d385e507b6050c01081f30a2e0d243a78131187107ce01081f30b422c8c6ea8aec83e70eec61283670e9e16b20d3c0210276203c461842507fe583c008863515f5065e1ff8197002207cc2f283db034e050e9ec8169101a203c6e388fd11860d9c0a141a7833a008410b851706921d3c2d881a703ea30e210bc02115fd07d6a9984da83e7008409d880f10d2230c0f9834304fd07ce0108ca0832f0084b0788c1118623f440793d90276323464a413ba7b23282098c38129ed03be3fa8010812b02544ce804321b638749ec880f10d2230cb0780ef061614e40fa40dd991a20541a1409581ba010c9ec83c5101a203c47e886911860254098960f008607cc12380ef080a469c0cd83670bbe183c2c985a10275025606e949300864f6440788c310d2203447e83c5032e02540f9d51707a60674a8e952300860d0c2028cad06ce1794a5f8b450e9e164c0d381f30333029c14a419780864f6440788c32c1e21a41e285e30c1e164c2d08095048e10140778367033604ee1fc81f3016631d2077c343195103763fa8217032a066489485e30c9e04340cb802101ba03bc1428221051204ec9ec428980423272142c2211aba346c69a81691c950886b0788c3101e573c0a041f58fea) (ReplayFast.packedGroup 6 0x119a041c0af00521efc2ae80dd021a177437b86fd259a1e7c125874102961b1c05985b72bb21c7c87c958d010607b20a5c5950e72052428985e10aba047c30688c3101e45d406884e309ca10ec25b8013014e009c90386b9124905261c38d18821b02bc06e80290f7e01f436380b326e24ffca658c4480fb165406e85e100ce144c2878d5280cf1834461880f231a11f427c8ca08053019c057855d0c0600a403e852f01ba05242ee94d10dee0efc3cf873902120804408889f070e49c45d0410982c608e204cc80d1022203c3fd889f1186042203ec067015e01f4295815b176e2ef404c8bb480fb02bc06e807d0bba1bdc09e810d0f3d01f60a4806780ce177437b879f0e721f8c09e810d0b2a14dc2ab807c821b1ce42ca85370aae342402a804306820a2a084c4bf0c19019e05781090a5e1b1c05980dd26e210a40338811113e165429b81a500f904262f0859502122a7439c820d0c1a230c407889d092214dc9ec85530856342a084c5950bc2019c40788c3041a183206ec0e5019902be057814b040e01142ae8229025201a41da815b065603740d98109021a063c6f28b811b8a063c1e0804906d20bb40f0414b815e052c114812900d2056c0828b59076a04a4473874f11b605ec1b98b82829702bc09480690293056c5c24141875a37fa057c375045204a403483b5015e05042ca83d90292143c289814b02aa0e6462d958f18c5052e689958f1a5905262f0860d14ba23040c79199247232220a0c1370b2a17840a5820d02aa0e640a040af80d204a41ba85e1015e05240bb85950c1a053c287815507322f720bbc8c3101e46340b48be2829301bc47380f126de236c37886c10e9e1c0c079817b0b2a028c2f08148815f01a41ba855d015e02cc0e6815507322f64005c00b11cd02be2f0820d0b2a1834461880f093e239c078936f11b61d3c38180f302f602ba0a5c5e10c1a23048cc8dc51a4e0d2c66c41418c1a143c6354137918246646e28ca2824314bc36380b30b6e073449484b1045652d487c41118a5e1b1c05985b702ee163a084c10904222e42086c5e101c62eba06ec15b0aba180c0148bad01ba0892071c59506950376287815b176d02be2f0892d115a1f5c23c85070882350204cc537096617843cb87cf112a22a429b8595058a11043d59590810f01a400440518dee48da025c52b01c61bec52c82630492052a01fcdc51705002601f800900ca041ca4494cf022e012c02a8ba503ce2eaa025c03f00ca5224a6780090006041c0258b990442079c5e7404b807e030c1b391e707d20194a678009020e18848f28a0916e100fe032804b020e014401f8b9280a30194083804b176e0b0c004404b809600fe114803e809701940048003020e012c5cc82c30441012e0288065008a041c5c080090bce0f040258051007e041c03283b517050146094803f820e019401f8009068a01440578b86807f01440328045020e00fc02ec0e5170101460c5805c80130194022810700122d745b2803f957614e2004c72b00120194083818b16b100260328045020e02640048ba1174a2e0402289fb09821c0c5d5850f1f35002655f803f00ca041c5c28065020e41140a0850f179603745d7800916ed00fe032804500060fdc086829d05aa4cec0fb898b0242010409b832f00a207e401f808703260be4221409980ca041c082818b00ba4114285806f0de2044202ec065020e066404c81a900b9026608385e3049a06a45db8099196d06a608382ba8333041c5bf418b8df2019402280030c0605cc2c785b903d24c6209bc29d024204da0afc4bb1b99050628782208213143c5cb40998e0e162c04c8e7a820b045c0218b5c80cb524c01580e5020a00ac084852500c904260c58105820a04240af81450281057e0af802b0f5214bc066415f820a04242f3820d0c2223044619199101e48e40af4105828a04120cac7e3005501960328216828b04a40154105820a01fe072802a80cb02cc07186fb0d8e07340a2872300fe43e42ae80b500c9041608281088317085c01541058056041428580cd87a23a6437c80cd153a3a2496687290afa137435c8480820b179c30888c3101e45d4068959901e600ac74c86f91d1204120b5c50f0a26344a084c02b01ca042204cc901120a1f5c04c402f8b620904a8e802f0a7e06620aac15525c504260158129021105560598131031605aa084c1091d3200aa084c02b053206a2017c5b10482545ca8e85fd032a17142e8853f07520ecc0848155005e55820d4c02b0df2163c0ed81a900aa303419e8c0483b700ac37c858f03d229e42e181bb023e09140ed80b1014e07cc1d9829f062509162f1814f0955076e87190b71dce2aec0ed918e829f143c0a74195833a07b20a0cceb0586352a082c141056202c4053824e810b01bc9b788db0212041437a8195010a00bc122422380060c920efd5dd196d076e26181da821706ec0ef40878216021a110c0030629085e2958300828f0f640a3404183ee0102107c75b0a79080e02a8cd4822f0bf408b40b585fa02d2036c1bb00d9041e0dd8106806712f4019415b8376056a0fcc3b70a9507d60218302818b0fc406241e187ba07820f9c3d12a3507ae249828083b700e418e41a984b2010a0c6c3c50319069eb008585086906360b4818c8057524c015418d8bce0dc430741778916))) (q (ReplayFast.packedGroup 6 0x165429b82fd0af60264afd409d801600a4b0087e30c61020e1c2805f0f250126005809d00da028404180290c8a579402480a3842a18c2041c029158e1efc5684049801600a49ec81690b2a14dc01680492b1e204440b87390106227c1c292e3081e1e5c3df85c1097e2cea050c00b013a01b4014949315862af4565819115a10276014800b2c0219149ec880d2332159c3df8464810700a459b87bf165901d67e98fb10ad63f42033c7f7040901262f0823327b1002ea67800b05fa00a401f812900d212642f18175033e1832005c04901e21c0c473874f157e01d40148603007e04a41da806900de004446e815b0d821bc40418b111586028c00580668107180c0148049007e04a40348abf076a23740ad806f0de2020c00886c100ea03c438188e70e9e028c0338b0081072afc005827280fb1ce4016404980ea00a401f822902520ed403480110bc612740248b1715ae2c442878210809312740418049160e038cad4404980922b8403e408395b6038c598407d87820da4201807d10dd01d60148229025201a403a816f02b6564c08c81711f6d01d6014803f002201a41da81290452180c041806f11ce03c446e86f10e9e1c0c04e85170016019c644400b80de1b040058c370e5201d429940678d8a390c033409d8bc20f04170851701f2019c7168ca680cf17841b480670095020e014803f00220ed409482290106322428b83d504220da4acd804b0b2a0a5c4374083805208a408c803f002201a41da81290a2e03e404180ed057a3c9a041c2e106d20124025886d0ff2046c40c407d8b2a05f2033c6c510ce019c0c4407580de1b241cc85b7016e0a4431b85230b6e0c32033c5650fb9012e1e0936c805f446c88984731dd500a60178029292658040014029809600bc01494932c021cac03695e928f22f1c5d385fb178214bc06e8b88809701a4025802f07de2a5c014815b12ae2de2025d493005d00ee37e834d248e111403a80270756083a017c03b005e012c3df813d01ca01f404180030b620ee4053816b1a3216842f18066810700ec01780e500961efc0148cc880fb00bc072813d00961efc01d807d000616c405380830bc617ec65f40839aa6178c28984f880fb0bf401d802f027a01b4072804b0f7e00a404e8c8305ce0e64a6586c9068e028405882611ace34f48f6813106d23bf46ab404b805e00a403e813d0096039404183b9192d020e19a8d0c80fb00bc014813d009600bc09e807d0b62029c04182e70732532c364826125aa0c8c02c863900c1029e29786c701ad020e2f1820d09f231a203ec02f00520394659404b800601f2017c0a70f7e00a405a8083005e000c025852b00761bdc9668c44814f00a405a8083005e000c025852b014e02bc1058c4a815f020c0538029016a00bc001804b0a56082c62b802f0106029c00194d110b200a405a852b0096082c05781092bf620348cc923917cd02be1d58769035a46e40ea878704d9029e01480b5010600bc001804b192e00bc01480b50106000c025852b0dee2164966873918c20424afd8811109a0f845c2408586d6559a017c0830076125405387bf010a00bc02a8ce100f726a454e402f8076029c3df8029016a020c042802f009612542d880af05ce0e64a6586c9016247a43c981cd00f64844390823f0e06354c2138c28815f00a405a8083010a16c454e86f914f23a240f987410b1e17142e180ae810b00ec04185b1092a029c01480b5010a1efc62240a7810612542d88029016a029c54e86f914f23a242c787410b8a170c17482e703e602be1508027069a1ae40d08720814f00a405a80830b62125461d808585ce0e64a6586c90f261e5494a801329fd00be088802e810700a4041852b00761bdc96680850f7e320a042c02918d9020e014803b01061efc05a8d2300da027466480cd0242178c28584f91aad020e01480b51a1a00eca90806d013a020c06681210a1613e46a14083805232ca01dc229005200ec0948069007e056c5c4407d977200cc6a3403b805202d401d8129007e327201dc029007604a401f8bed27b220348cc9239191d00fe16082dd07620ea410782672ad613d201dc029223202148df88e711b623743a7817b05ce32cc1b98c648033172c00c402d8b2a0e1a014c02929260dec01494930bc25804a2a815b005a52240948a9d01ba1ce428585950c1a23048cc803f070e0412016c029291200a4a49872b28aa5804016850b0b2a056c2f0803b0c1900b601494930e565154a67960102b600b403e8055020a2e7c5d583dd031e1d4c4e5407d96ae563c5b8402d872a1b249668727001a1a84016403f9b8a48e45c8403b9182466401f8b58805b3a44006866904a2004c8fb4029805201140578029005a1efc74c87490bc20e44971816d0b2a1d3c657803b0a16183446088a7088251b2016ce990e9205941e785e10aba0c64022839125c605b403e850b005a1e542c9860d1186203c8c6815d1ca20bcc18d82e7188901f665f803b8aba521c01d402980521efc05785e1010601f4285852f0a56056c199407d81ba01f4028815b171901f62ca807d0bba1bdc09e879f0e7205241c3805500860d0460640838b2a020c297850b015e00a43df85e100ce183474483d1153a1be40f488c30e721d04407814922ea034415882b30542009c35c872113761a7c173824f014e) (q (ReplayFast.packedGroup 6 0xec001802900162cac6888bab1e32303421288cb10e209bc011403b802e00ea015c3cb28e2000a011c0df1a0d00861fb808f04d6471c03983648013000c09e80088037039400140178006002c03f400380460084015801b16fe0104010802b00362e64001801700860bf4131852b0ac20b3a020c01b0042005c10a80408057002c015806504290106005809516fd008600b80210085006e00b80430036002c0a6403383364d6200dc01b004706ec00b804305fa05cc0b080328037006c011801700860bf401dc17302d200ce00590028047002c0ca401b802e010c005800900360284015402180160c249ec401b801600a4004803317962b4404c8078802f00a4005801700ca006c011805517fe2d6c2f28020804700ec01183e50016148201dc0230036002c00b8065022e002c032814d16b9008e2f1801b0016005c0328117005230345b480219472193200dc021003601542f3800b032d0086005801700ca006c0148b9d038e042c675401b8016006c00b800b0012019401496010042027c0e38b8c8043002c1f180650052068c5de40178042005c5f08021002e2b5c0148bff00aa002c3f1815317f1005e011800b0042005c08b83e501d6002c55e8ad9021603f456e4023804200a40118bf0802f002c01587e30042002c0158215008200ec74c800b005614440148603002e2aec60381dd1805010610a8e9900922b62011c215004200a457380230fc630ba011c5e10016147419c86108043002c020804500461f8c010802b02e6400c033816900a9008e0149601028e002c3f1802b004601545ce80fd19d5008e005802b0052008caca40458082002c3f1802100561212020c00b020e00cc020811700da011403e8157010e088a03ec00b020e01540a98b96808b003c0228ac48083002c015821507a21be404b804100aa01f43d04041801600ac01980290c0618fc8cc88c11d32005c0204097801600ac10a8097008a015204bc00b0036002c01582150052011474c8b2a810f002c2ca959480db002c083802917962e740ab8ad080cf002c075405d9d320082014c00b005201a408340298052002c02e808702dd01760058144808b002c2ca818c8053002c04382290016051401440418066004401dc00b2c1d00ce00580030a2200aa014c00b02e20492005c0330052019c04e86e300160174020803b0f7e01143a4884107220ee436e92e3002217840518cc5012e32fa01dc09d0016017402080670dc601b4019874910821b740518cb1007632dc1c885e525c6025c6574041953a1be493c804080bb019c04e805d01620174019859f0139002e04e806700ba002c02180af01631efc74c8bf0815f0274005804300ba00cc2cf409d80ce002c04e80af0085027602e8033001630343df8c0280cf0dd4005805d00ce04a45f1405d80ba145c058405d80ba179c0198029013a1b8c0228e9902ca1d2442083b9072203b400880a31ea63d6438e8f510f2a10042c981370c19027602e809d015f0394019800b0165027600580b10052015404e80af0429027602e800b016a02c404e87bf03e902d602e803300161f8c059cca10f7e325a058c05d006600a40588e990c6102c6019800b00522c843df8b2a80bb0174019800b005208a401f80550a2e0044057c59508450276019800b192d01761ba85e70066002c014822900d200fc02a8b2501c60042019d4790066533cb00806d0016027402e8104813b5804a6780290c060274019800b0fea2f8a019d479299e5804036800b292600cc0018bab174a2e9c1f3851d0b2a29740c79455173d027628880168067002c0148ac500662c92033c00b027500b61c180b88017002c0168067015e00ec04e806c8077039401d40af805a03940058067005218c42f1809d014602bc3df8cc51cfe2034409880f2332230c738826917e2164c1fb81d90bf648fc65f80f309e502be2f18cb719621e5c4bf84b3101a204c40787fb1122230c45b854504d1028e014863101461efc0bc40a381aa32c204ec02d0dee216437e874100c61ba426540998bc217945e74067a91200b601480a10059012603e8a9c805b002c04c802d024d00ee16d8b84805b0264024800b05fa00a404e87bf0bca00b45c2806d1b2e2164408880f0e7205cc44f88c324e20d6c12180ff002100b604e85e50f7e026402482fd005200b4658851d12fe203c461860d0b2600ec61b86c90732029c24a819e80771474033402d813202743df85e5009200a437b841310b217741d4873927b200b4406880f00224664461863f04862f9c657819d247e148c01d840b2542587a04ec0990092002c0ef809d196e09dc5c6409d8092002c04c81df00520274662815100cf035407c8066813b02640058cb70052216439c8f13005a32b424a8010813300a40508098802f55a400b9433076607cc04e853281330264005960100da2dfc31080a2814f1e543c993e923d6476c9498d6b03e1028e3fa80992c0201240058c4f12fe20348cc8c551cda2f5204cc62100520264050ca9d00fa085204cc00b2c020284001806d27b22034408880f113e230c5bb8b8d17121e5c2f28169013102863fa8bd30092095c31f409d8556581415b83928133165429b8a4b0c1901260058049013a026401480a30052002c0168739153a18c204cc00b00da00a43fa800315962b4400787970bca) (ReplayFast.packedGroup 6 0x19c07180d702c20bb41ea8009005600dc1d0873910b20212048c09f00120244033c13706da0f540334091801206ec2034073806201cc04f82e1019a02440d140cd801203940c5409f8012049c0798091a3ae4c0c1f04073801201ca044c0f9016502160768f51007f035406e4031a8f200fc0488a9d0e7200c4a1f8085021d00c601b8091079606ec061836702e62a7439c96010622522437c803f01120ffc0888131026e04e41f6897f01aa05841e28e1f101a204c40882eb23c62244426886b061e0a7c11682b101d239a4948803101f2551c2668fad1f2604ec45a882a8123038c01f80892c02041406e897f01aa204c4088891109a0f8439c88090e1102261e5803702160fb494680b8807f022401b803f2c025224a3c80910ae2008c2b881050ae217cc91d881b101e58044bf80dc812305340988139026e0afc6f6403f840e06ec048818102b600fc09240918c4202e431080cd01ee03441ef80090412207442b80d307de36b43a787b70f721c3c2e194e303c61d0402c4089806e00960448151004a0394048807380e60412048c009028603ec050402587be009474c80090082050c1b68066804b05441ef802501e603f41b6818b00cd00960dd81730302081c1b581611fe63f641cd80250d923eac04f85f323360244700881b0e9e164c407878b03121ce407a825d0285027e05080f5013d05460c081bb040e0dd4114803f023205cc0d98faf1fb205840804089824e081c0a68009026e0544253808905c201cc0d1c0e502710686004897f01e5067e3c1871e822f17a42f78117223202c20cbc19702b9021e043912e833b05c4286816e82e305c4235845f20a905be0b781d31a6906660d980bd18223f620cbc173036d0656410937e83270ddc2a081b0832306440e581c11d41064679781c51d3d06360c6901d206211bc817418d831a40d422b9022831b118c0c6418f838a11ec0e58fe6831b1164810416b82d606348c2845522cd063622f845922bd05ae8b8915708d645e2043c16b010e407c0df9056810f11642358087037e417202dd4d700b5062e10182e101e506269ec820282ff2c7c28d8d0082fb0f0c04f80eb05c20f5ca59417982a602e20bbd3030045012e8de804a80db17d42d5806c82eb19541b1811b8236107c6fc837c82e3418482f845520b105be0e9818118550486635836d18c5047608e8121037a072c82441219dba0704763411b883e046c23684551e21046e784846122a9037e39c8599070d0276004816c80e7048404e92a902c201cc5f480df0b2616ac5f68537070e4f6439c8811113e21642aa842b17d5037e039816105fa06eca4c861f15aa149c076811b0c6501ce17e81bb02e6058495493d9101a20448cc88a71016227c0b780df150605c47fd85ab02ea05dc2f681830a6e01cc2b7417785fa3104310838319660dbc0bf4175997e277465d4171a552164c2d29499197e39b4582416fa7b20f3440640df837632942d28ffb0b5606cc8408ca8813b048406f93d9101a466401b802302de39b404e416f876a38ec071412182de05c42cc81212232548c04e80e30f2e0bb41b585ef1c3e4f6439c8547102e216446380dc82e317e40b7859304f505be0b7817102ea17e42ed872b0c3a05dc0be836f02f105f62988b0282f3176c2fc8161078a05e20bbc5f90bb61cac2d98161078a05dc1b781799fe64ec41d4821b02f63c8a0bbccaf03f608dc65840cf8bf2176c30e85ab0f0e0e0c9d8910f075208746e680cf09a21b520bac17102de058401b8023008a188406b836f1fe61e1c42c80dd01da25aa0b8c2fd037605ca0b7c16105fa06ec0b98ffa82db00dc01140f191ce1d64078869d05a201ba0b5d061229a06fc819416988423b1c0e48fd88203043c08082028007000c17f415d800606e2064c0030191056e0018e2882af000cac241558006561a0a9c00318a505460018e0a829f000c5c5414d80062cd20a5c003163505260018c90828b000c5fe414380062cfa09ec003169904ee00187c28273000c66f413780063412098c0031a6d04be0018d30824f000c6954125800634fa090c003198d045e0018d4c8223000c60a410f8006302a086c003183d042e0018ae48213000c6a4410780063512082c003193d03fe0018d1c81fb000c59440f38006343a075c0031a49038e0018caa81bf000c5f740dd8006330a06bc0031969034e0018c5c81a3000c63340cd80063212065c00318f902e60018af8816b000c56740b3800633a2058c0031aa102be0018c348147000c6af40a180062d5204fc00319f902760018cca8133000c65e408f821e023a04bcff91ffa117c7fb4095a03e021e8198459205901fe7988ff11fda3fe45268ffc80fb3b1480d4079819604e4a2140738aaa116c0e8406d8bb61862033c3c3074500ce02f803280cb000c03287531e263492032c003070e341202ec17304e100e601c865b01a500de001803680ab165c1c34053a89a481c9aa958d03d9012637b88590a92014c73040458006310a021ceef224204bc7bd4041804600ee0018e028057000caad4029800631ba011c0031615006e0018ce9183e3c946a84017847e31a2005c3990609002611e80038006002c02e40038016002401580030bca005c01d801b00462e0401483c30a2e3f32014c01b0076002c0a14023802e002c2424003802e)))) (q (q (ReplayFast.packedGroup 6 0x46c147800d25e61e04760802b1fbe3f947f08fe700723f7201ac0251822061c02b801080573aec7568eb311763b0a009c91125ea0a3c00992f2803f52a4004910f1df21bc4373802d220e003409582830b6a05cc42c815d1f2216cc002806d007a007c05e802509a619fc0158057036630447f38f2f1b123f6a015c0112b12001c0c38f2e803f16cc2da8035035e00f4002806d26a2176c00487a30752216488795b51f2252a477c8007220e00343c0812b09a619fc00f85f9043d007e008817302ba00ac0ce801f0af601d40638f3c806b00f4002806d0b664d440048859221e56d437885b51df205cc0ae94a900ae082c05481b3220e094400680e10256496c269867f033a112c01a865d11aa483c11a940102cd00f6002806d0b664d4400488590b6a3be40b9815d295203b402b820b0332058c04b401f82d606748938075003e00ee830905708b2417200fc1830ad623bc88b401d88d64072004c00500da16cc3a0874726a21e1c3bc804b0b6a52a477c803d0e52009c4dd86dd0dee1e74ada800d03ca022c61e811b0182015c0048361007602fc00e801f054e503c1de80c307f900ee00a80db008d00260898174800b1c6438d884100761d1c02580050006149c29894a90a5a01ac21a9589001216ac2da878726a2119c88393e90181002638c80050006149c29894a90a5a01acac485db00761d1c21a8d6f0096210438d8051047e003c8838c3727d20e640ae817302c60632002c03b0e821d1c025871910821c6c3819455076a00142ed85270a6252a429687a500d610d41d583a9075e56240288009001e30dc1c1879327d21d3c3b48359002201840fe95a90bda01945838b0d1e4a1602032c14703be048c0ca406182ba05cc95640098b560022028d47326a1003e0079125218d006e0608196801318543bc878706ba0d7c4dd86d702b100161da945500761d043a3804b0e32210438d8037000a1f8c02894d10bba01041d583a9075e002400d877906ba0d7c4dd92750dae175c2bc8601033616e200dc7930ed2521c04c8011008211042cb913080130e141c1878702e603048448ff121163b4c23d80bc800b00dc38c800b28aa00ec0258841001205740b980050706054c06c8ff0800b1c644208009006e017453c85c307a205cc0ae800b015600ec3a087470a66012c38d806109421de403281f3056600140c282931cd2040c2108641096a006c7d781c31d51019636c84a4800b0f440f98005052501863c992ad00be0d441ab8e5e801300dc01d87470a66114c38c800b0156515402588410e360e146c685b701061e4c36c806501da01840cd955d001101960f983d1016e0d3ca9d40618022002c020803f01da3e0c7c28f7b1e8e3e0432b809b0aca3dc499d8f7c80771c644208a9d10b2443c01b800300ba0e14971803a80bb03b4005803f02ba05cc79881610209012e3a38230807721648878031806e14ca015c11f01da37ec1548df4804b04bca548ca4804712ec36b82a4801f10fc863845708c644aa005c0310046002c1ce80fd004a02d4a91800f01be2a72012c00b00460f4437c93ed0f49002e005814b01ca008a005c10b005602842f983e7004a04f400582b90006059424a80fd0476003a015c129004500963f180228017002c05a810b004a003cb01806701f9009608580b50056050c03380fd06de009402e8383017100aea2a8a97029a02848cd881b101e365ca3c80fc8017042c1f183df07ce052c0a694cd0141002600d803f1e4d000e015800302ba1f8c0a74003a92600c408f800300120114014800b01ca05e2014c3c5078603ca005c0310006002c004815701a60344065802900961f2a005c0030dc6002c42c873901a63c4c068400bac0200a2001c031001601bcb0094d10752545c42c83990d9201843a0873900d21f8c37193e9023e004401d825306361e4c2c9807300ca01ec001817c80f720f40a44073824e02c40598753107901be005806f00c31bdc36486fd10b21d04030406f80161f8c018811f00165804004811900360e647dc80d700f6038a00dc0f701f20512005c03100de0e64a32811f0112002c0768e6929d24a1c1e886f901ca047c188800907fa006c8a285330d96520414989c5086647da00dc311015a02dc4e28533077a0abc17d82872535002e08f800b065e04646fd8e832295002ea3280890012047c042803f0d92038c03980110b62002c96a87930e8e1d3c3b2805900c2046400d8f2706d20402044c009023e02440948085007e08a408c8f2701ee040404483690221024608f812901d9021608f80ed007e3d4a039c07300f70da40824073821a563c079406f806201cc1cc86c900de042408b80d50342204c44884cd05921b7408385b725c604d496a874700c20222037c07b00de04c47898739153a0372037c0d500f625fc4098891099a1b74364811f0aee03544bf88131122133436e880d23c61b241cc85b725c64b5439c87471e2601bc03081252a8e04e203dc11f00e600241cc86c901fe03cc06a8e7f027e203440980c923c622442db92e3099a4b543a386dd00de01840759547040501ce1e591ca806300ac01b80b5292600dc018814c80cf3a640114031806e050c01b807301fa01ec0b6402b806200ac03380739d320272033c037028605341b680fd05da05dc70f402b80e600c4004809101ae) (q (ReplayFast.packedGroup 6 0xc77c80210a4e14b400280071cd6006a003c01d0016000c29685270f2a1d1c21a879325aa030c0008ef902e6057401094a90dce01641a6822f0d4a4fa406080d9039e005c019840100f90006000800b00063be40b9800b000617e40fb801d0a4e057429680210bb651cc30d8007003e37846f583a90f4a1e8c3738254803f10841938168800f001c0d782188003002c001801d0a4e0574296802129523be42ed800528e600440d98173005600a406093550d924ab40f5812d0e4200348ed801f00023fdc2b58fd8805310840b481ff030e060c1b78c0080473fdc7d584ff1ffd00760028e750039007e0ae816102ba32541b68496803b007c0ae80210016000ca548ef9004616cc060801d0e5600b4018803700520b5c578403782e60574019857b017a02340eb40318042002c001801d2952007c0768023005a16cc77c81730062016c2ed80f10e5603040ae80050d721e0c3be80590f4615041d681ef186e00dc01480428063002c0018005033e443a00fc0050dee007c38f402d8016000c2d98005005900760058003004616cc2ed8005003a1874024802d886a56d4335910e804b00946348c7918b2089c5ed401d805a002c001806d0366008401185b3018252a477c85db0c3a05cc024815d01da108400e8120805b002c001806d004252a477c949f2c0205740d980ed02e6007463f8c5b18f6039c631402b82e603b40ae81b3182202f4ac48f2e8047002c30f80028043002c00185310c3e002c00185310bb6001401087a30f061c9a010c00b000614c400287270016000c1d586b90f061df488780590e6e172c027401d81b200740108bd7030e2f7a010c1830302319200ed1391fc9002e00486f10dce017c00585db00420074a5d802300561ae43c1878900b21e8c17b83a906ba0d7c0408192805700740058531000a1c9a011c01d2932002a00ec02d00121bc4373800b005600c437b86f901da008402f8165076a0014011801d06fe00dc95481190182452a00ec7930b6616aca2a801c805b002437886e7001600ac02f8005070600b43c987412552016413286a90caa0d82011c0090de21b9c005802b0062017c0028133004500c62da80828047002437b802b0df2002c2ed8165000a1c9c95494731ae2030411780228057002c2ed80090e3a1ae402c82790b961872010c00b0bb6002437886e700be1be437b8165000a17e40fe805707e605cc07680210d8e1c7435c86c920ce186402c805b0f061e242a094eb1da21e8c71e83ad03dd008600486f7001607f40ae816502e6015c39586f9000a00ac1c18021186e1c9c08a8d7101820364076900d1e6a40240188eb4806f05cc2bd8036804300ac1c1800b00ae002437b86f901da05940fe817307e617e42ed86f10dce017c0028727022a35c402d80210f46515c01c402183ee002437886e700be00143a0879d00b20314151802080730eb41f981d5011e0b7a01bc0ed186e404c80790111e6a1eac077402b8016015c00486f70df207f40b2872b0de21b9c02f87930f1a16cc2d5874100b20074132800c803b00443c687390f26164c015801d070e2c8a019c0ed1e6e3adc80c9015006311ccac4402b818203b40ae81730052036479b8eb7011a5622014c02918b608dc62c402986de30ea005d45502ca00a401b80090dee1be437886e700be0ed4002802b01da002c01f80011ec23d9c3d580a3016202bc0aa8e8c8057059400486f9006e1bdc02e83850dce1bc41f9819b00663b4402c82650089008e0b980ed08ce02f4ac48f30803b01545764009800a1c9439086c70d92002400e8044803f1ae4360800510b253443a083ad067d007600287210d721b042ed910f0f4a1d043c183ad004e004e36d85cd0c350026a5487e3006100160048003076a059400286b90d92011407281f30db21c52002c013000a1ca2009c0130012000ca2a86f10dce017c37c86f7006e00141c2878d0e82012c00580ed007e02944fb80411efa3e1c7c18f711efe3dec038845f0e5d004e00480030df21bdc0b2803700b90026002861f00121c5c3c1910e801316d42d98593000a01b4a548ef90bb6002442c910f0f4605740b986f10dce0efc00994d726a2007405e802300ae007c0bd81b300be08043c6881106ce4c2a011d58901da030474f8f351e823ccc79d8d651e79007e2da815d0b66164c08f80570402204440593631fc63f9c7ed93f903a100762da85b30012216488795b5000a3be40b9815d003e058c00e401f82c60252009c5db00121e8c1d683a90b66216488795b50dce1bc42da8ef902e605747c8800500da52a4016801300c608bc00f811b0056008c01c801101da061c01d80870f0205ac2b5902d1f320af42bd403b82fe058400ec01d2062115481140398b6608bc011811b0b6a05cc0ae946702de00e42868086803b117c00e403981521e0413e85410c560b52015c1b300ae001a011c1710075007e2d98009221e00140368013045e1bc4031871105721b9c01685db0f460ebc1d683a910b256d42da8ef902e605747c894a9017a00d400f82d5001a00ac03c828300fd007ea1b825f003e06cc6f081b50bf2008c0498540803f3f947f184f11f51004e004910f0de21b9c01685db0f460ea41d585b310b256d42da8ef902e605747c8800500da52a400f8013023602f401a802b0d4227dc1f587148057) (ReplayFast.packedGroup 4 0x33c00d93550552008a00dc0ed00363abc04680ef003a11cc7fe401da04e40a43d5902a80373ce47a084731d3d004e00880030026057200bc00b0006001c88786e70de2216477c800107361b243c5834d002e10d4adf804d0a5a0cdc70740178016000c003910f0de21b9c77c800107361b243c5834d02e600142ed87a3077e21640ae8367004204540088003290e0634009c0350791001e00580031df200041cd86c9004252a4002878702e6001c13e87211cea045437b8d7123f203b411f80bd2b123ce479f8f411d3e138479d40078016000c2ed80010f0e1d043a38005000e016401387a5075a004a003c00b00060014000877b0bb61e1c77c839b0d921aa478d8006802b05740b98015002e006c0c78ebf08de3ae200dd0351d7a11cc810401781da05742bd808d002e00bc78e8ea51d960cec15e40178382153c764401581da05740b980bd2b12064479f40078016000c2ed80010f0e3be40b994732552187c0d993550a4e04740ae4001803a002c001852702ba14b401094a91df2176c0b980c30002005c00385ab0c2a006c36e86f10dce022c014801f01820034130807700b202ec3a080150f1a12ec0494029836637841fb815e803700740618001002e001439040178016000c2ed80050e3a1ae436487a507520502003c01d0016))) (q (ReplayFast.packedGroup 3 0x1e00a80130016000c2ed80010b6a52ec0fe94a91df200141099473001e4b543ca87930e8e521c18d84350012524c0068011004a08fc003918705b255dc726400f8016000c00085b50bb6186c2e6861f000a1b0435c871d0bb6003a00ac013001606ac001400fa21e1e943a083ad0569001e0538c37001d000600580032552002c00185db0002001c7c88787004252a4b00877b0f0a18843958ef9034e51cc06081b300560054983823e8027002c9548002800f004c003885902c60572009c00b00063be40b980050bb6001c3d192a7077e443c378885902ba00041cd86c906ce0084a5480170b6616ac3c084350026) (q (ReplayFast.packedGroup 1 0x1e1488787a30e3a016400c8618800b00040038399072e004c00580030bb616d4a5d81fd1df2001410994730022014c39080030c3e35c4012859709f5) (ReplayFast.packedGroup 0 0x16000c2ed80010b6a001c00286b90efe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39009 : (runProg 6 (evenMask 217) (s39009,get4 s39009 0) p39009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h39 h42 h62 h80 h88 h103 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R (R Z7200 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4331 u22 22),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1624,Z5235,Z1624,Z1624⟩,⟨(R Z2433 u103 103),(R (R Z6306 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),Z3647,(R (R (R Z7422 u16 16) u80 80) u128 128),(R u65 Z128 65)⟩,⟨Z1025,Z4516,Z1025,Z1025⟩,⟨Z1846,(R Z5403 u20 20),Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6590,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3882,Z7525,(R u39 Z320 39)⟩,⟨Z1321,(R Z4801 u22 22),Z1321,Z1321⟩,⟨(R u39 Z1998 39),Z5589,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u126 Z2780 126),Z6833,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z518,Z4083,(R Z7802 u128 128),Z518⟩,⟨Z1447,(R Z4953 u22 22),Z1447,Z1447⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨(R u124 Z3088 124),(R Z6975 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,Z7250,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4374,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5267,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6358,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z175,Z3712,(R (R Z7439 u16 16) u80 80),Z175⟩,⟨(R u93 Z1077 93),Z4588,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,(R Z5442 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6715,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,(R Z3987 u20 20),(R Z7635 u88 88),Z354⟩,⟨Z1353,Z4827,Z1353,Z1353⟩,⟨Z2067,Z5638,Z2067,Z2067⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6873 u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z547,(R Z4195 u22 22),Z547,Z547⟩,⟨(R u29 Z1472 29),Z4980,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u42 Z2253 42),Z6070,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7013,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z43 1)⟩,⟨Z926,Z4422,Z926,Z926⟩,⟨(R u39 Z1770 39),(R (R Z5321 u20 20) u22 22),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3758,(R (R Z7458 u16 16) u80 80),Z192⟩,⟨Z1155,(R Z4736 u22 22),Z1155,Z1155⟩,⟨Z1931,(R Z5475 u22 22),Z1931,Z1931⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6761,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4009,Z7688,(R (R Z400 u80 80) u88 88)⟩,⟨Z1383,Z4858,Z1383,Z1383⟩,⟨(R u109 Z2128 109),Z5708,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6911,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z569,Z4220,Z569,Z569⟩,⟨(R u29 Z1501 29),Z5015,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6142,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z7075 u16 16) u80 80),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,Z7371,(R u1 Z90 1)⟩,⟨Z969,Z4452,Z969,Z969⟩,⟨Z1825,(R Z5352 u20 20),Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z6534,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z286,Z3813,(R (R Z7481 u16 16) u80 80),Z286⟩,⟨Z1209,Z4775,Z1209,Z1209⟩,⟨Z1972,Z5531,Z1972,Z1972⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R Z6788 u16 16) u80 80),(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u14 Z471 14),Z4055,(R Z7747 u128 128),(R u14 Z471 14)⟩,⟨Z1410,Z4926,Z1410,Z1410⟩,⟨Z2194,Z5883,Z2194,Z2194⟩,⟨(R u124 Z3031 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z601,(R Z4292 u20 20),Z601,Z601⟩,⟨(R u29 Z1566 29),(R Z5208 u22 22),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6210,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,Z7178,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R Z7228 u88 88),(R u1 Z10 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4346 u22 22),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1631 u16 16),Z5241,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2452,(R (R Z6318 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨Z141,Z3653,(R (R (R Z7427 u16 16) u80 80) u88 88),Z141⟩,⟨Z1035,Z4535,Z1035,Z1035⟩,⟨Z1850,(R Z5419 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2586 49),Z6606,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z331,Z3886,(R Z7538 u128 128),Z331⟩,⟨Z1328,(R Z4807 u22 22),Z1328,Z1328⟩,⟨(R u39 Z2003 39),Z5598,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2809 u56 56),Z6842,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z524,Z4088,(R Z7831 u128 128),Z524⟩,⟨Z1451,(R Z4960 u22 22),Z1451,Z1451⟩,⟨Z2237,Z6018,Z2237,Z2237⟩,⟨(R u124 Z3098 124),Z6982,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7255,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4379,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5276,Z1712,Z1712⟩,⟨(R u49 Z2494 49),Z6378,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z179,Z3718,(R (R Z7444 u16 16) u80 80),Z179⟩,⟨Z1127,Z4604,Z1127,Z1127⟩,⟨Z1866,(R Z5448 u22 22),Z1866,Z1866⟩,⟨Z2626,(R (R Z6733 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z360,(R Z3992 u22 22),(R Z7645 u88 88),Z360⟩,⟨Z1357,Z4833,Z1357,Z1357⟩,⟨Z2071,Z5657,Z2071,Z2071⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6891,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z555,Z4202,Z555,Z555⟩,⟨(R u93 Z1484 93),Z4986,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2267 u60 60),Z6090,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3211,Z7037,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R (R Z7300 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z930,Z4427,Z930,Z930⟩,⟨(R Z1812 u103 103),(R Z5328 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),(R Z6458 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3763,(R (R Z7462 u16 16) u80 80),(R Z218 u13 13)⟩,⟨Z1172,Z4741,Z1172,Z1172⟩,⟨(R Z1945 u46 46),(R Z5498 u22 22),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6769,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4013,Z7697,(R (R Z404 u80 80) u88 88)⟩,⟨Z1394,Z4867,Z1394,Z1394⟩,⟨(R u42 Z2144 42),Z5720,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6922,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z579,Z4236,Z579,Z579⟩,⟨(R u93 Z1528 93),Z5024,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),Z6162,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R (R (R Z7081 u16 16) u80 80) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R (R Z7400 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z979,Z4470,Z979,Z979⟩,⟨Z1829,(R Z5363 u20 20),Z1829,Z1829⟩,⟨(R u113 Z2549 113),Z6546,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3843,(R (R Z7486 u16 16) u80 80),(R Z295 u78 78)⟩,⟨(R (R (R Z1227 u20 20) u22 22) u56 56),(R (R Z4784 u20 20) u22 22),(R (R (R Z1227 u20 20) u22 22) u56 56),(R (R (R Z1227 u20 20) u22 22) u56 56)⟩,⟨Z1976,Z5537,Z1976,Z1976⟩,⟨(R u120 Z2763 120),(R Z6805 u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),(R Z4063 u22 22),(R Z7758 u128 128),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1414,Z4936,Z1414,Z1414⟩,⟨Z2204,Z5939,Z2204,Z2204⟩,⟨(R u124 Z3035 124),Z6946,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z611,(R Z4314 u22 22),Z611,Z611⟩,⟨(R u93 Z1580 93),(R Z5212 u22 22),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6242,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3359,Z7186,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R Z7236 u88 88),(R u1 Z18 1)⟩,⟨(R Z750 u13 13),(R Z4350 u22 22),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5248,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z6330 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨Z163,Z3675,(R (R (R Z7431 u16 16) u80 80) u88 88),Z163⟩,⟨Z1039,Z4552,Z1039,Z1039⟩,⟨Z1854,(R Z5426 u22 22),Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z6630,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,Z3890,Z7562,Z343⟩,⟨Z1335,Z4814,Z1335,Z1335⟩,⟨(R u39 Z2034 39),Z5607,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2820 120),Z6850,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z533,Z4103,Z533,Z533⟩,⟨(R u124 Z1455 124),Z4967,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R u124 Z3102 124),Z6994,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7259,Z35⟩,⟨(R (R Z905 u20 20) u22 22),Z4384,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1750,Z5298,Z1750,Z1750⟩,⟨(R u49 Z2502 49),(R Z6402 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z184,Z3729,(R (R Z7449 u16 16) u80 80),Z184⟩,⟨(R Z1144 u88 88),Z4676,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1870,(R Z5455 u22 22),Z1870,Z1870⟩,⟨(R (R Z2651 u20 20) u56 56),Z6750,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z369,Z3996,(R Z7653 u88 88),Z369⟩,⟨Z1362,Z4840,Z1362,Z1362⟩,⟨(R u120 Z2076 120),Z5667,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2928 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,Z4208,Z560,Z560⟩,⟨(R u93 Z1489 93),Z4997,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2278 124),(R (R Z6110 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3235,Z7060,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z67 65)⟩,⟨Z934,Z4432,Z934,Z934⟩,⟨(R Z1817 u103 103),(R Z5334 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),(R Z6478 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3773,(R (R Z7468 u16 16) u80 80),Z247⟩,⟨Z1192,Z4750,Z1192,Z1192⟩,⟨Z1953,Z5512,Z1953,Z1953⟩,⟨Z2705,(R (R Z6780 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R Z429 u13 13),Z4026,Z7733,(R Z429 u13 13)⟩,⟨Z1402,Z4889,Z1402,Z1402⟩,⟨(R u42 Z2156 42),Z5746,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3017,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3017,Z3017⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4254 u20 20) u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5050,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2322 109),Z6178,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z7137,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7405 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z985,Z4476,Z985,Z985⟩,⟨Z1833,(R Z5372 u20 20),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R Z6566 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3856,Z7497,(R Z299 u78 78)⟩,⟨(R u93 Z1286 93),(R Z4788 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),Z5550,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6819 u88 88),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4070,Z7774,(R (R Z507 u78 78) u106 106)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4940 u20 20),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2212,Z5966,Z2212,Z2212⟩,⟨Z3043,(R Z6959 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z615,(R Z4319 u22 22),Z615,Z615⟩,⟨(R u93 Z1590 93),(R Z5221 u22 22),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6262,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3375,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7242,(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R Z4367 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5258,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u128 128),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z167 u20 20),Z3684,(R (R Z7435 u16 16) u80 80),(R Z167 u20 20)⟩,⟨(R u29 Z1056 29),Z4567,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1858,(R Z5433 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6662,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3976,(R Z7604 u128 128),(R Z350 u103 103)⟩,⟨Z1347,Z4820,Z1347,Z1347⟩,⟨Z2041,Z5616,Z2041,Z2041⟩,⟨(R u120 Z2869 120),(R Z6862 u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z543,(R Z4190 u20 20),Z543,Z543⟩,⟨(R u124 Z1459 124),Z4973,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u42 Z2246 42),(R Z6054 u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7001,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7274,(R u1 Z39 1)⟩,⟨Z921,Z4404,Z921,Z921⟩,⟨Z1761,(R (R Z5314 u20 20) u22 22),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6418,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3738,(R (R Z7453 u16 16) u80 80),Z188⟩,⟨Z1148,Z4707,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R Z5464 u22 22),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6754,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z380,Z4003,(R Z7661 u88 88),Z380⟩,⟨Z1370,Z4849,Z1370,Z1370⟩,⟨(R u45 (R u42 Z2089 42) 45),Z5679,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨Z2946,Z6907,Z2946,Z2946⟩⟩,⟨⟨Z564,Z4215,Z564,Z564⟩,⟨(R u93 Z1494 93),Z5006,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2290 u106 106),Z6126,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7071 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,Z7356,(R u65 Z71 65)⟩,⟨(R Z959 u20 20),Z4446,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,(R Z5342 u20 20),Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6498,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3799,(R (R Z7475 u16 16) u80 80),(R Z270 u22 22)⟩,⟨(R Z1197 u88 88),Z4771,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,Z5521,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R Z7740 u128 128),(R u65 Z447 65)⟩,⟨Z1406,(R Z4922 u22 22),Z1406,Z1406⟩,⟨(R (R u42 Z2161 42) u46 46),Z5782,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u124 Z3026 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z594,(R Z4265 u20 20),Z594,Z594⟩,⟨(R u29 Z1556 29),(R Z5197 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),Z6194,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,(R (R Z7173 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R (R Z7412 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1018,Z4496,Z1018,Z1018⟩,⟨Z1837,(R Z5381 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6575,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3868,(R Z7509 u88 88),(R u39 Z310 39)⟩,⟨(R u93 Z1299 93),(R Z4794 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1993 39),Z5572,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z6828 u88 88) u128 128),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4076,Z7785,(R (R Z511 u78 78) u106 106)⟩,⟨Z1442,(R Z4946 u20 20),Z1442,Z1442⟩,⟨Z2219,(R Z5982 u88 88),Z2219,Z2219⟩,⟨(R u124 Z3081 124),(R Z6970 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4326 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z5226,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),Z6282,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3395,(R (R Z7194 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3428,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z7 1)⟩,⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4332 u22 22),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1627 u16 16),Z5236,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,(R (R Z6310 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z129 65),Z3649,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z129 65)⟩,⟨Z1029,Z4520,Z1029,Z1029⟩,⟨Z1847,(R Z5407 u20 20),Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6594,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z321,Z3883,Z7527,Z321⟩,⟨Z1322,(R Z4802 u22 22),Z1322,Z1322⟩,⟨(R u39 Z1999 39),Z5592,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2787,Z6839,Z2787,Z2787⟩⟩,⟨⟨Z519,Z4084,Z7805,Z519⟩,⟨(R u124 Z1448 124),(R Z4954 u22 22),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2233,Z6002,Z2233,Z2233⟩,⟨(R u124 Z3092 124),(R Z6976 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,Z7251,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4375,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5268,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6362,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3713,(R (R Z7441 u16 16) u80 80),Z176⟩,⟨(R u93 Z1082 93),Z4599,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,(R Z5443 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,(R Z3988 u20 20),(R Z7636 u88 88),Z356⟩,⟨Z1354,Z4828,Z1354,Z1354⟩,⟨(R u120 Z2068 120),Z5642,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6880 u128 128),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z548,Z4198,Z548,Z548⟩,⟨(R u29 Z1474 29),Z4981,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u42 Z2255 42),Z6074,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7016,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R (R Z7296 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z927,Z4423,Z927,Z927⟩,⟨Z1789,(R (R Z5322 u20 20) u22 22),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3759,(R (R Z7459 u16 16) u80 80),Z193⟩,⟨Z1158,Z4737,Z1158,Z1158⟩,⟨Z1936,(R Z5476 u22 22),Z1936,Z1936⟩,⟨(R u120 Z2666 120),Z6762,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4010,Z7689,(R Z401 u80 80)⟩,⟨Z1388,Z4859,Z1388,Z1388⟩,⟨(R Z2133 u106 106),Z5711,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z2976 124),(R Z6916 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z573,Z4231,Z573,Z573⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5016,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2313 109),Z6146,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3289 u56 56) u60 60),(R (R Z7077 u16 16) u80 80),(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R Z7382 u128 128),(R u1 Z91 1)⟩,⟨Z970,Z4466,Z970,Z970⟩,⟨Z1826,(R Z5354 u20 20),Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z6535,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,Z3818,(R (R (R Z7482 u16 16) u80 80) u128 128),Z289⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z4778,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z1973,Z5532,Z1973,Z1973⟩,⟨(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R Z6790 u16 16) u80 80),(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R (R Z2758 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z4056,Z7748,(R u42 (R u14 Z472 14) 42)⟩,⟨Z1411,Z4927,Z1411,Z1411⟩,⟨Z2197,Z5899,Z2197,Z2197⟩,⟨(R u124 Z3032 124),(R (R Z6943 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z605,(R Z4296 u20 20),Z605,Z605⟩,⟨(R u29 Z1567 29),(R Z5209 u22 22),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6218,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3353,Z7179,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R Z7231 u88 88),(R u1 Z11 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4347 u22 22),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5242,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2456 u46 46),(R (R Z6322 u16 16) u80 80),(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨Z148,Z3656,(R (R (R Z7428 u16 16) u80 80) u88 88),Z148⟩,⟨(R Z1036 u88 88),Z4536,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1851,(R Z5420 u22 22),Z1851,Z1851⟩,⟨(R u49 Z2587 49),Z6614,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z3887,Z7546,Z332⟩,⟨Z1330,(R Z4808 u22 22),Z1330,Z1330⟩,⟨Z2030,Z5599,Z2030,Z2030⟩,⟨(R u120 Z2815 120),(R Z6847 u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z525,Z4098,Z525,Z525⟩,⟨(R u124 Z1452 124),(R Z4961 u22 22),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨(R (R u124 Z3099 124) u128 128),Z6983,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7256 u128 128),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4380,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u42 Z1723 42),Z5279,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2497 49),Z6386,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z180,Z3719,(R (R Z7445 u16 16) u80 80),Z180⟩,⟨Z1140,Z4619,Z1140,Z1140⟩,⟨Z1867,(R Z5449 u22 22),Z1867,Z1867⟩,⟨Z2628,(R Z6747 u128 128),Z2628,Z2628⟩⟩,⟨⟨Z363,Z3993,(R Z7646 u88 88),Z363⟩,⟨Z1358,Z4837,Z1358,Z1358⟩,⟨(R u120 Z2072 120),Z5658,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u49 Z2895 49),Z6892,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,Z4203,Z556,Z556⟩,⟨(R u93 Z1485 93),Z4990,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2274 124),Z6094,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3216,(R (R Z7038 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R (R Z7303 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z931,Z4428,Z931,Z931⟩,⟨(R Z1813 u103 103),(R Z5329 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6462 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R (R Z7464 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1173,Z4742,Z1173,Z1173⟩,⟨(R Z1946 u46 46),(R Z5502 u22 22),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2673 120),Z6772,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4014,Z7699,(R (R Z405 u80 80) u88 88)⟩,⟨Z1395,Z4870,Z1395,Z1395⟩,⟨(R u42 Z2145 42),Z5724,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u124 Z2987 124),(R Z6931 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z580,Z4250,Z580,Z580⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5028,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2318 109),Z6170,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z7124,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R (R Z7401 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z980,Z4471,Z980,Z980⟩,⟨Z1830,(R Z5364 u20 20),Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6554,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3850,(R (R (R Z7487 u16 16) u80 80) u128 128),Z296⟩,⟨Z1254,(R Z4785 u20 20),Z1254,Z1254⟩,⟨(R u39 Z1978 39),Z5541,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2764 120),Z6811,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z488,(R Z4064 u22 22),(R Z7765 u128 128),Z488⟩,⟨Z1416,(R (R Z4937 u20 20) u22 22),Z1416,Z1416⟩,⟨Z2209,Z5954,Z2209,Z2209⟩,⟨Z3037,Z6949,Z3037,Z3037⟩⟩,⟨⟨(R Z612 u80 80),(R Z4316 u22 22),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5213 u22 22),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),(R Z6246 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3366,(R Z7187 u128 128),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R Z7237 u88 88) u128 128),(R u65 Z19 65)⟩,⟨Z767,(R Z4351 u22 22),Z767,Z767⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5249,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R Z6334 u16 16) u80 80),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨(R Z164 u20 20),Z3680,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z164 u20 20)⟩,⟨(R Z1040 u88 88),Z4555,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1855,(R Z5430 u22 22),Z1855,Z1855⟩,⟨(R u49 Z2591 49),Z6638,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z347,Z3892,Z7590,Z347⟩,⟨Z1341,Z4815,Z1341,Z1341⟩,⟨(R u39 Z2035 39),Z5608,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2822 120),(R Z6855 u128 128),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z536,Z4104,Z536,Z536⟩,⟨Z1456,Z4968,Z1456,Z1456⟩,⟨Z2242,(R (R Z6042 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u124 Z3103 124) u128 128),Z6995,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7266,(R u1 Z36 1)⟩,⟨(R (R Z906 u20 20) u22 22),Z4388,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1751,Z5302,Z1751,Z1751⟩,⟨(R u49 Z2503 49),Z6406,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z185,Z3733,(R (R Z7450 u16 16) u80 80),Z185⟩,⟨(R Z1145 u88 88),Z4690,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5458 u22 22),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6751,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z372,Z3998,(R Z7654 u88 88),Z372⟩,⟨Z1364,Z4843,Z1364,Z1364⟩,⟨(R Z2078 u103 103),Z5671,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2933 113),Z6903,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,Z4210,Z561,Z561⟩,⟨(R u93 Z1490 93),Z5001,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2285 124),Z6114,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3237,(R (R Z7068 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R Z7308 u88 88),(R u65 Z68 65)⟩,⟨Z936,Z4434,Z936,Z936⟩,⟨Z1818,(R Z5335 u20 20),Z1818,Z1818⟩,⟨(R u113 Z2521 113),(R Z6482 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3793,(R (R Z7470 u16 16) u80 80),(R u14 Z256 14)⟩,⟨Z1193,(R Z4768 u20 20),Z1193,Z1193⟩,⟨Z1962,Z5515,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4027,Z7734,(R u65 Z434 65)⟩,⟨Z1403,Z4893,Z1403,Z1403⟩,⟨(R (R u42 Z2157 42) u46 46),Z5760,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z3018,(R (R Z6935 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4256 u20 20) u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1553,(R (R Z5193 u20 20) u22 22),Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z7150,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R Z7409 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z986,Z4480,Z986,Z986⟩,⟨Z1834,(R Z5373 u20 20),Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R Z6567 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3857,(R Z7502 u88 88),Z300⟩,⟨(R u93 Z1287 93),(R Z4789 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1987 39),Z5553,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2772 120),(R Z6820 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4071,(R Z7775 u128 128),(R (R Z508 u78 78) u106 106)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4941 u20 20),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2214,(R (R Z5970 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3044,Z6961,Z3044,Z3044⟩⟩,⟨⟨(R Z616 u80 80),(R Z4320 u22 22),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1591 93),Z5222,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2398 45),Z6266,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,(R (R Z7191 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7247 u128 128),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R Z4368 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5259,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z6347 u16 16) u80 80) u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z172,Z3707,(R (R Z7436 u16 16) u80 80),Z172⟩,⟨(R u29 Z1057 29),Z4568,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1859,(R Z5434 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6666,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3982,Z7612,(R Z351 u103 103)⟩,⟨Z1348,Z4821,Z1348,Z1348⟩,⟨Z2043,Z5619,Z2043,Z2043⟩,⟨(R u120 Z2872 120),Z6863,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z544,(R Z4191 u20 20),Z544,Z544⟩,⟨Z1460,Z4974,Z1460,Z1460⟩,⟨Z2247,Z6058,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7002,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7276,(R u1 Z40 1)⟩,⟨Z922,Z4417,Z922,Z922⟩,⟨(R Z1762 u106 106),(R (R Z5316 u20 20) u22 22),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3739,(R (R Z7454 u16 16) u80 80),Z189⟩,⟨Z1149,Z4708,Z1149,Z1149⟩,⟨(R Z1920 u103 103),(R Z5467 u22 22),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2660 120),Z6755,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z383,Z4006,(R Z7667 u88 88),Z383⟩,⟨Z1380,Z4850,Z1380,Z1380⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5693,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u42 Z2956 42),Z6908,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨Z565,Z4216,Z565,Z565⟩,⟨(R u93 Z1496 93),Z5007,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2302 45),Z6130,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7072 u16 16) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3582,(R Z7361 u128 128),Z87⟩,⟨(R Z960 u20 20),Z4447,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,(R Z5343 u20 20),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6502,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3800,(R (R Z7476 u16 16) u80 80),Z276⟩,⟨(R Z1198 u88 88),Z4772,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1969,Z5522,Z1969,Z1969⟩,⟨(R Z2731 u125 125),(R (R Z6785 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z455,Z4047,Z7741,Z455⟩,⟨Z1407,Z4923,Z1407,Z1407⟩,⟨(R (R u42 Z2162 42) u46 46),Z5802,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u124 Z3028 124),(R (R Z6939 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z595,(R Z4272 u20 20),Z595,Z595⟩,⟨(R u29 Z1557 29),(R Z5198 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6198,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3339,Z7174,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R (R Z7414 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1019,Z4510,Z1019,Z1019⟩,⟨Z1838,(R Z5384 u20 20),Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3875,(R Z7510 u88 88),(R u39 Z316 39)⟩,⟨Z1304,(R Z4798 u20 20),Z1304,Z1304⟩,⟨(R u39 Z1994 39),Z5576,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 Z2776 120),Z6829,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z512,Z4079,(R Z7786 u128 128),Z512⟩,⟨(R u124 Z1443 124),(R Z4947 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2220,Z5986,Z2220,Z2220⟩,⟨(R u124 Z3082 124),(R Z6971 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4328 u22 22),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z5229,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3410,(R (R Z7195 u16 16) u80 80),Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,(R Z7203 u88 88),(R u1 Z8 1)⟩,⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z4334 u22 22),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R Z1629 u16 16),Z5237,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2441,(R (R Z6311 u16 16) u80 80),Z2441,Z2441⟩⟩,⟨⟨(R u65 Z130 65),Z3651,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z1030,Z4531,Z1030,Z1030⟩,⟨Z1848,(R Z5411 u20 20),Z1848,Z1848⟩,⟨(R u49 Z2578 49),(R Z6599 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z328,Z3884,(R Z7530 u128 128),Z328⟩,⟨Z1323,(R Z4803 u22 22),Z1323,Z1323⟩,⟨(R u39 Z2001 39),Z5593,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2803 39),Z6840,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z520,Z4086,Z7806,Z520⟩,⟨(R u124 Z1449 124),(R Z4955 u22 22),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R u124 Z3093 124),(R Z6977 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z7252,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4376,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5271,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z6366,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z177,Z3715,(R (R Z7442 u16 16) u80 80),Z177⟩,⟨(R u93 Z1083 93),Z4600,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R Z5444 u22 22),Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6724,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,(R Z3990 u22 22),(R Z7643 u88 88),Z357⟩,⟨Z1355,Z4829,Z1355,Z1355⟩,⟨Z2069,Z5646,Z2069,Z2069⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6882 u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z550,Z4199,Z550,Z550⟩,⟨(R u29 Z1476 29),Z4982,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u42 Z2257 42),Z6078,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7021 u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R (R Z7298 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z928,Z4424,Z928,Z928⟩,⟨Z1799,(R (R Z5326 u20 20) u22 22),Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R Z6446 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3761,(R (R (R Z7460 u16 16) u80 80) u128 128),Z194⟩,⟨Z1167,Z4738,Z1167,Z1167⟩,⟨Z1937,(R Z5480 u22 22),Z1937,Z1937⟩,⟨(R u120 Z2667 120),(R Z6763 u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4011,Z7691,(R Z402 u88 88)⟩,⟨Z1389,Z4862,Z1389,Z1389⟩,⟨(R u42 Z2138 42),Z5712,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 Z2979 126),(R (R Z6917 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z574,Z4232,Z574,Z574⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5020,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2314 109),Z6154,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7078 u16 16) u80 80),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z7398 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z971,Z4467,Z971,Z971⟩,⟨Z1827,(R Z5357 u20 20),Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6538,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3823,(R (R Z7484 u16 16) u80 80),Z292⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z4779,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z1974,Z5533,Z1974,Z1974⟩,⟨(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R Z6791 u16 16) u80 80),(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4060 u20 20),(R Z7753 u128 128),(R u42 Z475 42)⟩,⟨Z1412,Z4928,Z1412,Z1412⟩,⟨Z2198,(R Z5907 u88 88),Z2198,Z2198⟩,⟨(R u124 Z3033 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z606,(R Z4311 u20 20),Z606,Z606⟩,⟨(R u29 Z1568 29),(R Z5210 u22 22),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),(R (R Z6235 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3355,Z7180,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R Z7232 u88 88),(R u1 Z15 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z4348 u22 22),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5246,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6323 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z159,Z3671,(R (R (R Z7429 u16 16) u80 80) u88 88),Z159⟩,⟨(R Z1037 u88 88),Z4550,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1852,(R Z5421 u22 22),Z1852,Z1852⟩,⟨(R u49 Z2588 49),Z6618,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,Z3888,(R Z7551 u128 128),Z334⟩,⟨Z1332,(R Z4812 u22 22),Z1332,Z1332⟩,⟨(R u39 Z2031 39),Z5602,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2817 120),Z6848,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z528,Z4099,Z528,Z528⟩,⟨Z1453,(R Z4965 u22 22),Z1453,Z1453⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨(R (R u124 Z3100 124) u128 128),Z6987,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7257,(R u65 Z32 65)⟩,⟨Z883,Z4382,Z883,Z883⟩,⟨(R u42 Z1729 42),Z5280,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2498 49),Z6390,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z181,Z3721,(R (R Z7446 u16 16) u80 80),Z181⟩,⟨(R Z1142 u88 88),Z4620,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,(R Z5453 u22 22),Z1868,Z1868⟩,⟨(R (R Z2649 u56 56) u60 60),Z6748,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z365,Z3994,(R (R Z7651 u88 88) u128 128),Z365⟩,⟨Z1359,Z4838,Z1359,Z1359⟩,⟨(R u120 Z2073 120),Z5663,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2921 113),Z6896,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4204,Z557,Z557⟩,⟨(R u93 Z1486 93),Z4991,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2276 124),Z6102,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3232,(R Z7052 u128 128),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R (R Z7304 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z932,Z4430,Z932,Z932⟩,⟨(R Z1814 u103 103),(R Z5330 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6466 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R (R Z7466 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1187,Z4745,Z1187,Z1187⟩,⟨(R Z1948 u46 46),Z5510,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z2674 124),(R Z6778 u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z406,Z4015,Z7706,Z406⟩,⟨Z1400,Z4871,Z1400,Z1400⟩,⟨(R u42 Z2150 42),Z5738,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u126 Z2990 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z581,Z4251,Z581,Z581⟩,⟨(R u93 Z1531 93),Z5042,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z7131,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R (R Z7402 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z983,Z4472,Z983,Z983⟩,⟨Z1831,(R Z5367 u20 20),Z1831,Z1831⟩,⟨(R u113 Z2551 113),Z6558,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3852,(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z297 u78 78)⟩,⟨(R u29 Z1255 29),(R Z4786 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1980 39),Z5542,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u126 Z2768 126),(R Z6817 u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z499,Z4065,Z7769,Z499⟩,⟨Z1419,(R Z4938 u20 20),Z1419,Z1419⟩,⟨Z2210,Z5958,Z2210,Z2210⟩,⟨Z3038,Z6951,Z3038,Z3038⟩⟩,⟨⟨(R Z613 u80 80),(R Z4317 u22 22),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5216 u22 22),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z6254,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3372,(R (R Z7188 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7238,(R u65 Z20 65)⟩,⟨Z768,(R Z4352 u22 22),Z768,Z768⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5253,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2466,(R (R Z6342 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R Z165 u20 20),Z3682,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R Z165 u20 20)⟩,⟨(R Z1041 u88 88),Z4556,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1856,(R Z5431 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z6651 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3974,(R Z7596 u128 128),(R Z348 u103 103)⟩,⟨Z1342,Z4816,Z1342,Z1342⟩,⟨(R u39 Z2037 39),Z5611,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2839 u103 103),Z6856,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z539,Z4119,Z539,Z539⟩,⟨(R u124 Z1457 124),Z4969,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u42 Z2243 42),Z6046,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6996,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z7272,(R u1 Z37 1)⟩,⟨(R Z907 u20 20),Z4399,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1759 u106 106),Z5306,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2505 49),Z6410,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3735,(R (R Z7451 u16 16) u80 80),Z186⟩,⟨Z1146,Z4691,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5459 u22 22),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6752 u88 88),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z3999,(R (R Z7659 u88 88) u128 128),(R Z375 u16 16)⟩,⟨Z1368,Z4844,Z1368,Z1368⟩,⟨Z2083,Z5674,Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z6905 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4211,Z562,Z562⟩,⟨(R u93 Z1491 93),Z5002,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2287 124),Z6118,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7069 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,Z7353,(R u65 Z69 65)⟩,⟨(R Z957 u20 20),Z4435,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1819,(R Z5339 u20 20),Z1819,Z1819⟩,⟨Z2522,(R Z6486 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u14 Z262 14),Z3794,(R (R Z7472 u16 16) u80 80),(R u14 Z262 14)⟩,⟨(R Z1195 u88 88),(R Z4769 u22 22),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨(R u113 Z2713 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4028,Z7735,(R u65 Z441 65)⟩,⟨Z1404,Z4897,Z1404,Z1404⟩,⟨(R (R u42 Z2158 42) u46 46),Z5774,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R Z3021 u60 60),(R (R Z6936 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4258 u20 20),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5194 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),(R Z6186 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,Z7154,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u65 Z116 65)⟩,⟨Z988,Z4491,Z988,Z988⟩,⟨Z1835,(R Z5376 u20 20),Z1835,Z1835⟩,⟨(R u113 Z2555 113),Z6570,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z3861,(R Z7503 u88 88),Z308⟩,⟨(R u93 Z1292 93),(R Z4790 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1989 39),Z5554,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2773 120),(R Z6822 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z509 u106 106),Z4072,Z7776,(R Z509 u106 106)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z4942 u20 20),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2215,Z5974,Z2215,Z2215⟩,⟨Z3051,Z6962,Z3051,Z3051⟩⟩,⟨⟨(R Z617 u80 80),(R Z4322 u22 22),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1592 93),Z5224,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z6270,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,(R (R Z7192 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7248,(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4370,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5262,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6350,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z173,Z3708,(R (R Z7437 u16 16) u80 80),Z173⟩,⟨(R u93 Z1070 93),Z4572,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R Z5437 u22 22),Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6694,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3983,Z7614,(R Z352 u103 103)⟩,⟨Z1349,Z4825,Z1349,Z1349⟩,⟨Z2045,Z5620,Z2045,Z2045⟩,⟨(R u120 Z2878 120),Z6867,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z545,(R Z4192 u20 20),Z545,Z545⟩,⟨(R u29 Z1468 29),Z4978,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2249,Z6062,Z2249,Z2249⟩,⟨(R u126 Z3202 126),Z7004,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R Z7277 u128 128),(R u1 Z41 1)⟩,⟨Z923,Z4418,Z923,Z923⟩,⟨(R Z1763 u106 106),(R (R Z5317 u20 20) u22 22),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z3741,(R (R Z7455 u16 16) u80 80),Z190⟩,⟨Z1152,Z4734,Z1152,Z1152⟩,⟨Z1924,(R Z5468 u22 22),Z1924,Z1924⟩,⟨(R u120 Z2661 120),Z6757,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z386,Z4007,(R Z7668 u88 88),Z386⟩,⟨Z1381,Z4853,Z1381,Z1381⟩,⟨(R u109 Z2121 109),Z5697,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u42 Z2966 42),Z6909,(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨Z567,Z4218,Z567,Z567⟩,⟨(R (R u93 Z1499 93) u125 125),Z5011,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2306 45),Z6134,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3263 u125 125),(R (R Z7073 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7362,Z88⟩,⟨Z967,Z4448,Z967,Z967⟩,⟨Z1823,(R Z5347 u20 20),Z1823,Z1823⟩,⟨(R u49 Z2526 49),Z6506,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z3808,(R (R Z7477 u16 16) u80 80),Z277⟩,⟨(R Z1199 u88 88),Z4773,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1970,Z5523,Z1970,Z1970⟩,⟨Z2734,(R (R Z6786 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4048,Z7742,Z459⟩,⟨Z1408,Z4924,Z1408,Z1408⟩,⟨Z2189,Z5806,Z2189,Z2189⟩,⟨(R u124 Z3029 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z599,(R Z4276 u20 20),Z599,Z599⟩,⟨(R u29 Z1564 29),(R Z5199 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6202,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3341,Z7175,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z7415 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1023,Z4511,Z1023,Z1023⟩,⟨Z1840,(R Z5385 u20 20),Z1840,Z1840⟩,⟨Z2574,Z6579,Z2574,Z2574⟩⟩,⟨⟨Z317,Z3880,Z7518,Z317⟩,⟨Z1307,(R Z4799 u22 22),Z1307,Z1307⟩,⟨(R u39 Z1995 39),Z5580,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u126 Z2777 126),Z6830,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z513,Z4080,(R Z7793 u128 128),Z513⟩,⟨Z1445,(R Z4951 u20 20),Z1445,Z1445⟩,⟨Z2222,Z5990,Z2222,Z2222⟩,⟨(R u124 Z3086 124),(R Z6973 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4329 u22 22),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1604,Z5230,Z1604,Z1604⟩,⟨(R u109 Z2421 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,(R (R Z7196 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R Z7227 u88 88),(R u1 Z9 1)⟩,⟨Z724,(R Z4336 u22 22),Z724,Z724⟩,⟨(R Z1630 u16 16),Z5238,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2443,(R (R Z6314 u16 16) u80 80),Z2443,Z2443⟩⟩,⟨⟨Z139,Z3652,(R (R (R Z7426 u16 16) u80 80) u88 88),Z139⟩,⟨Z1031,Z4532,Z1031,Z1031⟩,⟨Z1849,(R Z5418 u22 22),Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z6602,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3885,Z7533,Z329⟩,⟨Z1327,(R Z4804 u22 22),Z1327,Z1327⟩,⟨(R u39 Z2002 39),Z5597,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2807 39),Z6841,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z522,Z4087,(R Z7816 u128 128),Z522⟩,⟨Z1450,(R Z4957 u22 22),Z1450,Z1450⟩,⟨Z2236,Z6014,Z2236,Z2236⟩,⟨(R u124 Z3094 124),(R Z6980 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7253,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4378,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5272,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),Z6374,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z178,Z3716,(R (R (R Z7443 u16 16) u80 80) u128 128),Z178⟩,⟨Z1091,Z4602,Z1091,Z1091⟩,⟨Z1865,(R Z5445 u22 22),Z1865,Z1865⟩,⟨(R u113 Z2617 113),Z6729,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,(R Z3991 u22 22),(R Z7644 u88 88),Z359⟩,⟨Z1356,Z4832,Z1356,Z1356⟩,⟨(R u120 Z2070 120),Z5654,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z6886 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z551,Z4200,Z551,Z551⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4985,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2260,Z6086,Z2260,Z2260⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7030 u128 128),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R (R Z7299 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z929,Z4425,Z929,Z929⟩,⟨Z1800,(R Z5327 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R Z6454 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R (R Z7461 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1171,Z4740,Z1171,Z1171⟩,⟨Z1943,(R Z5494 u22 22),Z1943,Z1943⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4012,(R Z7696 u128 128),(R (R Z403 u80 80) u88 88)⟩,⟨Z1391,Z4863,Z1391,Z1391⟩,⟨(R u42 Z2139 42),Z5719,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z6920 u88 88),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z575,Z4235,Z575,Z575⟩,⟨(R u93 Z1527 93),Z5023,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z6158,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R (R Z7080 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z972,Z4468,Z972,Z972⟩,⟨Z1828,(R Z5358 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6542,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3830,(R (R (R Z7485 u16 16) u80 80) u128 128),(R Z294 u78 78)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4783,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1975,Z5536,Z1975,Z1975⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4062 u22 22),Z7757,(R u14 Z476 14)⟩,⟨Z1413,Z4932,Z1413,Z1413⟩,⟨Z2199,Z5923,Z2199,Z2199⟩,⟨(R u124 Z3034 124),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z607,(R Z4312 u20 20),Z607,Z607⟩,⟨(R u29 Z1569 29),(R Z5211 u22 22),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),Z6238,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3357,Z7182,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,(R Z7234 u88 88),(R u1 Z16 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4349 u22 22),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5247,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R Z6326 u16 16) u80 80),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨(R Z162 u20 20),Z3672,(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z162 u20 20)⟩,⟨(R Z1038 u88 88),Z4551,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,(R Z5425 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2589 49),Z6622,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,Z3889,Z7553,Z340⟩,⟨Z1333,Z4813,Z1333,Z1333⟩,⟨(R u39 Z2032 39),Z5603,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2818 120),Z6849,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,⟨(R u124 Z1454 124),Z4966,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R (R u124 Z3101 124) u128 128),Z6992,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7258,(R u65 Z34 65)⟩,⟨(R (R Z904 u20 20) u22 22),Z4383,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1735,Z5284,Z1735,Z1735⟩,⟨(R u49 Z2500 49),Z6394,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z183,Z3722,(R (R Z7447 u16 16) u80 80),Z183⟩,⟨(R Z1143 u88 88),Z4675,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1869,(R Z5454 u22 22),Z1869,Z1869⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6749 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z366,Z3995,(R Z7652 u88 88),Z366⟩,⟨Z1360,Z4839,Z1360,Z1360⟩,⟨(R u120 Z2075 120),Z5666,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u113 Z2927 113),Z6901,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,Z4207,Z559,Z559⟩,⟨(R u93 Z1487 93),Z4993,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2277,Z6106,Z2277,Z2277⟩,⟨Z3234,(R (R Z7053 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R (R Z7305 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z933,Z4431,Z933,Z933⟩,⟨Z1815,(R Z5331 u20 20),Z1815,Z1815⟩,⟨(R u113 Z2518 113),(R Z6470 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z233 65)⟩,⟨Z1190,Z4746,Z1190,Z1190⟩,⟨(R Z1950 u46 46),Z5511,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u49 Z2682 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4016,(R Z7711 u128 128),(R u1 Z408 1)⟩,⟨Z1401,Z4875,Z1401,Z1401⟩,⟨(R u42 Z2151 42),Z5742,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2999,(R (R Z6933 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z585,Z4252,Z585,Z585⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5046,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2321 109),(R (R Z6175 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,(R Z7136 u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R (R Z7403 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z984,Z4475,Z984,Z984⟩,⟨Z1832,(R Z5368 u20 20),Z1832,Z1832⟩,⟨(R u113 Z2552 113),Z6562,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3854,Z7492,(R Z298 u78 78)⟩,⟨(R u93 Z1281 93),(R Z4787 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),Z5545,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2770,(R Z6818 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z506 u78 78),Z4067,Z7770,(R Z506 u78 78)⟩,⟨Z1425,(R Z4939 u20 20),Z1425,Z1425⟩,⟨Z2211,Z5962,Z2211,Z2211⟩,⟨Z3042,Z6954,Z3042,Z3042⟩⟩,⟨⟨(R Z614 u80 80),(R Z4318 u22 22),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1583 93),(R Z5217 u22 22),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6258,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3373,(R (R Z7189 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7241,(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R Z4366 u22 22),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨Z2472,(R (R Z6343 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z166 u20 20),Z3683,(R (R Z7434 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z1042,Z4566,Z1042,Z1042⟩,⟨Z1857,(R Z5432 u22 22),Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6658,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3975,Z7597,(R Z349 u103 103)⟩,⟨Z1344,Z4817,Z1344,Z1344⟩,⟨(R u39 Z2039 39),Z5612,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2867 120),Z6857,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z542,Z4120,Z542,Z542⟩,⟨(R u124 Z1458 124),Z4970,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u42 Z2244 42),Z6050,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7000 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7273,(R u1 Z38 1)⟩,⟨Z920,Z4403,Z920,Z920⟩,⟨(R Z1760 u106 106),(R (R Z5313 u20 20) u22 22),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z3737,(R (R (R Z7452 u16 16) u80 80) u128 128),Z187⟩,⟨(R Z1147 u88 88),Z4692,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5463 u22 22),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6753,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4000,(R Z7660 u88 88),(R Z377 u16 16)⟩,⟨Z1369,Z4848,Z1369,Z1369⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5675,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R Z2942 u125 125),Z6906,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z563,Z4212,Z563,Z563⟩,⟨(R u93 Z1493 93),Z5003,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2288 124),(R Z6122 u88 88),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7354,(R u65 Z70 65)⟩,⟨(R Z958 u20 20),Z4436,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1820,(R Z5341 u20 20),Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z6494,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3795,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u14 Z265 14)⟩,⟨(R Z1196 u88 88),Z4770,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,Z5520,Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4032,Z7739,(R u65 Z446 65)⟩,⟨Z1405,(R Z4921 u20 20),Z1405,Z1405⟩,⟨(R (R u42 Z2159 42) u46 46),Z5778,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R Z3023 u60 60),(R (R Z6937 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z593,(R Z4260 u20 20),Z593,Z593⟩,⟨(R u29 Z1555 29),(R Z5196 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6190,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3335,(R Z7157 u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z1017,Z4495,Z1017,Z1017⟩,⟨Z1836,(R Z5377 u20 20),Z1836,Z1836⟩,⟨(R u113 Z2556 113),Z6574,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3866,(R Z7505 u88 88),(R u39 Z309 39)⟩,⟨(R u93 Z1293 93),(R Z4793 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1990 39),Z5558,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z6823 u88 88),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4075,(R Z7781 u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨Z1440,(R Z4943 u20 20),Z1440,Z1440⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨(R u124 Z3080 124),Z6966,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4324 u22 22),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5225,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),Z6278,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3393,(R (R Z7193 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,Z7249,(R u65 Z25 65)⟩,⟨Z776,Z4371,Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5263,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6354 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z174,Z3710,(R (R Z7438 u16 16) u80 80),Z174⟩,⟨(R u93 Z1076 93),Z4587,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1861,(R Z5438 u22 22),Z1861,Z1861⟩,⟨(R u113 Z2613 113),Z6714,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z3984,(R Z7617 u128 128),Z353⟩,⟨Z1350,Z4826,Z1350,Z1350⟩,⟨Z2048,Z5624,Z2048,Z2048⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6868 u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z546,(R Z4194 u22 22),Z546,Z546⟩,⟨(R u29 Z1470 29),Z4979,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2251,Z6066,Z2251,Z2251⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7008 u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R Z7291 u128 128),(R u1 Z42 1)⟩,⟨Z924,Z4419,Z924,Z924⟩,⟨Z1765,(R (R Z5318 u20 20) u22 22),Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z191,Z3756,(R (R Z7457 u16 16) u80 80),Z191⟩,⟨Z1154,(R Z4735 u20 20),Z1154,Z1154⟩,⟨Z1925,(R Z5472 u22 22),Z1925,Z1925⟩,⟨(R u124 Z2663 124),Z6758,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z392,Z4008,(R (R Z7672 u88 88) u128 128),Z392⟩,⟨Z1382,Z4854,Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z5701,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6910,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z568,Z4219,Z568,Z568⟩,⟨Z1500,Z5012,Z1500,Z1500⟩,⟨(R u45 Z2307 45),Z6138,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3274,(R (R Z7074 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z7364,(R u1 Z89 1)⟩,⟨Z968,Z4451,Z968,Z968⟩,⟨Z1824,(R Z5351 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2528 49),Z6518,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z285,Z3811,(R (R (R Z7478 u16 16) u80 80) u128 128),Z285⟩,⟨Z1200,Z4774,Z1200,Z1200⟩,⟨Z1971,Z5527,Z1971,Z1971⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6787 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u14 Z465 14),Z4054,Z7746,(R u14 Z465 14)⟩,⟨Z1409,Z4925,Z1409,Z1409⟩,⟨Z2191,Z5810,Z2191,Z2191⟩,⟨(R u124 Z3030 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z600,(R Z4280 u20 20),Z600,Z600⟩,⟨(R u29 Z1565 29),(R Z5202 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6206,Z2382,Z2382⟩,⟨Z3351,(R Z7176 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z7421 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1024,Z4515,Z1024,Z1024⟩,⟨Z1845,(R Z5389 u20 20),Z1845,Z1845⟩,⟨Z2575,Z6586,Z2575,Z2575⟩⟩,⟨⟨(R u39 Z319 39),Z3881,Z7522,(R u39 Z319 39)⟩,⟨Z1310,(R Z4800 u22 22),Z1310,Z1310⟩,⟨(R u39 Z1996 39),Z5587,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u126 Z2778 126),Z6831,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z515,Z4082,Z7797,Z515⟩,⟨(R u124 Z1446 124),(R Z4952 u22 22),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨(R u124 Z3087 124),(R Z6974 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4330 u22 22),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1606,Z5234,Z1606,Z1606⟩,⟨(R u109 Z2424 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3424,(R (R Z7198 u16 16) u80 80),Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39009 ok39009)
