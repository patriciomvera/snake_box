import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s26430 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1144013269854871604) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 9372026971011221946454) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443449541) (lf 140753059053672) (lf 16443449541) (lf 16443449541)) (lf 9372058511608756486326)) (node (node (lf 900812293645844612) (lf 1135006070465789968) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973625493) (lf 140754334040102) (lf 101716973625493) (lf 101716973625493)) (lf 1876131) (lf 3490065)) (node (node (lf 5972860937) (lf 1135039055815114780) (lf 5972860937) (lf 5972860937)) (node (lf 2072765) (lf 1130538762373087342) (lf 2072765) (lf 2072765)) (lf 132506789159081) (lf 3244369)) (node (node (lf 8486322024707362447522) (lf 9372026947921477763116) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99135754527527676485877768) (lf 792716007721582612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129722695761) (lf 98966985670672))) (node (node (node (lf 1089541) (lf 1080981565829988419) (lf 1089541) (lf 1089541)) (node (lf 11142328842320922066958) (lf 1130522262853320712) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 103367511432038939215052822) (lf 140753461772398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056435)) (node (node (lf 9887652990688889487364) (lf 774711497837576220) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578662) (lf 107764488560708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7852630117) (lf 3326245)) (node (node (lf 303139) (lf 810740298346299432) (lf 303139) (lf 303139)) (node (lf 565315) (lf 828753600028393480) (lf 565315) (lf 565315)) (lf 68727060930661) (lf 3539297)) (node (node (lf 128104447402149) (lf 8855401021365870575662) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 936849887629803542) (lf 128107132035209) (lf 128107132035209)) (lf 132507057660081) (lf 98960543219740))) (node (node (node (lf 11074117765) (lf 95660598853648) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 1130494775464869902) (lf 11879702701) (lf 11879702701)) (node (lf 6510288969) (lf 1153040265150922822) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902398014)) (node (node (lf 44531361882121) (lf 810743593928343580) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639157) (lf 1130533261996294212) (lf 12416639157) (lf 12416639157)) (lf 1892455) (lf 3277107)) (node (node (lf 88255274378863047984037892) (lf 1134999473396383784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613957) (lf 8560172030501967134728) (lf 1613957) (lf 1613957)) (lf 16980484325) (lf 3375473)) (node (node (lf 6789194545579406164104) (lf 9371846808334429126708) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15839297676) (lf 882802295128490022) (lf 15839297676) (lf 15839297676)) (lf 2007157) (lf 774711505823563816))) (node (node (node (lf 13355786375) (lf 963864884028997648) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 140754333909014) (lf 12148170899) (lf 12148170899)) (lf 8389402717) (lf 3326211)) (node (node (lf 12147925139) (lf 100062001020956) (lf 12147925139) (lf 12147925139)) (node (lf 1548467) (lf 1130531063778312272) (lf 1548467) (lf 1548467)) (lf 16577781959) (lf 3522875)) (node (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 936845488912203788) (lf 57729796874311) (lf 57729796874311)) (lf 16175194343) (lf 3416479)) (node (node (lf 1417261) (lf 9371909859828724056118) (lf 1417261) (lf 1417261)) (node (lf 1513271052884049936) (lf 129754721550444) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 7986896951) (lf 107213927219244)))) (node (node (node (node (lf 1335429) (lf 1135014320695902262) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1144052852273938528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134154915823812) (lf 140753998577782) (lf 134154915823812) (lf 134154915823812)) (lf 7852597337)) (node (node (lf 1006739467) (lf 1135007169977434128) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 138001864065092) (lf 134702322458773) (lf 134702322458773)) (lf 1892515) (lf 3408153)) (node (node (lf 153937533648904) (lf 7379472340983537303592) (lf 153937533648904) (lf 153937533648904)) (node (lf 4228309039) (lf 140754334695542) (lf 4228309039) (lf 4228309039)) (lf 1049465172316979368) (lf 3424599)) (node (node (lf 1384489) (lf 7896017207143898185774) (lf 1384489) (lf 1384489)) (node (lf 119311039013063) (lf 101166882127892) (lf 119311039013063) (lf 119311039013063)) (lf 1657386792527921232) (lf 10939531280))) (node (node (node (lf 4630585349) (lf 1144031966183538774) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221931) (lf 1130537656016338952) (lf 131403519221931) (lf 131403519221931)) (node (lf 135804250415255) (lf 7969885260326791331908) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347516)) (node (node (lf 1171471) (lf 963862685005709340) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 138003206307928) (lf 135802102669491) (lf 135802102669491)) (lf 7852564517) (lf 3309863)) (node (node (lf 1351843) (lf 819747497601056808) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 972874285662797832) (lf 1614019) (lf 1614019)) (lf 13429734148749317144620) (lf 3260771)) (node (node (lf 101716168335497) (lf 1135002771931267118) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 792724804888477732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141303419117745) (lf 109964249595932))) (node (node (node (lf 13221798021) (lf 117653515763728) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 140754333843470) (lf 16174686383) (lf 16174686383)) (node (lf 14564384969) (lf 9076843033735778336848) (lf 14564384969) (lf 14564384969)) (lf 1153061709118619886)) (node (node (lf 1225023080250834952) (lf 95663954444316) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101717040857256) (lf 140750642249755) (lf 101717040857256) (lf 101717040857256)) (lf 7047274535) (lf 3506485)) (node (node (lf 95119098552453) (lf 6641611587432091074604) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430052551) (lf 8560181037701221892104) (lf 14430052551) (lf 14430052551)) (lf 1957999) (lf 3506545)) (node (node (lf 8560118009301034123400) (lf 9371909858729212428340) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16040730767) (lf 882806693175001126) (lf 16040730767) (lf 16040730767)) (lf 8389566517) (lf 92369916264488))) (node (node (node (lf 13355901063) (lf 810743593928343568) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 96768164323366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8523620447) (lf 3482023)) (node (node (lf 3691175955) (lf 963880277192015900) (lf 3691175955) (lf 3691175955)) (node (lf 2056371) (lf 1130531064315183192) (lf 2056371) (lf 2056371)) (lf 1908841) (lf 3195205)) (node (node (lf 56628540203047) (lf 7896107278036934131756) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 1107982274752593932) (lf 57729259986953) (lf 57729259986953)) (lf 16175194287) (lf 3539325)) (node (node (lf 11068532865973856059428) (lf 9298239977124063477814) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16174948553) (lf 17181376688) (lf 16174948553) (lf 16174948553)) (lf 69826975260759) (lf 878300895061114926)))) (node (node (node (node (lf 1335431) (lf 109962102308936) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 1130484879457419272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134154915709076) (lf 1044949475108126800) (lf 134154915709076) (lf 134154915709076)) (lf 206716105719896)) (node (node (lf 11476787339) (lf 1080981565829988368) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 138004279984232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990851) (lf 3391773)) (node (node (lf 221195) (lf 9371720700947792756776) (lf 221195) (lf 221195)) (node (lf 1548465) (lf 828743704423596040) (lf 1548465) (lf 1548465)) (lf 16040960235) (lf 3440987)) (node (node (lf 57727112224777) (lf 9371756733043346669614) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1071957876316946452) (lf 128106595147913) (lf 128106595147913)) (lf 141303419363561) (lf 138549404860432))) (node (node (node (lf 2483200005) (lf 138546787385411) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 1130494775330652172) (lf 131403384971407) (lf 131403384971407)) (node (lf 972895731106496662) (lf 8560226106682844512324) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304224719085)) (node (node (lf 1171595) (lf 783720896249823260) (lf 1171595) (lf 1171595)) (node (lf 100617327796375) (lf 138005085356148) (lf 100617327796375) (lf 100617327796375)) (lf 15638241477) (lf 3375405)) (node (node (lf 1351717) (lf 8855337967672552390696) (lf 1351717) (lf 1351717)) (node (lf 1459221259681833026) (lf 140749300629512) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16980484331) (lf 3211625)) (node (node (lf 97318121808009) (lf 9372080992216517935150) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246156182241290) (lf 972874287541846052) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 9445818463007429755056) (lf 6442999836))) (node (node (node (lf 4764803079) (lf 139646432673808) (lf 4764803079) (lf 4764803079)) (node (lf 16174686377) (lf 138001058529300) (lf 16174686377) (lf 16174686377)) (node (lf 1007709) (lf 1153056759033544792) (lf 1007709) (lf 1007709)) (lf 17249067261)) (node (node (lf 12013707411) (lf 819754091852234780) (lf 12013707411) (lf 12013707411)) (node (lf 1007677) (lf 1130522267014070342) (lf 1007677) (lf 1007677)) (lf 6912794663) (lf 3473719)) (node (node (lf 99517413499013) (lf 9297942734051098345516) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 9076734907762302648328) (lf 127008023044231) (lf 127008023044231)) (lf 69826572574767) (lf 3424633)) (node (node (lf 3154468875) (lf 9298239976024551850036) (lf 3154468875) (lf 3154468875)) (node (lf 15973613710) (lf 9076734924254977064998) (lf 15973613710) (lf 15973613710)) (lf 16443662517) (lf 1144006672784883747))) (node (node (node (lf 2751602697) (lf 1080959575597105168) (lf 2751602697) (lf 2751602697)) (node (lf 11363464594523139899412) (lf 1130511269750145062) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1585320401457348688) (lf 3211529)) (node (node (lf 14429642899) (lf 1144024264971190300) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 140754334449752) (lf 4094074925) (lf 4094074925)) (lf 7584161833) (lf 3211591)) (node (node (lf 100617059377319) (lf 963864884700430380) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 792724803412082702) (lf 57730333745221) (lf 57730333745221)) (lf 17114718439) (lf 3441023)) (node (node (lf 97318390292645) (lf 9371909869724328706120) (lf 97318390292645) (lf 97318390292645)) (node (lf 1990867) (lf 972891880533196880) (lf 1990867) (lf 1990867)) (lf 135805995245751) (lf 900827139937992756)))) (node (node (node (node (lf 1597579) (lf 1135017070347386952) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 138001058430984) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426780905495) (lf 140751985377368) (lf 65426780905495) (lf 65426780905495)) (lf 1007731)) (node (node (lf 24740152582155) (lf 138546787385360) (lf 24740152582155) (lf 24740152582155)) (node (lf 30239992635415) (lf 138005085290612) (lf 30239992635415) (lf 30239992635415)) (lf 7315726437) (lf 3522845)) (node (node (lf 10478164998020038606860) (lf 7895990182247599030312) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17248493745) (lf 792723703497785352) (lf 17248493745) (lf 17248493745)) (lf 1941613) (lf 3440993)) (node (node (lf 1333122667058069512) (lf 9297978763947629002798) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 119310502109321) (lf 101166882144278) (lf 119310502109321) (lf 119310502109321)) (lf 141303419347177) (lf 94568939094044))) (node (node (node (lf 10000343173) (lf 1144052852273938499) (lf 10000343173) (lf 10000343173)) (node (lf 1071953480082866318) (lf 138001058463756) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 6510288983) (lf 7969930297422576746566) (lf 6510288983) (lf 6510288983)) (lf 1139548161054703804)) (node (node (lf 1433743) (lf 94564442800156) (lf 1433743) (lf 1433743)) (node (lf 1107986675685277862) (lf 1130512371275055172) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16443547845) (lf 3359023)) (node (node (lf 29140078338053) (lf 8855401018067335692328) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646789) (lf 140749837500424) (lf 1646789) (lf 1646789)) (lf 132507057823917) (lf 3162479)) (node (node (lf 128104447385737) (lf 7896107282434980642868) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906414733) (lf 1071957877390688292) (lf 15906414733) (lf 15906414733)) (lf 16443662547) (lf 138546787147804))) (node (node (node (lf 4765048839) (lf 92365419511824) (lf 4765048839) (lf 4765048839)) (node (lf 3691405331) (lf 140754333892628) (lf 3691405331) (lf 3691405331)) (lf 679963) (lf 3162371)) (node (node (lf 1220629) (lf 1080962874132037660) (lf 1220629) (lf 1220629)) (node (lf 1007679) (lf 1130537660177088582) (lf 1007679) (lf 1007679)) (lf 15638257831) (lf 3391803)) (node (node (lf 8412526040113757855906) (lf 7896017206044386557996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 792723703766220812) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735787) (lf 3187075)) (node (node (lf 15772000427) (lf 9371846809433940754486) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192777) (lf 108864000622662) (lf 62128917192777) (lf 62128917192777)) (lf 16443547829) (lf 900827139401121836))) (node (node (node (lf 79791760605864921497911300) (lf 900818886352863248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716973740197) (lf 1130533259983028262) (lf 101716973740197) (lf 101716973740197)) (lf 1892581) (lf 3244303)) (node (node (lf 963870385950048390) (lf 1144031961552699420) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 1130538761970434152) (lf 8389107757) (lf 8389107757)) (lf 132506789404873) (lf 3457353)) (node (node (lf 127005875314855) (lf 1080958476085887020) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 972874286065451022) (lf 48933703852041) (lf 48933703852041)) (lf 9372026984762366017710) (lf 10938974224)) (node (node (lf 130303739125901) (lf 1080981565830070358) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564352149) (lf 1062968271127281752) (lf 14564352149) (lf 14564352149)) (lf 1144050111280365750) (lf 98962489499700))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021519816441908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 9372081014206750490710) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564237461) (lf 140753327489132) (lf 14564237461) (lf 14564237461)) (lf 7986913385)) (node (node (lf 900812293645844612) (lf 1144013269854748688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025317) (lf 12349472795) (lf 134702591025317) (lf 134702591025317)) (lf 1925351) (lf 3522833)) (node (node (lf 153933104447496) (lf 1144046255204073500) (lf 153933104447496) (lf 153933104447496)) (node (lf 12685058221) (lf 140754334629998) (lf 12685058221) (lf 12685058221)) (lf 1080992019110461640) (lf 3162451)) (node (node (lf 8486285992611741450374) (lf 9372080991117006307372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99135754527527676485861384) (lf 828744804740546580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1657386792662171752) (lf 109955995164688))) (node (node (node (lf 872488965) (lf 1135024762163740739) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 1130531058946473992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038389123694614) (lf 140753864425588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056427)) (node (node (lf 11610988683) (lf 783718697226534940) (lf 11610988683) (lf 11610988683)) (node (lf 11437512784544503578646) (lf 138001864130628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7315693637) (lf 3162407)) (node (node (lf 319523) (lf 9297969753449839362088) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7969741112153366380552) (lf 581699) (lf 581699)) (lf 62129722662957) (lf 3162467)) (node (node (lf 101716705222823) (lf 9298122879135705120814) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107668906121) (lf 972878684648833046) (lf 128107668906121) (lf 128107668906121)) (lf 141303419314385) (lf 100060054863900))) (node (node (node (lf 13221601413) (lf 98959536390160) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 138000521609230) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288969) (lf 8560262142076933308496) (lf 6510288969) (lf 6510288969)) (lf 14093884496544365527102)) (node (node (lf 1224988445433233416) (lf 819750793317302300) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107974313) (lf 1130534361507938372) (lf 101717107974313) (lf 101717107974313)) (lf 7449944167) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 1144006672785342504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1153029265873731592) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 3408241)) (node (node (lf 8560118009301034123428) (lf 963869282746941492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129756332327052) (lf 936845490657034278) (lf 129756332327052) (lf 129756332327052)) (lf 8389566579) (lf 819747502097350696))) (node (node (node (lf 11208351879) (lf 94564442800144) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 138000521789476) (lf 16308936883) (lf 16308936883)) (lf 6510321693) (lf 3350935)) (node (node (lf 12147925125) (lf 1080963973643681820) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 1130537660848177232) (lf 1548459) (lf 1548459)) (lf 16577781927) (lf 3350935)) (node (node (lf 30239724216359) (lf 7896026213243641315372) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 972874285931233292) (lf 44535120453641) (lf 44535120453641)) (lf 132507192058031) (lf 3441021)) (node (node (lf 59926403964941) (lf 1080963973644025910) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712329) (lf 130854233178222) (lf 1712329) (lf 1712329)) (lf 8523800663) (lf 1135001675037114412)))) (node (node (node (node (lf 1597573) (lf 1144014369366499382) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 9372081028500401651824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118761350267028) (lf 140750643200068) (lf 118761350267028) (lf 118761350267028)) (lf 1693418338862825560)) (node (node (lf 5033271307) (lf 963880277192015888) (lf 5033271307) (lf 5033271307)) (node (lf 6936804533563976614036) (lf 138001998282822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1990891) (lf 3424537)) (node (node (lf 153937533632520) (lf 7895981175048344272936) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341879) (lf 792710509358055432) (lf 8523341879) (lf 8523341879)) (lf 1080992019110232232) (lf 3490135)) (node (node (lf 22542605918217) (lf 810743596881182766) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 140749300727828) (lf 114912455614601) (lf 114912455614601)) (lf 132507192107241) (lf 6442999824))) (node (node (node (lf 1409392645) (lf 131954482479200) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221927) (lf 1130538755527983112) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116164759) (lf 8560181070686570725444) (lf 135804116164759) (lf 135804116164759)) (lf 14020088513050675216444)) (node (node (lf 25839664226315) (lf 92365419511836) (lf 25839664226315) (lf 25839664226315)) (node (lf 101717107859607) (lf 138004280049768) (lf 101717107859607) (lf 101717107859607)) (lf 6778560549) (lf 3326247)) (node (node (lf 1368227) (lf 9297978760649094119464) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1044931879700856840) (lf 1630403) (lf 1630403)) (lf 13429788191944845590572) (lf 3309923)) (node (node (lf 128105521160359) (lf 1144009971320225838) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 828753601907441700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9445818464107210014928) (lf 117653516083228))) (node (node (node (lf 1105927) (lf 6442680336) (lf 1105927) (lf 1105927)) (node (lf 11879686313) (lf 1130494775867523092) (lf 11879686313) (lf 11879686313)) (node (lf 14564376776) (lf 9076897076931306881104) (lf 14564376776) (lf 14564376776)) (lf 140754603163894)) (node (node (lf 3422724115) (lf 1080959575597105180) (lf 3422724115) (lf 3422724115)) (node (lf 516157) (lf 140750642700356) (lf 516157) (lf 516157)) (lf 7449927751) (lf 3359031)) (node (node (lf 125905692598437) (lf 6715398563727063498796) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 1153030365385375752) (lf 15503794375) (lf 15503794375)) (lf 62129856929839) (lf 3424627)) (node (node (lf 8560118009301034107016) (lf 1080962874132398132) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040648847) (lf 1044936279760633894) (lf 16040648847) (lf 16040648847)) (lf 7852564533) (lf 92365419733032))) (node (node (node (lf 13356032135) (lf 819750793317302288) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 138000521805862) (lf 1482805) (lf 1482805)) (lf 8523604055) (lf 3514795)) (node (node (lf 3691175943) (lf 109957605818396) (lf 3691175943) (lf 3691175943)) (node (lf 2056363) (lf 1130534362850115672) (lf 2056363) (lf 2056363)) (lf 7584161895) (lf 3293509)) (node (node (lf 88859811084653856798556166) (lf 900814489917128748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 140749300662284) (lf 48933703852101) (lf 48933703852101)) (lf 17114718443) (lf 3359103)) (node (node (lf 11068532857727317475340) (lf 9372026953419035902006) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 972885283463430212) (lf 1728595) (lf 1728595)) (lf 69826975162455) (lf 95668451147822)))) (node (node (node (node (lf 1597575) (lf 109957605818435) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 1130485978969063432) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 140751448506448) (lf 1761367) (lf 1761367)) (lf 206715971502168)) (node (node (lf 93468018966667) (lf 1135024762163740688) (lf 93468018966667) (lf 93468018966667)) (node (lf 9002857884217955877012) (lf 129754184245356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990819) (lf 3440925)) (node (node (lf 10478020865789331144716) (lf 6641611585233067819048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17248526513) (lf 7969660047360073564168) (lf 17248526513) (lf 17248526513)) (lf 15906726059) (lf 3318163)) (node (node (lf 1333088032240467976) (lf 7896026214343152943150) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311039013061) (lf 1107986673335975956) (lf 119311039013061) (lf 119311039013061)) (lf 132507192074417) (lf 138546787147792))) (node (node (node (lf 4630683653) (lf 138551552344160) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 96766419492876) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 9076734940747651481668) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513900345131196)) (node (node (lf 11745222795) (lf 810742494416699420) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 138005219573878) (lf 135801968418967) (lf 135801968418967)) (lf 15638241445) (lf 3391789)) (node (node (lf 29140078370853) (lf 9298059825442386935848) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 936849886690279432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104127639725) (lf 3309929)) (node (node (lf 128104984289445) (lf 819754094670823476) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906513093) (lf 1044931881579905060) (lf 15906513093) (lf 15906513093)) (lf 7986913395) (lf 13087014940))) (node (node (node (lf 1543626759) (lf 819747494782369808) (lf 1543626759) (lf 1543626759)) (node (lf 1080961229026328744) (lf 1130512368053829652) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 761883) (lf 17249067249)) (node (node (lf 12013723795) (lf 900818886352863260) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 1130531063107223622) (lf 516147) (lf 516147)) (lf 16040927463) (lf 3506487)) (node (node (lf 125906229502117) (lf 9371729710346070769708) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 8560262102494514708488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826438324271) (lf 3449251)) (node (node (lf 7181033515) (lf 9372026952319524274228) (lf 7181033515) (lf 7181033515)) (node (lf 130855843971214) (lf 8560262118987189125158) (lf 130855843971214) (lf 130855843971214)) (lf 16980549861) (lf 1144006675268616232))) (node (node (node (lf 4899086345) (lf 1135002771930857488) (lf 4899086345) (lf 4899086345)) (node (lf 11363716799950764785700) (lf 1130512369261789222) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1585320401457315920) (lf 3293449)) (node (node (lf 12282159239) (lf 117654187327516) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 1130533264412213352) (lf 4094074909) (lf 4094074909)) (lf 62129453998121) (lf 3227975)) (node (node (lf 96218610196615) (lf 8855401020266358947884) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 828753600431046670) (lf 48933166948361) (lf 48933166948361)) (lf 140203773452463) (lf 3473791)) (node (node (lf 97318390292621) (lf 1080973869248675912) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 1044949474571255888) (lf 1728659) (lf 1728659)) (lf 140204310323383) (lf 963877534721294388)))) (node (node (node (node (lf 1335443) (lf 1144024264971190307) (lf 1335443) (lf 1335443)) (node (lf 61026049777679) (lf 1130511267736879112) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151174) (lf 140753059119208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007723)) (node (node (lf 15944059559941) (lf 139646433230864) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633258023) (lf 138005219508342) (lf 65424633258023) (lf 65424633258023)) (lf 7852597349) (lf 3178789)) (node (node (lf 85837127663780156267462668) (lf 783718700582027304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2105529) (lf 828752500516749320) (lf 2105529) (lf 2105529)) (lf 68727060930667) (lf 3473761)) (node (node (lf 97318121824421) (lf 9371765740242601426990) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 882802294054748182) (lf 128106595131529) (lf 128106595131529)) (lf 132507057856721) (lf 107213926793244))) (node (node (node (lf 11074084997) (lf 1144052856904466556) (lf 11074084997) (lf 11074084997)) (node (lf 1071953480082833550) (lf 1130512367516958732) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510288983) (lf 9076734941847163109446) (lf 6510288983) (lf 6510288983)) (lf 2089087)) (node (node (lf 9346855575561) (lf 1080958476085461020) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675685277846) (lf 1130517868833275972) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16443547813) (lf 3408175)) (node (node (lf 55528894341157) (lf 9298122875837170237480) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 7305793433487435923464) (lf 15369576645) (lf 15369576645)) (lf 16980517101) (lf 3211631)) (node (node (lf 101716705222793) (lf 900818887963639860) (lf 101716705222793) (lf 101716705222793)) (node (lf 15839396036) (lf 140749837729828) (lf 15839396036) (lf 15839396036)) (lf 16443662515) (lf 138551552344092))) (node (node (node (lf 9597689991) (lf 1144006672784883728) (lf 9597689991) (lf 9597689991)) (node (lf 7717969971) (lf 138000521674774) (lf 7717969971) (lf 7717969971)) (lf 104576584825608356753915930) (lf 3187075)) (node (node (lf 1946329107) (lf 1135006070465789980) (lf 1946329107) (lf 1946329107)) (node (lf 417835) (lf 1130538759688732742) (lf 417835) (lf 417835)) (lf 16577847527) (lf 3440955)) (node (node (lf 8412490009117514285188) (lf 810742497369554988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 792724803277864972) (lf 57729259987013) (lf 57729259987013)) (lf 16175194347) (lf 3219847)) (node (node (lf 11745452171) (lf 963870382258569270) (lf 11745452171) (lf 11745452171)) (node (lf 53331750363153) (lf 114361558761552) (lf 53331750363153) (lf 53331750363153)) (lf 1135041812513980596) (lf 94564442800163))) (node (node (node (lf 110512261111941) (lf 963869282075574288) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517816152213) (lf 1130534359494672422) (lf 99517816152213) (lf 99517816152213)) (lf 1925349) (lf 3375377)) (node (node (lf 1543675913) (lf 131948912312348) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 140754334580840) (lf 8389107741) (lf 8389107741)) (lf 132506789404841) (lf 3162443)) (node (node (lf 100617059360903) (lf 1135001672419639340) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 1071953477867782158) (lf 57729796874249) (lf 57729796874249)) (lf 1974385) (lf 4496523280)) (node (node (lf 97318390243469) (lf 1135024762163822678) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443400389) (lf 1071975470382039128) (lf 16443400389) (lf 16443400389)) (lf 1144050111280234678) (lf 107214464090164))))) (node (node (node (node (node (lf 1106053) (lf 963877534855512118) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1135039055815114848) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449493) (lf 140753461706862) (lf 16443449493) (lf 16443449493)) (lf 7986913369)) (node (node (lf 109962438189190) (lf 963870381587218448) (lf 109962438189190) (lf 109962438189190)) (node (lf 134702591025301) (lf 12349472891) (lf 134702591025301) (lf 134702591025301)) (lf 1990887) (lf 3358995)) (node (node (lf 1261056275651919880) (lf 1144052852273938460) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980091061) (lf 1130538762775740532) (lf 16980091061) (lf 16980091061)) (lf 1080992019110461608) (lf 3359063)) (node (node (lf 8486322021408760414342) (lf 6715425586424339398702) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502125765) (lf 792724803814735892) (lf 119310502125765) (lf 119310502125765)) (lf 1657386792662171728) (lf 109964249595920))) (node (node (node (lf 1409359877) (lf 1144031961552699427) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 1130533257969762312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 140753998643318) (lf 135804250415303) (lf 135804250415303)) (lf 2072701)) (node (node (lf 11610988677) (lf 810740295393411100) (lf 11610988677) (lf 11610988677)) (node (lf 11437512780695877238806) (lf 138001998348358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7315693605) (lf 3211559)) (node (node (lf 352291) (lf 7379517376979811090472) (lf 352291) (lf 352291)) (node (lf 614467) (lf 101166882029576) (lf 614467) (lf 614467)) (lf 68727060930605) (lf 3195235)) (node (node (lf 97318121824393) (lf 9371909855430677545006) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 1107986673470193686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141303419314353) (lf 107214597963804))) (node (node (node (lf 11074183301) (lf 100059182235664) (lf 11074183301) (lf 11074183301)) (node (lf 11879702697) (lf 138001058480142) (lf 11879702697) (lf 11879702697)) (node (lf 794713) (lf 9076770976141740277840) (lf 794713) (lf 794713)) (lf 115457101795695841518534718)) (node (node (lf 1225023080250851340) (lf 900815587817930780) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12416639145) (lf 1130537660042870852) (lf 12416639145) (lf 12416639145)) (lf 7986815079) (lf 3391797)) (node (node (lf 88255274414894044026257412) (lf 9372026945722454507560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 7674737322161552801800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16980484269) (lf 3457393)) (node (node (lf 8560081976655523119240) (lf 8855401024664405458996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16040730823) (lf 1044931881714122790) (lf 16040730823) (lf 16040730823)) (lf 7852679221) (lf 900812295390167080))) (node (node (node (lf 13355835527) (lf 1135001672419213328) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 140754334023716) (lf 12282388627) (lf 12282388627)) (lf 8389369885) (lf 3416479)) (node (node (lf 98966046916740) (lf 1135007169977434140) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056381) (lf 1130538760359821392) (lf 2056381) (lf 2056381)) (lf 15503777959) (lf 3547567)) (node (node (lf 25841275035655) (lf 819749696624312364) (lf 25841275035655) (lf 25841275035655)) (node (lf 57730333745223) (lf 1044931879969292300) (lf 57730333745223) (lf 57730333745223)) (lf 17114734831) (lf 3473789)) (node (node (lf 59926403915789) (lf 1135007169977778230) (lf 59926403915789) (lf 59926403915789)) (node (lf 1974481) (lf 134152768061556) (lf 1974481) (lf 1974481)) (lf 8523800631) (lf 1135014320024813612)))) (node (node (node (node (lf 1138823) (lf 1144021519950659638) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 1130480481410842632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134154915823764) (lf 140750777417798) (lf 134154915823764) (lf 134154915823764)) (lf 206716105818216)) (node (node (lf 9597722763) (lf 109957605818384) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 138002669371472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1925315) (lf 3490073)) (node (node (lf 237595) (lf 774711501327269928) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 792711608869699592) (lf 8523341871) (lf 8523341871)) (lf 1080992018976014504) (lf 3359067)) (node (node (lf 57727112241189) (lf 8855247898978539700270) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 936849887495585812) (lf 128107668906183) (lf 128107668906183)) (lf 141303419363565) (lf 13087014928))) (node (node (node (lf 2483134469) (lf 138546787385379) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 140754333794312) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116066455) (lf 1153030369411907652) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050138345532)) (node (node (lf 25839664226311) (lf 1134999473395925020) (lf 25839664226311) (lf 25839664226311)) (node (lf 135802102669479) (lf 138004548485228) (lf 135802102669479) (lf 135802102669479)) (lf 15906709733) (lf 3408169)) (node (node (lf 1400995) (lf 7896107275837910876200) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1071953477465128968) (lf 1728707) (lf 1728707)) (lf 16175177963) (lf 3342691)) (node (node (lf 128104447402121) (lf 9298239972726016966702) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 101166882258980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8892402629997261095088) (lf 6442737692))) (node (node (node (lf 1006706695) (lf 131948911755280) (lf 1006706695) (lf 1006706695)) (node (lf 132503030833321) (lf 138000521658388) (lf 132503030833321) (lf 132503030833321)) (node (lf 778333) (lf 1153051261475323992) (lf 778333) (lf 778333)) (lf 140754603163886)) (node (node (lf 82814444134824463330082835) (lf 1135002771930857500) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499763) (lf 140754334285892) (lf 499763) (lf 499763)) (lf 7986798663) (lf 3408183)) (node (node (lf 99517145063557) (lf 7895990184446622285868) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 7969930263337716285448) (lf 127008023060679) (lf 127008023060679)) (lf 69826572574823) (lf 3252619)) (node (node (lf 1400875) (lf 1135006070466150452) (lf 1400875) (lf 1400875)) (node (lf 15973613766) (lf 1098979475289178150) (lf 15973613766) (lf 15973613766)) (lf 16980549875) (lf 107213658783784))) (node (node (node (lf 1122313) (lf 963865983540641808) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 101166210138139) (lf 64324987412517) (lf 64324987412517)) (lf 12986944728738600517712) (lf 3383707)) (node (node (lf 5838921751) (lf 1080973869248479260) (lf 5838921751) (lf 5838921751)) (node (lf 137451571396778) (lf 1130537661385048152) (lf 137451571396778) (lf 137451571396778)) (lf 7047258185) (lf 3342661)) (node (node (lf 88859811120682653817520134) (lf 9298059827641410191404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 140749837533196) (lf 57729796874309) (lf 57729796874309)) (lf 140203773485231) (lf 3383707)) (node (node (lf 11068532865973856059404) (lf 963880277863219272) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512451469747699730) (lf 140750643134532) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 69826975031351) (lf 107214061436974)))) (node (node (node (node (lf 1204363) (lf 1080973874818842696) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 1130494775062216712) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254343) (lf 1044953873154637912) (lf 65426915254343) (lf 65426915254343)) (lf 1024123)) (node (node (lf 1155085) (lf 1144031961552699408) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 138004548419692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8929278100447367282850) (lf 3473693)) (node (node (lf 10478164980977407000588) (lf 6715398561528040243240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2105533) (lf 792716006916276232) (lf 2105533) (lf 2105533)) (lf 16040943787) (lf 3375457)) (node (node (lf 10920940888539839889416) (lf 819750796135940142) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912455598217) (lf 140749837598740) (lf 114912455598217) (lf 114912455598217)) (lf 141303419363537) (lf 138551552344080))) (node (node (node (lf 4630814725) (lf 139646433230915) (lf 4630814725) (lf 4630814725)) (node (lf 792729753094504590) (lf 138000521592844) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1777753) (lf 8560262135479863541828) (lf 1777753) (lf 1777753)) (lf 1153060609606975676)) (node (node (lf 11745222791) (lf 819749693805658140) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 17181376635) (lf 135801968320663) (lf 135801968320663)) (lf 16443613413) (lf 3457325)) (node (node (lf 24741763391493) (lf 9371846801737359360040) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953940559313576148996) (lf 972878683709308936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906726061) (lf 3178861)) (node (node (lf 101716168319113) (lf 9297978767246163886132) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027366541) (lf 140749300858916) (lf 14027366541) (lf 14027366541)) (lf 111830139851395719213236274) (lf 131948912074780))) (node (node (node (lf 2617434119) (lf 900812289282998288) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 1130522263658627092) (lf 1466419) (lf 1466419)) (lf 778267) (lf 17249050865)) (node (node (lf 14161207443) (lf 963869282075574300) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 1130533262130511942) (lf 516139) (lf 516139)) (lf 16577798375) (lf 3522871)) (node (node (lf 125906229436549) (lf 6715425585324827770924) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1153040260990173192) (lf 1646665) (lf 1646665)) (lf 69826438291503) (lf 3506553)) (node (node (lf 11745468587) (lf 9372080995515052818484) (lf 11745468587) (lf 11745468587)) (node (lf 15973531790) (lf 1153040263003439142) (lf 15973531790) (lf 15973531790)) (lf 139104664461493) (lf 1144006672785104936))) (node (node (node (lf 40134926016521) (lf 1144009971319816208) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950764785684) (lf 1130522264866586662) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1585320401323098192) (lf 3326217)) (node (node (lf 14429642887) (lf 1080981565829988380) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 1130534363923857512) (lf 8389107765) (lf 8389107765)) (lf 7047028777) (lf 3293511)) (node (node (lf 127005338443943) (lf 9298122878036193493036) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 101166882078734) (lf 57729259970569) (lf 57729259970569)) (lf 16040911023) (lf 3506559)) (node (node (lf 95119232770189) (lf 1135017065582428232) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564352197) (lf 140751448440912) (lf 14564352197) (lf 14564352197)) (lf 140204310192311) (lf 98962489376803)))) (node (node (node (node (lf 1597587) (lf 1144024269602144328) (lf 1597587) (lf 1597587)) (node (lf 11142112669538808283150) (lf 1130512367248523272) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103366625961301253300994070) (lf 140753327554668) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2072827)) (node (node (lf 24740152582149) (lf 1144046255204073488) (lf 24740152582149) (lf 24740152582149)) (node (lf 65424633159703) (lf 17181311003) (lf 65424633159703) (lf 65424633159703)) (lf 7047258181) (lf 3195173)) (node (node (lf 1237135) (lf 9297942731852075089960) (lf 1237135) (lf 1237135)) (node (lf 2105521) (lf 1153011673687425032) (lf 2105521) (lf 2105521)) (lf 62129722712109) (lf 3490145)) (node (node (lf 101716168335525) (lf 7896107279136445759534) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668971721) (lf 972874286602321942) (lf 128107668971721) (lf 128107668971721)) (lf 132507057856689) (lf 95662008287260))) (node (node (node (lf 13221568645) (lf 92361661317136) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 1130531059214909452) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973401673) (lf 1153035867104346182) (lf 5973401673) (lf 5973401673)) (lf 14093884496544902529118)) (node (node (lf 44531361898509) (lf 1135001672419213340) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986675685179542) (lf 1130522266879852612) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15369543845) (lf 3440943)) (node (node (lf 88253503491431971867082756) (lf 9371909852132142661672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495621) (lf 7674728314962298044424) (lf 13490495621) (lf 13490495621)) (lf 139104396091565) (lf 3285391)) (node (node (lf 128105521225897) (lf 8855337974269622157364) (lf 128105521225897) (lf 128105521225897)) (node (lf 13960249484) (lf 1153040262869221412) (lf 13960249484) (lf 13960249484)) (lf 16577880275) (lf 139646432993308))) (node (node (node (lf 10134560903) (lf 783720896249823248) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 138001058545686) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 2056403) (lf 3227907)) (node (node (lf 1946329093) (lf 1144013269854748700) (lf 1946329093) (lf 1946329093)) (node (lf 1007667) (lf 140754334302278) (lf 1007667) (lf 1007667)) (lf 16040911047) (lf 3473723)) (node (node (lf 8412526037914533249156) (lf 8855247897879028072492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 828753600296828940) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090799) (lf 3375485)) (node (node (lf 15772016811) (lf 8855401025763917086774) (lf 15772016811) (lf 15772016811)) (node (lf 62127843385361) (lf 118759605272664) (lf 62127843385361) (lf 62127843385361)) (lf 2023543) (lf 94568939520044))) (node (node (node (lf 92368171745412) (lf 98962489376784) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702322573461) (lf 1130537658029604902) (lf 134702322573461) (lf 134702322573461)) (lf 1990885) (lf 3408145)) (node (node (lf 5972877333) (lf 138546787385372) (lf 5972877333) (lf 5972877333)) (node (lf 1548469) (lf 140754334613612) (lf 1548469) (lf 1548469)) (lf 128108608430249) (lf 3244363)) (node (node (lf 127005875364007) (lf 1144008871808598060) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 140749300678670) (lf 57730333745161) (lf 57730333745161)) (lf 62129856946281) (lf 13086457872)) (node (node (lf 130304007577765) (lf 1144031961552781398) (lf 130304007577765) (lf 130304007577765)) (node (lf 14161584277) (lf 1108004267401068632) (lf 14161584277) (lf 14161584277)) (lf 1112522164304265398) (lf 1080971125033140276))))) (node (node (node (node (node (lf 1204357) (lf 100062001127478) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1144046255204073568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16443285653) (lf 140753864360052) (lf 16443285653) (lf 16443285653)) (lf 7986815065)) (node (node (lf 109962438189188) (lf 100062001020944) (lf 109962438189188) (lf 109962438189188)) (node (lf 103915996881045) (lf 16845832368) (lf 103915996881045) (lf 103915996881045)) (lf 1892547) (lf 3375385)) (node (node (lf 153937533648916) (lf 6641602578033813061672) (lf 153937533648916) (lf 153937533648916)) (node (lf 16980091053) (lf 140754334679156) (lf 16980091053) (lf 16980091053)) (lf 8855486620552901755048) (lf 3408215)) (node (node (lf 8486322024707295297670) (lf 7379508373079091216430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 828753600833699860) (lf 128106595147973) (lf 128106595147973)) (lf 1657386792662138960) (lf 117653516083216))) (node (node (node (lf 2483101701) (lf 1144031961552699459) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943849737030778894) (lf 1130534357481406472) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 7674737355146901635140) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347548)) (node (node (lf 94567463469188) (lf 900812289282998300) (lf 94567463469188) (lf 94567463469188)) (node (lf 11437512784544503480342) (lf 138002669437008) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7852564549) (lf 3227943)) (node (node (lf 417827) (lf 7896026211044618059816) (lf 417827) (lf 417827)) (node (lf 680003) (lf 936845488643768328) (lf 680003) (lf 680003)) (lf 68726792429613) (lf 3228003)) (node (node (lf 128104984289447) (lf 1080959575597514798) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 140749837615126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789224625) (lf 109955995164700))) (node (node (node (lf 13221666949) (lf 109955994845200) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849705) (lf 1130531059349127182) (lf 132503030849705) (lf 132503030849705)) (node (lf 729161) (lf 1153040265822011472) (lf 729161) (lf 729161)) (lf 141304358953199)) (node (node (lf 1225023080250851336) (lf 963865983540641820) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12416622761) (lf 1130538759554515012) (lf 12416622761) (lf 12416622761)) (lf 7047274567) (lf 3424565)) (node (node (lf 99517413531813) (lf 9372080988917983051816) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 7969885227341442498568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9298240007368016167084) (lf 3482023)) (node (node (lf 8560118005452542083208) (lf 9298122882434240004148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027382927) (lf 140749300875302) (lf 14027382927) (lf 14027382927)) (lf 8389566565) (lf 92365419511843))) (node (node (node (lf 11208417415) (lf 1144008871808172048) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 96768163627035) (lf 16308953267) (lf 16308953267)) (lf 6510338135) (lf 3449251)) (node (node (lf 1237015) (lf 1144014369366392860) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 140754334384208) (lf 1466539) (lf 1466539)) (lf 9076870068535266164902) (lf 3178821)) (node (node (lf 30239724199943) (lf 9297978762848117375020) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 1071953477733564428) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735727) (lf 3506557)) (node (node (lf 11068316684945203691532) (lf 1144014369366736950) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16174948553) (lf 135252279689334) (lf 16174948553) (lf 16174948553)) (lf 7986667575) (lf 1144008871808172067)))) (node (node (node (node (lf 1204359) (lf 963880277192015939) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1130481580922486792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134154513055892) (lf 972891881070067792) (lf 134154513055892) (lf 134154513055892)) (lf 206716105818200)) (node (node (lf 11476770955) (lf 117654187327504) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 138003206242392) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925283) (lf 3375389)) (node (node (lf 221203) (lf 9297933724652820332584) (lf 221203) (lf 221203)) (node (lf 1548473) (lf 828740405888663560) (lf 1548473) (lf 1548473)) (lf 7449976939) (lf 3391835)) (node (node (lf 57727112241161) (lf 9297969756748374245422) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 972878684514615316) (lf 119310502125705) (lf 119310502125705)) (lf 132507192107185) (lf 131954482479120))) (node (node (node (lf 4630618117) (lf 138549404860512) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 1130484879725854732) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108004270019068102) (lf 7969930296323065118788) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 114852565098911132447113276)) (node (node (lf 9961448974183116652550) (lf 1144006672784883740) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669463) (lf 138004682702958) (lf 135802102669463) (lf 135802102669463)) (lf 16443580645) (lf 3457321)) (node (node (lf 1466531) (lf 900812290893873192) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1107982274484158472) (lf 1613893) (lf 1613893)) (lf 132507057873069) (lf 3178857)) (node (node (lf 101716705222821) (lf 9372026949020989390894) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443753096) (lf 936845490522816548) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9445818464107209818288) (lf 10939531292))) (node (node (node (lf 2617319431) (lf 138546786828304) (lf 2617319431) (lf 2617319431)) (node (lf 16174686381) (lf 101165002874900) (lf 16174686381) (lf 16174686381)) (node (lf 761939) (lf 1153052360986968152) (lf 761939) (lf 761939)) (lf 140204511772910)) (node (node (lf 10134659219) (lf 1144009971319816220) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 1130517868967493702) (lf 499755) (lf 499755)) (lf 7986798631) (lf 3424567)) (node (node (lf 125906229469349) (lf 783720899605282860) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909063) (lf 8560226073697495678984) (lf 15503909063) (lf 15503909063)) (lf 62129856897071) (lf 3375481)) (node (node (lf 3154485291) (lf 1144013269855109172) (lf 3154485291) (lf 3154485291)) (node (lf 13960265870) (lf 140749837746214) (lf 13960265870) (lf 13960265870)) (lf 139104664576181) (lf 1134999476013858856))) (node (node (node (lf 1140924423) (lf 95663954444304) (lf 1140924423) (lf 1140924423)) (node (lf 64324987297813) (lf 138001058676774) (lf 64324987297813) (lf 64324987297813)) (lf 1585320401457348696) (lf 3178761)) (node (node (lf 12282159251) (lf 1135017065582231580) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 1130538760896692312) (lf 1548349) (lf 1548349)) (lf 7584161865) (lf 3162439)) (node (node (lf 88859811120685952352403462) (lf 9371846803936382615596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 792723703900438542) (lf 44535120437257) (lf 44535120437257)) (lf 16040943791) (lf 3408255)) (node (node (lf 11068532865973856010252) (lf 8855401035659521736776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761491) (lf 140750777352262) (lf 1761491) (lf 1761491)) (lf 140204310421687) (lf 1135014320159031342)))) (node (node (node (node (lf 1335435) (lf 1135017065582231619) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 138000521560072) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 1108004267937939544) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)) (node (node (lf 15944059559947) (lf 131948912312336) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 138004682637422) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 3490077)) (node (node (lf 10478164998020038606868) (lf 7379481348182792060968) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1515697) (lf 828744803935240200) (lf 1515697) (lf 1515697)) (lf 1126030764565946538) (lf 3408225)) (node (node (lf 1333122667058085896) (lf 8855256906177794457646) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 128107668906181) (lf 792723704437309462) (lf 128107668906181) (lf 128107668906181)) (lf 141303419363505) (lf 92369915805724))) (node (node (node (lf 9463472261) (lf 1144046259834699888) (lf 9463472261) (lf 9463472261)) (node (lf 1071953480082866342) (lf 101164466003980) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53332287348809) (lf 1153040265016705092) (lf 53332287348809) (lf 53332287348809)) (lf 1153060609606910140)) (node (node (lf 1171591) (lf 963864884028997660) (lf 1171591) (lf 1171591)) (node (lf 828762948696850582) (lf 17181925560) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906676901) (lf 3506477)) (node (node (lf 55528357437477) (lf 963862685677174824) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221259480481796) (lf 1044936277747367944) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175177957) (lf 3244397)) (node (node (lf 128105521160357) (lf 9371765743541136310324) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906513037) (lf 936849888569327652) (lf 15906513037) (lf 15906513037)) (lf 16577896691) (lf 131954482479132))) (node (node (node (lf 4764917767) (lf 963862685005709328) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 1130533258775068692) (lf 3691421747) (lf 3691421747)) (lf 1007699) (lf 141304291885296)) (node (node (lf 945853788350218387) (lf 98962489376796) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516123) (lf 1130534361642156102) (lf 516123) (lf 516123)) (lf 15638257863) (lf 3359035)) (node (node (lf 6641602578041397330052) (lf 7379508371979579588652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 792711609138135052) (lf 44535120453701) (lf 44535120453701)) (lf 13503521126143666995246) (lf 3539321)) (node (node (lf 11611234443) (lf 9298059833138968330294) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 107764488994884) (lf 1712209) (lf 1712209)) (lf 16980549813) (lf 810742501865848876))) (node (node (node (lf 4899282953) (lf 819754091852234768) (lf 4899282953) (lf 4899282953)) (node (lf 93091568025196665124454420) (lf 1130531060959739942) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 106994141370981130044981282) (lf 3178765)) (node (node (lf 14429905047) (lf 1135024762163740700) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 1130537662458789992) (lf 4094009373) (lf 4094009373)) (lf 108807456308923179341512744) (lf 3342663)) (node (node (lf 100616656707719) (lf 9371909854331165917228) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333810761) (lf 936845489046421518) (lf 57730333810761) (lf 57730333810761)) (lf 17114718383) (lf 3539327)) (node (node (lf 130303739125925) (lf 9372081006510169096264) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443449555) (lf 1044953872617767000) (lf 16443449555) (lf 16443449555)) (lf 1144050111280365782) (lf 98966986031156)))) (node (node (node (node (lf 7158066364012550996100) (lf 117654187327555) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 1130517864806744072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103367511432038939215151126) (lf 1108016362565845102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211)) (node (node (lf 24740957921293) (lf 1144052852273938448) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437260579116744491030) (lf 17181925552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7047258149) (lf 3309861)) (node (node (lf 1228942) (lf 9371729708147047514152) (lf 1228942) (lf 1228942)) (node (lf 140750106329264) (lf 792724803009429512) (lf 140750106329264) (lf 140750106329264)) (lf 68726792478765) (lf 3514795)) (node (node (lf 92919941079177) (lf 963865984212058158) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013001) (lf 140749300744214) (lf 119311039013001) (lf 119311039013001)) (lf 141303419347121) (lf 107214061027356))) (node (node (node (lf 10000375941) (lf 94560953008144) (lf 10000375941) (lf 10000375941)) (node (lf 97318524526761) (lf 140754333827084) (lf 97318524526761) (lf 97318524526761)) (node (lf 729175) (lf 8560262136579375169606) (lf 729175) (lf 729175)) (lf 14093884496544902529086)) (node (node (lf 44531361898505) (lf 1144008871808172060) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986125593821334) (lf 1130531062973005892) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9003074085041038983332) (lf 3457327)) (node (node (lf 88255274414894044227608610) (lf 1080956277062631464) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1876165) (lf 7969876220142187741192) (lf 1876165) (lf 1876165)) (lf 16175177901) (lf 3342703)) (node (node (lf 128105521160329) (lf 9298059832039456702516) (lf 128105521160329) (lf 128105521160329)) (node (lf 15839395980) (lf 101166882275366) (lf 15839395980) (lf 15839395980)) (lf 9224480056519836713138) (lf 139651063988252))) (node (node (node (lf 11208302727) (lf 810742494416699408) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 1130531059885998102) (lf 12282405043) (lf 12282405043)) (lf 2048210) (lf 3293443)) (node (node (lf 3557007381) (lf 963870381587218460) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558540946620442) (lf 1130522267685158992) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16040911015) (lf 3506491)) (node (node (lf 8412526040113556504708) (lf 9297969755648862617644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 101166882062348) (lf 48933703852103) (lf 48933703852103)) (lf 140203907735783) (lf 3391869)) (node (node (lf 8633859947400709554314) (lf 9298122883533751631926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 127555698294888) (lf 62128917192721) (lf 62128917192721)) (lf 7986896983) (lf 94564442988588))) (node (node (node (lf 109960357789828) (lf 1080962874132037648) (lf 109960357789828) (lf 109960357789828)) (node (lf 103916265447589) (lf 1130538757541249062) (lf 103916265447589) (lf 103916265447589)) (lf 1876163) (lf 3457297)) (node (node (lf 5972877321) (lf 139646433230876) (lf 5972877321) (lf 5972877321)) (node (lf 1548461) (lf 1130537662861443182) (lf 1548461) (lf 1548461)) (lf 132506789388457) (lf 3342667)) (node (node (lf 6715398561535624495238) (lf 9298239971626505338924) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99135164195684672269221896) (lf 140749837549582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129856913489) (lf 107213926793232)) (node (node (lf 103915728511117) (lf 9298239994716249522262) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443400341) (lf 140751985311832) (lf 16443400341) (lf 16443400341)) (lf 1144050110474928310) (lf 1144013269854748707))))))
set_option maxRecDepth 524288 in
private def p26430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5620adc12902b505fe095817e8a2f188c28b46358c3a18d2319c61d0c650d4e195835284d304bc13441578252055a31cc61d0c711c8e17d87229973019c65c4cdd89c235c25dbc067176d193630f864c994b01ac652421185ce0ae2105c01f090e060a0ddc1bb19b902be10582e30421022604480ae9b1b039400a80a69b13017c6c446978d2e0b7c38f86de9b17033c6c541a980be06a46a646ab8dc61aaa6c5c2b501f10cce01783329b13069403e4d7989b635e2698c03d073234c269bc4c71a6d361e07c800700f9361626d8511092932e609582b5197134f669e84f69a7734ec27b4d8382560ab427181809a9b04ac6a64d81884e112a6bfcd3f0bed35f61fb845e9af70c8424e8332866b0c8424e833482db048c0b64d798c8e17da0c3c06702560ad40c34d77898e0d1264dc12b19351c46059801e8e13106c22d87090ea61c4264dc2ab193535d62638d3c9a9b138c6a64cc1864200a46604d738aee193a695c0691a550fe61fc845e9ae30cac034842d06a535be2f8849499b711a466d4d6d8072020a39fc5570d561b8c39f46d78eda1b5c16f4d4f89ae353a6b5c22905d935a62db85f69acf04ac64d4d6585fe081a6b1c1bf0109354601c807c8eb7135428246e98dd21d6c02c8d509ac300dc03e4d5f806e01fa6a9c39b1aa5357610985569ab7143c2944d59882617ea695c4d706560e346954d57803e0fcc22f4d5586460a742668cd50d531aa437a4d4f8962353a69bcd370d551c963ad872508ed06160958184870f135c1c38d53896214226a8c6f11a1507ce01f808f03e6029a6a7c3870a05353615681849a970c8419ac029066935260ee82ec8ce319c43744cd5824613440b64bb789b233525d7cbb7062e2eba6a3c1bb010935161f7843283ff07fc0f982ec8d531c4c3544d4380b6017408f4d419a2634fe24585789a7b0d1469dccef0e5d34e619084a7066934de37186f7068934d62fc856d092934ce14e8d28899b133420c83468ce71c4c3394d3180ba020a697c4af0a1134a60918d289a5b00ec03080828cf31d3433c4d2b884e0d4a694c4c900aa05b2693c1bf1a4b0e8c0424295829a038c148c29505c20a42691c349085d326e0358c9a9a4304a402081569a3f033c0724d1d8eca1ad63a386b49a3712f40af43fd87fa117a68cc08d014d11ee23d8578828309f4072402d824200b40f281408bff023400f45fb8bf612142ff4d178256061e27181868dc30b7c37286e09a2b0a8c3b886cf8ea61b3a689c4db0c8e17e2688c5f90bee0ad42184d0f855e10c22dfc3f10b7d335e66b8bde9a1b04b40eb801e8ddf01443774d0b89a20d1619183449a130c8c02c83469a0f097c1764d058256137c24a4d038d4619ba680c0d101c919c63ad86708ddf0c8c1a280790dde1d643374cff8c062a6a67ec60315c933ee1bd8361143933e60ea823498bf185462f4cf7892a188467ac5bd08bd1d7e26985048d37036c32cc0030d361d6432c46658ebe199438b846e8ea31d8c30786678cce1d42313c4610c4d33ce190833299e31a6c677c7590ddd33b609081408c5318543144ceb80ba01fa313c6150c4d16e631085b908bd33a62eb863499cf0ce41de4ce58c3e17d43254ce38ba6173424a4ce18c2e178c31e4cdf83aa090411c46378c3a18d431b85b7096a1252043c129007612ec14181b502b9021604380050109337602e808499b711c43218cd998b61c52345c7530d15333e2138cce99af2f743038be699ab04ac15581ab0309334e24f814099870cac6614cd187f6117a667c3890895333613382ec9997097c15c4cc9819e03e2327c61f0c9d331e19481290092007a662c3ef08bd1ce63ac87388dd71c4c375469d8eb61a72661c42707120d4a350c0d105d9198e33186a09983322c19a4cbd878e32f265fc46508c625ea65ec3c5047132ee30f818709be138c3274cb989c6061265bc12b030d32d60ea823f047132ce0ea823f0aee32c605c8238995f122c2ed4cad8172075411c4cab81720f42654cc9708e1329e30f85770c99329609584e5030d328e1f7840e8e6f1d3439b4ca19942281429f897a994314ec2a28978993f187431b4c9d8eb61ba264dc4e503091c163b6870499331a0438b46b38ec21aca64bcc5d0e2d1c2e38f870a992b199c38446d38e161c7c3694c93848a0c7a648c6eb0e261a7a647c2ff18f1323636387530d25192630f864899171ba43ad873098c3073c2928c6098af11dc62b87349913172417a862a990f14442a347458e8a1612642c6c70ea61d8a641c1d5046d32060ea854302960822286c3ff08bd142e28584790a1931fe629876698fb025428c8c788ed7136c2fc47458ed61db43a046698cd21d12636c2f718d91a46179869098f704b409782ec98f307541064c778c3a0c1c2a2863898eb13c42c347238c2a1c8a336c66d0d960a8a348c61508ca172431546818ec21a42335c66b0d0131ce0a38303040d1b163b086c498e30cb422f4c6f8a4a07b2636c4650a4a18b2635c25f18d3075418182ec98cf0434232811698cb19b4382841e98c7095c151472388ca18aa351c7590d45196e32d872308ed1afe3a386be98c3161411187410d731db435c4c5f8b0a18b43a18c5d8ec21d7a62dc76d0ed53166181820898af1d643914c5585aa07b2629c66b0d2d11d634887610cf911ce23a844d08e5) (q (ReplayFast.packedGroup 6 0x16c7454e9383fa38426e6c4bb1b9937062d381bd1b813a4601b80809d1f12640c784f69d1b119417d862c9b7f01ac6df4e8b80c20f3a377c3630ddd141e25685069d13163418f4e8786560f32742c5990a093a0e26c8504995f32bc2a34e81808a103a144c045051139fe02883469cfb144468243ab86520cac1d54e7b82a2081a73cc66308ed39de1cb8508866f051419b869e9ceb0dd467943378dd60cda39fc73f02d539ce19583d49a07340c03c4e71839e185c0f68ddd0d62316c35c86450536087a387c3050e1d14de2968537092939be2318e0481e303c407a801e9cb70fbc224840a85130a2472d4e6d83b608e2735c329077539a62e785d50929399e2348df319b211ba732c0710191398e2318e5e9be70c2c6f94e5d99a20eea341c4631cbe326423744f988c6397c64c8470869b11cc06282cf8d061c820f7c4f9069a0e920f5c1ef059e07aa123c2471cb939861f283d09cbf0bdc04f81189cbb05c411d4e5b8976057a72cc5770475395e29d83ba9cab05c415e4e538ace193271fc5c905f2149431487630eca1b1c35a8e3e8303138c0c04e5188c21b92727c301193d38e617a8e389c9b018c0bf4e4b99ba1d3415c4e4989e23002708c4b702b534fe06c8e10890b121469f4e478c3e3312722c7510e45390e3078dfb0c81390625b81589c7f04cc0f48e3d85b609ca71dc5510c7d38e612b830b0b921794139860d054204c42748161038538de32382b89a3b149417c8701013e347208dc6b718a6046a71ac5191c6537ce2348df29c67073c0f64d1d9a3a07ba718c17b056d1bf632f86fc9c5f14e429784949c3311ac70c4e2d88ca380a715cded083d38a62a886429c4f12b41044e2584be0a3a711c177056d1b4e36982a2990b0bd4642862a9c43137c0c04e1f98b6190a70ec3f301ad386e0c58bc49c33178c3204e1789e216226a0c4db1a8138560a3828c9c270fbc2184e118b820a3a707c16305413836031801e9c1715443a2c7450c85382612b81630d0a1afc10f4e078eba19b6073866c9c0b037c08b4e0384ae0bd42e486e501be321664282749c030b9c1044dff81b2102a6fec60f1bf7199c3b84df98bda19026fbc0ed054537d61858df38bca19026f8c161046d37be6f481029bdb1c2c3ba4deb897605626f4c6810d11055e02281569bcf01dc5a94de582e208d26f1c4b31bc300ec0ad4c81872232026cec0631b391d4e03187529bbf1b5c36182749bbb1b5c35881ec9bb701040ad4dcb808a372a6ecc5bb04d1375e0c18c6b0309375603382ab0309374e02284bb051205726e8c1df05d9373e28a81de9937067464d4dcd835e0a0c0ae4da1843636821a2c4c30689372e0db84b31b930a040ae4dc7895e140a377c4cb004603043774dc589ae141a6e1c25f057537061ce850a9b7f13940c14dbd863616ba6ddc4130895322e6798c8b09ed36e625d815c9b6f0c0c63c4db58966056a019c4a700661ba26d9c1bf010532ee2698cba992333b46488cf29b6312f40ae4daf8cb204f26d6c39f010936ae01e8395010136a625e815a9b4f00ec0ab46e98dd233ca6d2c03b00f9368e01a8cf29b4313240c7816a9b3f193c32b4d9d8466366e26f8cb68ea708cc3a94d9981de007a6cbc1f91b1b144c6c646dd88de1b7438b4d9584be0a2a6c9c4e3030536460ee84949b1f14546c6c08f03bd362e5d6831b176935fe26984ad0b1614126b8c06100f934ee02e807c868b0d142bf8d3a9ad300cc6794d558932160427b4d3981c2035a69ac5b71af13446076834699d3097c1464ce189aa1422669c0331a7132ee2c88502991313546b441a5834a017c1154c8180c21d2a637cc9d19e531b624e84f68edb13741a947619a161aa63548cd48eb3342c37b86ab02d508ae115875389be060a3a6c4e506a51d2e26b83528e8f136c69a473d89c63442396c03f1b190cce19083328e57136c6bf4729825632ea393c2f918dd1c7e0338d8a8e3b01646aa44cd864613320a0c0d102811c4e0908cd28e1f1874674470d88d6338208bc10d022d18be30a862e827f048409f41458242051209ec1210279050e09081428233043408c411b821a046a089c10d02250456086811486630c84198433786420cda0b7c12302dd0d1e191834682d7048c0b5463f8c2e18fa322c6170c89190630b86408c7b185c31e4703847e3202380c61518d91b9630a8c888c571854315462d8c2a18b2321c6170c851b5637286d48d331b9434c46838dca1a0a371c71f0e391a3638f868c8cc31b8c33046758dc619d232fc7130cbd1bd638986f48df31d1c37c46af8e8e1aba33fc7470cfd16d63a985b48d8f1d4c36346dd8ec21b7232ec7610cb9116e3b6845a819b1db406646cb8eda1b2a12ec73d04b91b6e3a686da8dff1d3438043ed8eb20fb236cc7590db116d63a585b488ef1cb423b46fd8e5611da37dc72908ed1b7e393847688b71c3422d46dd8e1e116a1f6c70307d90ec637f83b08db71bf41d846d98df60ec216fc6df05bd1b0636d82de8d0b1b7416f465d8db20b7a12ec6c104b9033634280cc80071974001465f8cbe000a330c6610005122e24585469a3701746b04cd580b233522dfc1291a35129631085be805b12940164d0b80b2342a661c0691985077e09681de8c97187c32541838256060a0c0c12b0301057e094815e82bb04a40ae41598252) (ReplayFast.packedGroup 6 0x13ee12f8e23028e0c0c145824b031220cc41781e10c3e0bb40eb8bad01c2007c01c8047164a2f5c0398c9081eb092c181831f028e20cc41780f509f6075410486570a5f14e42978ec49f6b152436787710c7d13ee50489e504960c0c18f86570bca2f9c0a384fb1a2f072c68b81c289f7051c27d85990bf216dc7004d1780be345a6cdc05f1b3503d61258303063e051c41981e10c3e194c07a81d518d2082463982631f6a00dc01f81c105220a9c7dbc0b919bd3ed60ea8c730c3e3d4c419882f0aee383207ac9e503121ca40e081c3175a2efc7da864f17ce134c2f3829d13f62e6407a8fb917ba0e8c7db4fb9888e27d4648839b17ad3ed63948bbf038607044d489e50c8e13545f1821b16ea02dc08e8b9901da27ec7da8fb780fe371c01c82909f6b0d241d083cc9f67039c074811f0152152c111847703a21982711c0f31c453ec67b98eff177d3ebe0788ec89f5b01c459c4fab927e269c4f1807102c63ea65988eff178d3e9e0388b309ef711ac7144e998a320efa29cc5391d31090e12181d51961159e2b38f7a9f4b03dc15d4fa380da01cc0e2850113e93e367c68b389f4331cc173828a9f3f346c7818d609f3b09541454f9b98ce1c8c06c8eea854b03b42f682a49f3300e41454f9784c2033c1454f739ee627927cac161057932c62b48cb09f272dac05d8b7c9f2302540894e3b8bca38ea10bc2170c7d3e3e26d8600849b051c12680ae9f1b27947b98f8b9dfe2f3a7c4c5730ada3c8a7c3c53f015d0e9e1a583a683bb18e473481dd0a2d3e162ee864e9f0707b47c0c519193d3dfe176811f0a2b145477b4f7d98e218da7bdcd731e32138c11b4f79829a0a2a7bbc5190c6207a4098828c9b3b15cc11b84e30c9d1ca63948d9d0c9d152e0e9854b04453dd629d8c9e9ee725040b189a89daf0f9476b4f7193c63b444704ec785ce3b1a7b7c3d31ace08f278ec5691e393db609882909e4b04bc7924f6b812a3ac265ac57719693da6054811e9ecf188c0ec82ec9d7b3af410f4f658a9216b27b1c21b0b0d3d8629281cf03d13d7e4bc8ed311f53d7618182ed051605446864f5b929e3b4c4644f479e8e2592058c0b701613d6627a81989eaf11943164f5584aa1b5a10bc2db042e0a827a9c26118d13d4623282fb1e96045a388c0b50e213d3e2fa82ba9e9b058c5ba8e4d177d3d2e63f87229e931ad434a4f479da623827a2c3391cb53d0e1fe828e9e830fa46734f3f86720f0a79ec30305ce09ec1034f3b8bb21252058c0b1003d1ca60c387291e73018c08f4d9d9b3a1ca479bc067023d3cd607681069e6707341764f3182c62efa797c2e705c63642796c2e705c60a3238fc0b5023e08e411d82e705c61c7c1474f2b851a0a3c022815a9e531f743f084949e4f0f041c983be996b193c0ea80b91d9232d465c823c9e4b098400f4f23860631a463d826309293c8605480c29d5f0be42328eaf1da533d66388cf509293bae2e082928be717cc7754f1f83b6007a0b9c173016a08ea78ec0b91cc13c6e02082929e3308dc78882389e2f076c11e4f158c3e17cc2f78d9198f636441764f1384aa0b9c1508161047936d60208db49e23018c0c24f0f84c60bb2786c33b0bb212fa785c47d08f217f2107c20f05253bd61818ef49e1331c46864f07802a03e2782c07d1a763c0e02d811e9e03058c5e34eff80be05fa77ec0bd04453bee16d821e9df30f8c76c4ef78122077a77ac2091de709e41764ef187c63b5a777c57309293bb604a8ce69dd717bc24a4ee9887e0422773c3e318253b9624a833907e21022771c1d90a2d3b8604a83bc9dbf0f8c6734edd87c60efa76dc3e91db30ce41dd4ed7812a0efa76ac14f03953b4e2328e5e9da31c042328c7f1cbd083e173820e9d9f01c40844eb587ae01b40644ea98ab6158424a4ea5828e072a74cc3030486054c0ea82089c1715742b1849499b70c3470546e987ba1ba21b0c61719b50d161b083449d1f13247474e29861a38a273bc4a91d4938562588e769c0b0bcc7024da18606385230cc04f1b41033608780cc87db0c9c1f645b58c3216d212ec12704b91b6e19286da87630c941d846d9864a1b626fcc30b1bf1378e17d8eb48a0f136c74c41a7834e141a266c057099909f613e8ea89b5301246d441b98372378a3a6c06b0e9916fe02485be9b0b19346c2864a9c7b38f40f34ecd88c60bcc222846f193239ba69fc2fb08ca1a0462e81171a7e1c8a765c171056d37e62358df89d9302e408f4ec59d8a1254310826318d13b1e1308e0c9d8b05d42b18c829d87194c3264ec188ce118c2374ebf81ee047a75ecc5b0c8618fc22a829b0dad3aee2378cd90c813ae62b2864c9d6f0b9c17081470411383611b8239011a3832700c3031c020a3275ac46502313ace29f820c9d630464757c6990ed218b2756c545193d3aae29f82d387ca0efa153c4b51cf90a9615382d305493aa60688dd896e301746644b6f96de2dc40c58b0c93db111c222843f13d93a9e21285fa9d4b09bc0a1434580b20d12751c03518dd3a861f183ce992312ac6484e9f80b60f3a3acc0590eb1324601a8c909d3b0104053475989a21d6274dc0df02253a6628886470b1a15e2654cca90c593a5e0208e969d0b12b47424e93808a3a4a2cec0491d25141e2ce84d90a0d3a5e25b820502b53a5626a8d529b8b16742568dc49d17))) (q (q (ReplayFast.packedGroup 6 0x1bc73d830305ce081c04a8d61042a04f447080711ed2041210ac2e7040e025412a8615023a04f44ca88e116de01c408682fb1bc62c7c10c82150d2d04f61738207012a082428c8071019e2324075c2fb08ca3ac2067c163163d01be73d830303c209ac48d892911560c240378f03019e04f401080e30526119417d810d0f961f1c30a8a9f05da073449b80eb01d2047c0548b0d01f62e1408b82990d2d2c360828b19012e36ba49bcb15172e2e040398101173a32442008b9a827b0c0c781813c8cb314fc104413d8f9a0c0c54f8d9b1d8a0bb2067cd51010a01f401e8e5b126e03b45cf406f915624a418181e104d604747818d3b153e0bb40eb80cf0042038c07387cb0f8e19640378b7d176a2e2c055869b0279196658c8def163e2c3409e80db02ce02ac32c4f6b8ed218ba067c7c90f9a007c07880cf126e0a4c2f3843f0b82391269dcd3b1aa20214003803d1e1b396c07c4f0388ca0bec173808d841202341034e7b8606054413c828100fa335c7d38d9b8f9a2a7c1768e1d1a19335e08e8a9f05da07d45ebcf93166117fe3ae8c5b1bf105de058811e80bb03d402383031e060e440a3805d02561ecc2ff825f02f236847b38177039639ec5eb417786060e44095814704be0a2c6d0817902ee06b47d0807f1b36047c20282b519ad366e181825f1ece1ecc08e82bb0b6e125425a8f0c8bff051c2ff81cb09b23dac65b45ff994a04ac02f8d9b07aa3e843d98147060617fc14587b316ef038405845ff85ce09842ff8c7296af2c345ab80c116ed39ee1818e7a9ed7018c79b4f23961a2c2c05e8b269e0701740bf825f1e4601746df8067023a060c26f83d49dd3017c7d64391828e0c0c17d83911b420a2c2e080d90e4631fc633439188ca0bec1738eb718e6023628c8f6a80bb011c774814703823e840e18303063e01740468da105163c0c03f85010cae187c286408d825e0b9c174826118e6047c02d808d18e2007a02ec047028e07047d081c300ba047403f83a107220f3a774c0f51f8e097c15b8fcb1236039c12f830301ee23244cf80711a7e1a247744fcb9f8e011c07a825f056e0ae408e80ef01ee03cc6c38fcb04be0c0c5928a87177e2dd40c580bb05da2eb40fa8b5e9f970c0c12f8f670f9a1f2445589371a7e1dbc7dc89430c3e17cc1768f5d02a6150c686803f015d3f1e0238fc71f953f463af85051f9b13543274fcb9f963f3448d4fcf998a17ea7e5cfcb1f9e3cc45928b7500e602fc49783e317b53f2e08e8fcb1f9f24a47e6c07116493f2e7988b25173203fc03980ed17ba24bc22489369f8f011c7e2cd431f5b0c0c6a88d6100fa054414582e7040d3e860a38303007200dc7d04047862e011a73dc153095e0a32023cfc504be011c12580f51f8e39ec18e8fac9f93138c03181829f8f246c127893f02c20c0c18e88ab1f8e250c325864d19721d4c08f4fc784be0c342a88d3f0ede1aec714822508d602a475f89369f8b011c125817e9f87058c5e746498a0a1d7c26a86489f8303641454fbf89aa17e279cc5491f092ef61ee847589de161a082cde308ea030a023c24b01ea3ce412f82b9056e039c07980ef01ee361c18e8fad0606097c7b381e10f9a1f2448d8937115610fc69f876f0d123ee44a1861f0be60bb47ae81531a1a03641468047020a101461b807319222ef27dcc30d1c313ce61258f39123601c412789a7063a2ce404284f1156e306c1d18c19087e3e5e662899e9bdf0bec6f78c669e733ce4125831d1f2e3ee27dec27b05d93eee1ee80c69f733eb44944f979e72092c5908f969f331b2c3474b2180e22c827cbc31d167201cc4978f97174e04745bf80bf1dcd3e5e07680ff126e112460c4f399e72092c042824f063a3e5c4f184f118362adc1d18c19087e33144ed4f9782c60c745e74f89896a0a4279cc24b010a0d540f0831d1f12047c79c8d3a9f1302141aa81e100b601f479cc151007a2eec6488c0a9b0f0c0c02e8d8700f93c8e15d84e31e72060a73dc3031b12361e0a88f9882ff05fc7268f369643058c59046459f2e017407c455d89b612142fc40f58aba075407a82c7062e250403886450636361a713c037040d361e1818b3100be389c03e46458aba075407a83170acf02e411a455d81ea0b1c1608317128201c47b9831b1f5114e615c85dd0c89060671081810c9107c602e8d8681eb03d4419882f060607c42b3825f1ece39ec79181d518d6187c31086570a72157424a817d046d3c8e4a080711066097c5928a871e460adc15d805f1b253c8e12f80f301de3eea73dc0f5063a07c22b3c0f503e2250418e80711f62159c2b14e279ac239ea2b1c1d51962195a2aec5390aba158c7918e0a8acf250418180711f620754419861f0ace36745028f1909e23e245ef81531c4d3ec67d88b2483e32504181831f0482093c4d48a0500e23e3412f8f6703e228242a88fb89f7735447ae4fb989e2306c61084d30af107c6181825f1ece20cc417861f0c960bb42f981f11e5a12bc2788c1a9f173e2c59c4f238c423c8a5ebc5d109292d8e5b18b2901762de227dcbfb17ee15f45fc40f58606092c18f80f517ae13ec32b4bd781ea051c181825f051636841258bd7039614044fa840500e6111c59a4bd7905e20cc12f8e23028e0c0c145803900fe14040e1817917ae3b160708d0c97af082417686211c5d) (ReplayFast.packedGroup 6 0x27c17e831f04a2246c0388eb913563b145b68b39132a00dc68d8d8906793b161858e19156e3e5a759c1cf0c2a3dc418486d69d6326a44a78ed1134d03162eb80c49c03097c7d24b7b926e14be7bd88e11d7e23ca0d0c071123503160238e01018a068429788b911fa23ec29281cf05f20bf430f85c10c521d9435a87271ec2025409885d90ba2331422f83ff07f60a2c1e0825f0a8e321c24185fd0c9d14be062852f16f5333e18e8bdc96f7187c5bd831d199d36761ee80c8999f331422f89fb18a30fdc21f8bdc989f097c4f24b7b85fa187c63d88330c9a192c2b585710b6e3cea297c0c503423b14023897b12f214bc023861f0b821c8c3b287670cfe314c6f1809508be0fec1de83d707c6031c039896a8a5f011c30f85c10e461d943b3866918a6378c04a80bd08be0fec1de83c107c614644b584ef0b11068666b80c59c02170402381a1018a23f445c88ff0ac623ec17c81cf061a1494314875d0eca1ae435a866904460d3e39380bd0b09031670081a1069e073c04f8b7b1412281418685510a5e088c35c80c48a5f2dec5048e01034228142a880a9023e195c2e88c4f0a5e3afc4fd872b087e178c6288b091af914be50489e50ed614ba627cb0307aa0f4466283e3199e27b46274b7b9c020684762834f8b82011c4bd87e10fba25f44bc830d0aa21c8c3ae8c5b1ef618fc4b885dd198a17642e882e90c46195c24a8b03126e137c15c8964834338042e08047034223f445c88ff0c2a0be40e7830d069e3ac459083e51b3a094408e8eb316f60f32759c7b30f5e17642e88eb304be0aec27085f7092a188c6624eb391fe3c344704d9d9c020c74455811d1b3a3d344704b2185fa0c7c08e82511b3a22ac4708e4d02c62c8410e8a6d00b601f46a886bb0cba00ec7ce4eb18b82011c45c81cf061a0be47308b7b8a92088c35d86bf18ba1dcc3158685889a190a1a7c7b30f5e02a475841a19c020bf4086834f039e0bdc04f81a104a23acc7628a091282185c1868071018619fc33e86950d0a1acc089825516f6079a762c5c11cf53ace700834f0b8202a475941a19c020d3c04f82f705fa170473d882f106628241868ec501520474774811301b217642e883e51d520f347818f1104be0cf41458179034214dc2d64f1194122794786c5e517ce3c2627085f89e0702a44a08d9d1e9a2792774c1cf0d1e1a5435c867f0d6a087406181e702c201b4038813103822502762c5c11d6739ec419882f1d6317642e88ea91cc10d3e023897b12fa0c3402387dd0fc21704391875d0ece316c6298e191bc625c404a83e50bb217441df8ea90a6e0d3c1e6467b86120c344f340c585ee19ec35880c51c660f5c1ee85191db227d273dcf4b1da5389e329831e9c373d240f34e018b82011c6d74de99ee225926ebc6991ed5375604f81049b5f26a44648f4b1eb5367612f833d1f920aea6cdc97b013e23f26c3c8ff013e25f26b4c10d0d2d35061f283d10ac2125429b84b9077534ee22e840a99af194c75c4cb3935223244a78f5b1783027c34a86b503d52ea634a809f039e2e7e35a81e6973b024c0784b9b89a63f325cbc1d5047e0822595cde902151f1e3e38bb31c362caa3e3c7c7031e06445d44b8581e603bc7844b81869210c25bdc1311f812dbe30e864b0c9a136c7be41938bae18e202ec0710325011e0238545008e017412582c7028e175c7004937861238ea02ec05d063624da58fcb31178e062c5da47c79632063458f405d808e18743e38c6b00b92d9e0738ec880bb011c3e382410c3a31a4097805d16ce08cc26f8f3703092d9e18182410c3a3d4c0ea8cdf1e32121c3888151165b029410347cd8606054471347c7808e1f1c328870e8f8f011c3e389370caa0c744a1891b127e15443e680470c3a0c0c5b7825f1ece2e0459687cb17c52cb6181825f05da0ae419e811d01de03dc0798f5d0e5634345968b7b007e02ec5b34b8184be3ba46c3833c96df250c48d893f0aa224a458ac5e5161b2f9c6a08be28f8f1f1c18e89378e1e011a3e5c4df0af11f1e0388fc516491bae326864b0ad617ca2b1c8fb0aa22322297c5e51849145e17d8c6687a70d2c1e940f591c203d46f142199c5e145c24a40f5812a3aca023c047043203d416382c10a5e137c7db452f9baa3c4408f43918bc6276a07ac303008e090418f82190256075407a8563028e0e4410487b30a5e32cc32b45638606011c120831f0432158c0ea861f1b3a31ac6eb8f111e6d0cf612f82b68433011c10ac24100bb07542b3404780ba011c16382c102fd04f60398447021102362fa864e80df0bec7cd404780ba011c07a808d00dd033e598805b16f9023618d82c7011a01c46a18b30811b350c0468b3100e624bc5da81e119220ce45f6408d9a860c0c046828119ae2cc45c580fb173d0236455846505f60c0c1738279011901be07a804700ba0c6c16082c71cf601bc09e80cf00e22cc4470846505f60c0c6a880851ac201f414980af007a170428c862f0ec6199c29f89e31cb613c44ed843f0c25033e0f0826b00e2033c10a80711662232423282fb060635446b08293015e170428c862f0ec61d9c3338c5318ce14fc4d384f10c2603f45cf4215919201c40738def01b22cc4042807d067a001c78640cf82c6033c5d48d51010a01f45c28355004200f45e084ab028a1a7c3758d68827b)) (q (ReplayFast.packedGroup 6 0x376c14547ed851612ec14747eb80d203e23a2c0b104c2387237ec3e507a2156c6a0468581e2047a2c1c4b5190d0ff624c8344818b0a3425b8f2a813301c44a040918d0a011c04c83050c3a031437e86550ca223ec47f86390122025418e8519119215443f688e104be0a3c66283fd11e60ef423583d719b5024628c88c90aa20c3445c81cf0122097c4708e3b0ede1dcc35986bf0cd207ac10f8583026205840b184e911560c740e140918a32232445c828d05da04c428981df03d602443588c5b16f51d0629d86388d0b043404c8305018a1fac37e86510d0a0bdc04f81cf1dd23c6412a825f0cf61b5c2288e5f0d2a1ad43a08e328d0b026437e8651008e1a143f583050c3a03144bc897d0c7214c4590831d0a32154418687ed12ca097c17681cd03be024475f8f5312e21dcc23586bf1dfa1d12590c04712f20264328897d0aa20c1430e831d0fda259412f82ed1b1a2d7a3f6c5e517ce141c5f147eb81321bf43288099008e253c34289a70dfa0314182809f0c3a26ac587826304be26542f2831d0c721fb43f585410a6212545af8be7076e141c26a8bdb17c615fc5ef4b0f9e663c6255ac61d19891d0628c86388dfb1c3c04c46858132087632a870e827f3d240f64099827e23f402388b91192031417e821d11f61494297861f0132097c146828f08be0fe41f788f3087e333c3268c4d013b12dc6434099827e232402388b911fa031410e852f11f61ec43d688e10e521a1437e831d0612149430a82f9039e2f945418b75177e171c2e1811d173203a414c865d1bba1aec04c809d0a96059a37ec3090a4a185417c81cf063a2a0c5f08bbf04360d3c5f186d70a0e0a6c5f346859192238418488b9039e23f447d82fd063e193412985490d0a088c63086bb07ae0f7435988eb1dda1c9a342c64b0bba19342a488e1061222e447e88fb0a4a073c054834f023e1b2c073856b183a0a8c2a38255029e0a32297c8b911fa23ec29282f9039e23fc18685510a5e088c35d86bf18ba1dcc342862c8a5f154430a82f9039e02a41a78c5b0aaa14ba1a7c5250d621d041a74555861a1ae475e421d99ae04fc46488ff05fa23f402388b9018a155437e825f051a04c41f2830d039e2ad43b786bb1c320874479816101ee0cf255ac2f90d66079c0f48a85812a3a6237ec8c911fe0c3430a82f9039e238437e831d0bca2f9c5438fce8dfb238417e88c9063e2c8412888ab00e2058c5878eff16e5155609f82fd0f661ebc06280a9023e155412f80f301de0a3414780451cc23c0c2c78e888aab02a409f88c9023e23841f283cf0aaa0c741288f0d1155155647088ff0bca2f9c21685fa84f71464169413f821a031402382fd1a3604fc4bd8d9b05ee073c78c8ee904aa097c4f283090dae2a1418e8ab4827f346c2aa82fd018a04fc04f81cf1eaa097c78c413f88ca0bec68d82fd018a011c09f825f051a0a3c02280d91eba313c633413f808e15544bc87db0fbe119417d8d1b021a03146f48f3704aa098c7b48729027e319c6f180dd01b6025c37e875d0c5a146c13d46fd8612185436b81d304f71bf418e8be504f62efa37ecc23179e09ee2e385c302cd04fe3948255008e0c244bc87db0fbe0bec30a810d04d61a3c34c86b90d961b5c3b481d103a61c8c2e385c30dfa09ec73c8f3b03120c745df813f175939e602387db0fbe09ac7888bcf1776062409fc1691cf204fa37ecf6b1eda037406d8167063a2efa0b3c16902ce1bf27b6c31d17113dae184864d0c962f3c5ca85490bba05a40b380dd1f660a8a7b4c9790cae25f42a885e518421dac6124f3788ca0bec17e80c5008e0a341478d3f008a03643b78c67126e313e34c897d0ed2187c31682ed0a320ff41e0808f014d155668d82fd021a0314023855512f6366c17b81cf1e3209547748c4f12f6073c18486d70c2e2a14504831d1d713ba617b868f0d62044c77481e69e330bdc146828f0262036479b45559a360bf408680c50c2a0bec2aa809f039e3b4c34786950d6a079c098828d04aa097c36b867b0ca6389c1288f188aab0bec68d82fd018a011c2aa825f051a0a3c02280d918ce1a4c3458f5d12fa194c7138ce504a225c4486843f1ec301c40854f5d85f60364633868f18b6011c3ee87e1061a38644b88b771d7d1556023857b1a360bf406289650aaa25f43298e2704a23c422aac309008e1f6c3ef846505f6185408685e50aaa319c06c828f04aa0ba410b875d0e4618b42e385c31e9a1dbc3b8865d0d9e074c150852918af05a462b4f4d9c323d3210bc30918b61b2c10b86d68aab179418487db0fbe119417d868f0d32316c3b4863f0e4618b42aa85530b8e170c32d87350a513d6e04f81cf03cd3d560e7809f05ee043430a8ed30d1e1a5435a81e70e4e04c44f1828d06123d527a9cf7b1e9b33144b84f3b92ca094c0bf8f3112193cde70d81129e33043430a82fb1e22027c0e78ed30d1e1a5435a81e702620a3412a86d71d7219ea788c047121a2594786c07102c63e2a774c0d91ed9016e02d807c9a370bf4062804713521fac3f6894f1eb60be404f868f0d2a316c35a8eb11a36194c75789ab0a323ba44ca825f051a0a3c098804501c2079c16a8e19133e03dc0bb4f0381620f9475f83cf02ee0eec19c8e4a9dd30c2c2f2863f0a920f94762ce611b130efc021c3bb0086346268dc047129e) (ReplayFast.packedGroup 6 0x31ec05c8c71048e36425b4c0cf16ca011c18e8091060a2da47a4863896d3175c0674b658e1e033a5adc651194d077618286390baa173c2b7823702ea0772123c56f048d064e182819296170ae408e80f701de2c2a5accb6d1d322ce2585cb0b092612242fb4b0b961617dc2488f1f1e1d2c2e24384db1e2e007a4b5c61f1ad619323adc0b9079d0a1605c8ec90aee35cc082c3d107aa0f8c66e40cf819e02440238317063a0914082809912d5041604880cf048a092418e8317008e0414142875b1d110a16048804712d504160238979037223ec04f810501520a124b5c0b905091d6e7688ebc850b2ce45bf8e99010a2db405e8ee6837301c449f419582c20652067c1b9058206e416380911a2606e418d8091194e06e418782c70636024402380cf13ca366c4a08099141217941428bf916d50a16141828516162da45ac81a90b6e2d6c2fc818d09aa2d92142ce6d1d3200145978d4d0b6e3efc3e340cf83720c3c163831b0122011c4b5828517f22dac04f88ab1d7a3bfc0678c0911f614947248c03095a1d6a5fcce6d007e3c6a067cb311d3202145b5809f07d23bfc5fa8c09017a0ce42fd80cf1aa2396a142c04712d617041428e7b1e063af46048b310bf63d14042496b92ca25f474485e5166230244b580850bf617047994b0f81e638c23abc4b50a8d1c7e30786d58daa1d5a0aac155052108be323822e8d0b076c0494583825a04ac11b44fb85161fb40ad4483896e151a123c175047506e6048804705fa0c7c0dc848304be1c7c6cd88fd048e13ec2c18941161e05c47658621057203dc6bc45838b82350479b81711c6e195a27dc1890b05091e04882fd0906097c38f88fd106606e418f80470d0a091c502865718c2193c4fd8f15087e1fb425a84af080a13ea123c71f0122120c12f8047048e160a415c6231a911c7e241825f01220bf418f8f3b0e3e195c30f864705da08be11782b88c8711ac321471f9e76120c12f81b901220bf418f80470cae187c630864f10560a3c14686850e3e01143d98f289057097c04885c11dfa39ec29287b311e63c5421f87ed096a10145fc4685851e0a34022809f161e0bac51a8d190471120e04882fd063e011c79d84831b36195c5af85830aee0bf4788831f1e2608e401f8037023a3db459280fb1731160e6cd8b5f013215ce74c8b248adf15bc2ba849489073cec0dc809105fa0c7c02386570c3e120c2b685730c8e160c34288fb0a4a2f845f28be7190e180c2568bde8d0b31ec0238091013e39ec7688b0f1056098c342849517ce053c30282911bff0fe45ee45838b823bf4292858317c1120e04882fd063e195c30f8c7b008e193c2418f4f0f6623ec2928dff1e453d3e04882fd18f6011c04f8ed1105637fc34244838cae187c02385c10b6e3bf42928be1096a151c2418cc50bf93d2668980c48d0b1a145af4f3b9e3a0242799c3ef08920ce42044f2391f622ac2788be117be12b42828f198906151a789c2fd1a323c4411c47dd813e2d7a342cf191cd906e604882fd063e011c34287dd1e7606e432b4d9981e636623eec09105fa011c45c897b0d0a097c69f876f1c4e3ccc4be4685808e1f743f0809105fa0c7c34286570c3e06e478985771bff0a540b98dff1e513c4e02380910b8225ac2ee864f0ada15cc79141b992f2243474484f1164a2f7c74c8d43010a01f401e81b907422e6c6a883c31f121412689c2e7197f02e47648ee900ce08d2342c04712ca25ec45c82fb197e1f743f0809105fa0c7c713897d0bca25ac5f385c10bf61a141f78f130d1e045c06c8291051e103c17382610092344a79dc25f02e20ae476582fd063e195c323811d04753cde2e08d4102e23b2c12382b901ee34d2799cf331e6e3b2c12380f70a921c344b84f37808e097c4bd88b91a7e1a243ee87e101223a244b585c1051e0a3406c804501c2042c388843f1d7e25c24b5c8b9197e25ac4bd4f338bba178c15d80f712e1091e765811d048d3ca617e8c7b051e0bb40708f1e9e4717642e88f289bff0b9c1308d138e2208e24b5c2fb0e4639143b38435087e111c629897112d6045c1f783391bfd1a162fd8d130922098c787828f051a076c022849304621a12789c2fd063e194c4be89650bca0c2c3ee87e118b61b2c6fc8971196202e47648f1303b63cb4147804501e13c3e3108f0e9e3300fc02082909e230b9c0ed80a7007e3de2781ceff1cf627942f28a089dff23842f288fe9dfb281473d88fa9ddb24346a0cd4112813ba677482389cdb3464053800d03b639b4774c23509be061275ec07111553a666b08037001a029a744c07112192d86038892896af3c8c5ab80bb017e2d8268dc0a91d7d024668d80911cf30c6c3874e1d993e14c45b74ddb8b86196a6c6cd4300fd346e04880471a360b1c1608317063606046c68ddb039e38744f288e11e8e027c34a86b50e4e3ae44f14e1d830238745e3816311563b4475c8faa9c3b3c044a04ded8d02397a6edc8c91d723ac26c6c94f12ca3c044864d1b8122011c16382c1062e0c6c68d8ded1b1a38744708ddb1251387654f8163128617946fbcfcf181137b6464891b1bb7027c0388b6b1f3e2cc26c6c091058e0b040bf8bc69a8339ec4554d1b929e2594486817f1e01318607b8f4e989f179c6fb4c4d9bda106a58ac55116292dee345810696e703b47154b218fda)))) (q (q (ReplayFast.packedGroup 6 0x26c04a87f90fea0bec23280a9015a02f432f8c5f0d3e047c28c8521028a0efc1e080f31b560cfc1a0815d1639068602381a1131508962e484f1184609f460d4221844a0b5411042b9808e0ae44e688fd01322ea215cc22b008e0ae45ae8db908220bd42c98be90d2a1ad47738e02882339e447d42b98456024417f831f08221f2c47d8ebd164a377c47f856305711f2e73d841185fe0c7c1158047139601c432b8b2509e202146a18bdf1aa22e6c6a983a30a0a12bc20842b997c63c1401b803b040e02bc17381d90a0e1f2c15c4e3d9c7e23ea5aec94f16ba14944d3422b808e38f4127822b139a26a447e897b1b360bcc78acee70d6e3c4e6298e9a845738f4127831d0456011c46b88b9026617246118deb17753c4612a82b884573ae417d8091008e08ac2c986950d6a3c447738c849e23011c4a78e098266027c704422b85f6043430a80471316256c4e78ed3039e01c4186868f1baa316c36b80a904aa3afc08f89c301e63984235822b0a9214e2781c3e91e7d38f60238e3d01ea38f40238f0311ae3c3645c81331d7a2c946d38bac9e0738f4777c0471cf615ca776c6990ed21a422b9c95b013e01c42b98b5e9b5f17246d74ee782663d6a73dc4651cd335cc3484e3d80e22c94782803700763e1a6f4c0df1a832d7c3968b8897532c9406f87dd97f22e222c9c4651c0906062c9864c81230244188831517d102460c0809117520c7468087dd121934064a08047124217246a04ba9812222ac0c08ba91252246c184894108ca043430a80471242095c17a831d18fb037c702868f0d261a6436b86c70ed2073471e417f85f611943408c5d18f902460bf8181008e0c7404880f503aa2d8654382ed11fa011c4e680991cd103d64e6897b1b3604cc5af8d21175902460c0831d02fe011c04889b311c203d46f481d516c22a1c06f8b251a020bb26ebc5191c2d03d64708047136617243488e7b0ece259462981d501e902460c0831d02fe011c0488f1d1bae23ec3ee8e79917204cc2928bad1c822f826ebc18102fe0c7404882571bae1f74701c31d008e3a247014e6d84ae1dbc3b886c50d9e199c13a82a301fa183a734c0df164a34066808f6c9cb71a4c34c86c70ed238f6138862d026214641044e378b9239ea048c31d008e235c04889cb1da2256c3eec1d5197d0246023807111ae02444ad85730fb902460ea80909a930bec232868f0eba31f66f18c7d0c5905fe0c0831d02fe02647d8417f83020c74023817f136623845b08e0282ff060418e817f1a91380e06f8b2517f23db26a4c0471e62262c2e48d489bbf17242788be517be12bc7e84181830224a44a088ab08ca011c701892083030604023831f0482377c4e6897b1b3604cc7044e3181be32cc0894e0996da34845dd4ddf83020c7c1208b87178236e412b80471bbe3af46a68da71671377e0238c851baf04cc6b44c859d1232126b4c2f51ad23b4a6dcc0471b712f0602389b311c2278c4b28f470a4a04cc5e04db991ae256c76889ca96bb011c5ae898a9b6301246d84181830202647c64d6981be32ce34986c704e12d764a78133196506060238181136617246dc4181830217245ae4d01807234020d0c8c90342321606f8b39172a2fe66a88039001e03925aec0471e1a262a0c0cc230b82060477681810b82011c5ae89b312ca27947a388e105ea04cc04f86950d261ad43638e3c970f092418f4b5d808e06046f58b5d0b820c7c1248bf9170e32144bd4b878b820c7c1248bf904ae2e1c6a6c8b9190b04cc5dd4bf9808e273446b89cb12b6027c2928bf896bb06045ae8ba9808e2484486891b128224a44558257039e0be476983090c2a35a25aec1810b82011c642817f16ba0bd46a68965132a3d1c470813317512d764bd8d9b1ee604cc5ae8d21175535362e080471f863522642c047139a235c73d895a94db37640698ec884fb12bc2ed41818302090418f41818b82011c18f824f04fa07340c089211236250449488ab05ea095c1848615021a037c6ef4181990a0604326854914da3dcc5e74a6d808e36e430a80471a920c240b1821f0d7631746a682f514da38226a6c72311ad35264c58d491191344e6468274990b011c64289cd135223f44f28a09140a0bcc33d810d0c2e344a642c0471a9a36e40bf8fc284fb05fc2e0804704fa24844a089291a9222aa5c3c46501be321213ec0471bae273447e8f7301be29bc5c3827d05d9375e2e080471a9a3f0c6dcc9b311c21c8c6c8c4651ae71d9c6298e049ad7001c007807c9a9b262c46489951a93037c12b84651909344e2a88e0897f3119417d8dd71bc52da6106820916b701046dc45d5865a0ca4204456d808200fc145439183ba0e444f341dd8bca179c4fe40cf8ada3bba048c569017232c42d48f6e808f011c73c80ce808f02440678b5b0122033c02385d503b9091e18282468bab1754585c31d0e1d175612f8b0f060a20ac30e8c7b16d22fe42ea8ecb02e22c2a5fcc305001639a45bfc28f008a0a325b4c25f02fa0cf415c811d09b608ea2eac30504be175c123c0c5032507765b48b65063a033c04881dd048e0b9c13185d50c3a02e411a823918e2150473e45d5860a18e2123c1dd019e0244182861d051a053c12385cf87e2117a0eec0cf012218c42e782e7060a187463d8c7103b9173e06785d50b9e0c1430e8091048f) (q (ReplayFast.packedGroup 6 0x2ff222cc55118b61ae47bd82231a36270a134c09f008e09a422c8515939e0c344c54459863a0b5418082f708b109a618e82c5013e0bdc0868301008e09a44e589cf1316154430b81cf1f0207b46ee86b10d6e095462d86b918a6087c72f8161089a14e222cc0df02261a5435a8f8284d30c0404f82f701be044c34982690d8e0b6c1a7c6350b8209d213dc09f05ee073c74d82698d2a1ad40f685191c9d08be66289fa82d30b9c117413996f61a4a088c09504f5043e1f983f104d1026611885148087026402380431b3623f44e6810d05e604444f28257021e094409c86531412185c2f2830b01be044c3478c5b0d96085c36b863f054226a40e685491be104e61288047139a095c179810d01be044c34786950d261b2c33f86c704e204c409c89a91ca6282430b85e506160a8436b8161039a08d47d18f208273011c4e6825712f6073c1848eb90dae185c504410f8222279447e8d9b021e0c6c4bd8047139a0bcc12b80df02261a4c3638271027209d42e285cb0d1e1b2c35c8c5b140a05a475882450aa905a6418882d039e0c2449b8a090c9a192c2a485dd0446087c15180ad02d23eca088c2c511fa366c0238111139a23f40d2c0df063a3502088c047139a037c5b6872d1729043e02389cd021e26a41228de8821f011c184897b039e273412b82f3021a037c089868f0dae28dc3968a4e80870264088810f069e010c0d2845904a2011c46b85c9150e2f94662845f18a223ca22cc04711ae172447d8525063a0ac65f2841117c10696021834f02220ac44648459008e235c2e482f90a5e23ec672864b0a4a23cc2ee8629087e1d42021c34f008e3b4c347869918b61da40d28eaf0a3216d432981a11c6e010c78e898a80873ee44e183e505a6010c75f41a5869e027c0888047056218bc128831f05c2069434dcde9131506967118ed30d2a1ad433f809f05f2011c0d285010cda26ec0398dd5019202a41eb811f1d7e392c1e7466d813e011c6f4462f9da61a643b485b58d2236e22d8c245027515565b5872d171506960e781e7034a07b21a7c8b9008e39ec4ad413b82e2084409d8e548563091418f82e105c63b2c09dc11d1bc9043e04c82b10276011c17c810f1316235c4d981cf013e3b4c34786950d321ad43b4872703da272c28c825107ca235c30a834f0ca606842aa85491d890d3e30a8eb90b5e273c2a48554821f04ec088810f1b5e16c40e782f904ae0c241a785c90b6a3bf429286290eba3acc18e8a828b6b0c2412b861504a2194c5418eff11fe085c36086c30e9e1b3c71c410f821e16c671b88e0821f04ec12b85b10b6a39ec08788c88b6b36bc33d81cf069e14ba2d8c11108b309445f4434f85f2185408686971da504ee09d82b084e71b2c36b81cd1d9202e4073823502c20a7a0f5c30b0bda34546fc41a58a3204c42d88eb5039504ee14281a48223011c16282b105f207ac088898b11ae26cc0e7809f1da636e4347869504a21ad40f685190276335c4e7413b87ca18542aa85491b7904460f582c505621a6c73d88c911c20c6c087c5c90612095c0e787b10f5a1934325810f1d7215242ee80a911f6047c336834e821f0c2412b81cf05f21854326864b0a92177411186bb0d7a1b1462e865d0d9e09cc22c8453021e04441508139027616d4317851f02cd1a6e16282b11c6e3bfc18d8317153e37da2b9c6531ca5104625a8cae83d70b14158831b03d50ac602388b912ca38b44ad41eb994e06960d28f1d1b71069617c8e371dfe23fc4708257061617247368df5089a3b2470386e482cb279c12b85c901be09d20aec1cd196103d601080b58122250204ccd01121902464558465008e39a44904021808e008404880b5049203d44e688fd013225ec6cd8a0505e6037c09981130d2a19fc35786b51cca06642c081ea81eb008405a8249063a02440238db901ea22e447d85251a9a390460e40f5808e382464240b58122011c07a8091008e02d478680911ddd02d6023857311ad024601081d505fe090418f8b6101220bfc010824103aa011c0b2815d08221ebc3d98ebd164a02d41588207096e0692158c1d51ac202e415840b583aa31e405a869a88230bd417f824108ca05fc2088d730c591046356867d00e2030a158c17b046905760ea804711ae119417d817f00e219f435680c30c5a1d9c6298de3012a31e4103854302ba00ec5924195856208d2061c1d50a3231e410480950262030c06480a90b02065411a41658822090c47d8b6702c91a6e11a817b1ac1104612081d5008e32c44e540b5816a075463c82091ac2010450c871104ca0bb21d0c5490e190ae60ea8c79041208ae02084b302b908965b58d211769069601d815c83431a444e7402184560ae418e802111fa011c4e680df01322ce45ca80391e09008604880470342008446b88fb034a192c2f78224834b3af447d88ff0a422ce404281a51e0a2f3c01b803b1776063460d83a119cd0086048804708ca0084672864b0bde104411281b913f2037c702865f887e2caa208c9cb138601c4278843f1672306c6928c1880430684023802100e2037c0b280e7082114862a88c208823047c05b8b391aa22e520b2c071007b037c6f7402184a607843fa87f91396273c0388551167230840d28bcf1e0a05940108037007600e401e8b6d17762e54605809709561a6c0a2427d812e) (ReplayFast.packedGroup 6 0x158c21543ff808602ac12584ff07fd14e629e8e4e89ff0bfc18d8eac890b052405280ae87ff0bfc18f861d18ee117c1ff80df1ed90b4e17f82d288ab010c17f80ab05a7187463d80d78c3a117c6388c770a8a0fcc1fd8515078102ae021824b008e02ac46b89cd1316273c18680d7136611542f2853f07ca0b4c1dd80950672378c4dd868f0d26111c62d86670c2218fc2748f6488ab011c12589cf1316272c2a889b30cae14e210bc9cf1316272c2a88a8717c6121466289b3139e270c2f68f8f17cd035e02380ab0086085c3fb87fb0a7e0f9416983bb014a028c28a83391b32003c13283f3137601fc22f80d700e6111c2018a20842f010c12582ff0cae148a055c0430156085c47e88c911fe0bd418686570b9215544708eff04ae39b4320844d08aa13fc3724555858a1ebc3d9853f07ca0efc1dd80a50a2a0ce400783f311d601fc22f80731431145605280a31b3205da113c4790af1085e055804305fe092c08682f3042e145432b82270b7a39ec4f2825701be19b42aa44ff8cda1d72113c2f3021a28244f3861508ca095c63e41eb81da07aa10bc0ab008e195c2de8217034328246c881a0842f010c179810d1cf6037c10b868f022602547554217906620bc186861705fe092c1628c5b0d7238644fd8ebf01ee02a405b82170dae089c0a58149016209947b382b7057605e46b74227839a0bfc32c421785b609547b382b7057605840bc85f1044e38bc24a8549029613fc05785ad03960f9c6af416585e6119472d8c668157010c12582ff0a46145405588fd119223fc4708eff0c2a0bd42e482571cda190422684550c56085c3ae40ab8086092c17f852302ca0bcc08680ab0aba095c2de866d0d1e14fc06f8f9105a5059606f81648cdb185c2f282168b7b39ec4d4455d9cf627922aac68f0d86044c138809502623e1a0b2c2f3141205946468c66815702ac3b78c5d0d2228244d489e5140a154429cc5e5085730142ae8c08815739ec50489a913ca24dc502404381560a14021429f98b63862021c04312fa02ac486842b12ca091445c8555008e256c06f830b04ae185c179810d1d9202e4073831b053e35045ba86870a71155602180ab121a10ac122804712b6259445c80df12fa0bcc086804712b60c2c12b86171d9202e4073829f0d0e15545be85398176040a215c24512fa011c4ad88b902e2037c76480b901ce03dc11d89710a9210fc38681070d1a1dd2021c0ab008614e42de88ab0cda194477f82450c3a10aa336c6510c3a16ea2dec5390b7a011c04f8921034b0c6c0d245bd808602ac2de85388c5f0c6c5af45bd848a194430e80470b7a273c2dd89b30bca10ae764845f06362f9c21585fa8b770b142dd845e8b7b027c0238245063637a22ddc0b9048a05c42d88ebf047616f42ba85f68a7302ac02183010a7222ac12285230b7516de2db85f88b771ebc30e8e1d1dfe37da29cc0430a7202aa14fc6cb0dae0a7c0e68161046914e6180861d18f63874180809f05ee011c31a85c10a72250c4e782450a46279c12b80df0b6b344c08945398602327c2a086350c3a31ec04f80470a7224843fd82450a4626cc2f28b6b18120edc2db8747195514e604f82f71d360c0431a8c9f0a8214c428c861d18f6027c17b80470d2a1ad40f681cd05da16ec30e8ec9017231c40698ce30ade37640be823c8a470b1418f451d8b9a361222cc4d7092909ee29d82d28157010c18080ab04d3187463d86510c9a192c26d856b1ef902ae021830101562434111894f12fa0c3430b88b9008e256c179810d0fbe1f6c4bc827b04d20b144b280df04ae38ec2f2876f0ee239b4340865d0d9e17142e5811303a2074c15082a3013603a40b3426992fa253c4bc85510602187418f8be3090a33146bc826912e109ee18b897d129e0c744bc88b9008e256c179830101be09ec4b282570c6a170413a86c318b624da13dc30112f21544186861d18f6327c31a827b18b63d3213dc5c10a62011c4ad88b901be0bcc3f086c319c605e4610827509b63c42055c043060202ac111c6551ee902ae0218047015622ac46b88c911fe23ec17881cf0c2e0c34111827b058a238412b8e3b0ede197418d8a9c84f7187466288ff0ac62f8c479872b04d3178c5f34223862e02ac02388d705e2010c11188c90602011c18e88d711c223fc18688fb0c6a170477f825b9cda38ea12cc6c70d81088e0558043063a0a5c47f856311f61ecc1808c9f0c6a14c46108485054e15e426984dd179e306c60684ef0ec102ae0218301008e0bdc04f80ab1242246c12981cf01be044c34a86b503da14646a0831b193d02ae04f8043008e09a428a827b0156262c2da869a8157145404f82f7021a011c0e785390b6a1fd43fc89cb139e26cc30b8551126e11643b787730a461474340865d0d7e044c12d82590446087c06e80ab02cd16d618d80df0aa914e61808047063e19b44e589cf162a26ca28ac67b132a0c2c4d5427b84f61452297c6970225145618080471396273c4c589b30aa2116418e8f8088b3073c04f82f7021a07b473886b7089a314c72f427b813e0bdc13d899504ae0c0418e80df02261a4c363834e84f70c7413d42698086011c162826908b2145404f8de888b30c0404f82f70c3a011c33689cb139e262c2a881cf08b21ac40f68519198a117c31c89c307ee10fc2f18bfb0e56))) (q (q (ReplayFast.packedGroup 6 0x85c06188ff008e06844e7410f81860844503894312fa011c4e7813311fe34745048d87060208bc1128bba818704d410b8047021e272c1088135008e273446b89210fee1fec17f807104fa09040bf867d0d5a030c60185430a7109f6023892100e2262c2a8827d1366058c13b8fa884fb011c4c5892100e2078413e83d707ba26ec19c8ce7077602941008f05166109f602388d7139a248403882fb18ea1d0c3a486810cd60a8c63380c701b609f2087c135042e084407a8043008e01c418b8a9f05322cc4782803700762ed4137810e84ef0c5c0104275927e04cc4bc41379ebe281209ac21104ea011c6dc89cd12b6235c04f83011396327c4908277044a0c5c09a81371c922dac25683b7077214147418bf517da135c5e386e917dd09de023895b11ae027c490807116b109d610882751172011c13b8e8901be0a6618b8b3117f22e2a13bc21104ea25e413b83010c3a010c2788c1b193e150428284d5184a33142f1897084ef22e473d897a84eb010c023813304ea0c041178bb5062e2eea13ac0430266011c07a82251b36027c71e4225862e0892133cc1d1c822eea117cdeb1c8218ca113c04311fa25ec6cd89e50266095c1798e308423062402141f981ee3b220e2c4e119ed042e223810a8297073c178865c8293321c288822682830c1c17640bd87920efa04dc5150ad6193a048c54f09d6161a021c043013632d4048409b8136024402180b585fe187c63d86511c9e14cc5b7409b816a024402180bd0135043e0a58c068137026c02388d711c2232447e861f04ae0c242e48cc511e610fc2f3871f189d033628c80ae81371ca417f824b021a187c02380cd139a1fd43fc898b1366185417d83090282043c0e681c50546319c04b809b01b2036c108822f0b86171c0a485190a7e3d5c4e5875d0ec61ae436b81f90d160a640b381090176152a0a4c24b008e02bc1e08149067226ec6c68073164a0c6c598422f8496084418482fb0c2a0434391875d0ec61b5c33381f90536183a108c43f088e270c7a289ba83f32efc18d8bc6838b0bec30f80470d261a6434587691eae146466289c3087e03b4084807307820ce44dd4141808e26cc125861f012a0a8c349868b0cce05040fa8cc5138610fc2f380ed0c220424274806d0389050617f861f021d033639482ff0496187c02382f3028239ec41688311352279406f830904ae043c0e681f904ea17142e580cd0d0e08bc074c43f1e690336184810d0dae115c30d8a3314d2025c04d816701d203320fcc2f3021a1b0c36486d718a61144702416581be0bcc086816504e2114412c416585e6037c6598e0482830bcc394810d05fe187c0f08047012a159c349869918a61b1c3b48691105a20c44d489e501be0c2412b827104ea12a42e2810f039a07e416f861b14d22a4c62b852a821f0bb4087845e817b010c04880bd008e235c47e824b0b921ebc3d982c50c3e2f940a582ff04960b14291861f014a028c0a082ed1c4611520a0cd99173209940a0801f04ee3db20a5c45f0b720fec2ed84b5078102f6048804305fe092c16285230ca6187c0238c7b02ca27343fd898b13960bec232826705ce07640a58e2308aa029405785190a863d5c2f9875d0ece193c10886b918a615240b082a318be02f4110445583ae187c6ab4267808e1fec17f861f18f60bb413384550a6a15762a18515892a17cc2b8864e88ab0bfc30f82ed04ca011c3fd8c7b0a2a083213bcd4301f62c920a5c1d905ce187c0a581490be62e1415d416580860bfc125852301220b1430f804702ca159c04a845501be3db413b82ed040e09940a480e488ab164c0b2c09100860bfc125852301be1a4c36382f3058a187c0238e7b1eda059413bc2e718c227ec11fc43f1bfd0596176825504ca09c407281311659024613b80910086250c11f82ff02ca187402389cf11fe0754176825501be0bcc2a28c77041a170404a85b482cb011c4e78a0905fe08fc47f81d501be11544f3825702c909de04882770aba011c02181d5048216f6183854516d231da2aec2770169155611f817119050a8e46b8de3139909de0218091008e09dc46b845511c23bfc12b830b1d9202e40738cdf1f6a0a8a13bc0910086011c2aa82ff03aa1874176825518f608fc381854518ee31e45cb85c1012a04c413b87fb0a7109de17982771e261b2213bc2f301be09da2aac2ff047e07540238555139a1fec3fb8d4918b611542ae89b3040e37e40a489c31d9202e45ce455d814602943fb87fb08aa26cc6fc8faf1385155617f8703047e07542aa8567012a081c09482f301be319c2ae456785e63a6a2aacf1d0aa9158e2a4863c8aab0bcc11f82ff0cae0c7c34c87690e06155428c8f57105e157641985388aab0bfc11f81d5172e06742b345398172337c2b784ff8c42173a22ac23f03aa0ffe05c8de481af178c30740ab825204ac0e140918086011c17f80ab1156248448d8943021a0bcc18686170122250406b892904ae0ffc2158655127e24dc3b7854518ee19740e68b6888570b2418f40d78156010c04889410f92035a1ffc0ab01222504021831d042f0bfc7564091812202ae0218047049602ac1ff82d30856195418d82168857011c1258539139e26cc2f2898b1396154421543ff808602ac22a83ff04963bfc47f84ff0caa158c18d8b0c89ff092c29c8eff11fe) (ReplayFast.packedGroup 6 0xcfc2e28c770b9a08622e2cd8907a1156e30e87790efa156a2dac46307ae0acc30e87790efa1374170884d07b2211c2adc3390776150429885cf09290b8630e853b0ab60eec671833f0e823aa41708cf5094916c62a085d30c71165e233843908dd10862f184208b270c341774577858a16c22bac0311ced159e1798e6e8abb160c706454f88c232a222ac46908aa11ba19dc4270675152e59f836d16a514b617c862a8a43118423187ba89f70bdc08c420b8256082a272cb2703162f0a228cc5b1be50eb620183ba8757100414743538d02378c04a8303041a0b9c69f433b80d20d4a113c00d000a029a05ec4e5092902de221843b1115006e05b80bd0b2a006c1d6801b017a16542c680b7079e0e141dd401b817a165c2b085690b2a164400d80b706760c6c7528227045a1114228433b817a165c00d83030b1a0cf42ca8591075e0eac18d833b1d52188413185d11e85086624a81d9043111ee22b8187967e11ec5a9401b816e006c0c380bd0b2a0eb608f844b084e0f3a0c3c0b700360c7405e8595079e047c034876d088a2a3c66240bd816e398200dc0b707ce0bf418d831d0036112473083cf0ab615842b48591023e0cac0c380bd0ba210146be8ea905d204a41454187823e11f476a8d7904c2089c66587ea8037047c18e831b05fa0f9c1e883e70b2215a42b0855b075e0eb41d5833b069202f42e88d351d523414665801b0fd502f627d8273039212540c380bc89f70984795825f0fd5115670f871488a32fc45fb8b2916f20dec05f8854844f38840c180f3023d02f613184a4816f02dc2c68597017a0c0c19e8595077639ac1a08226867b04a429040bd816e16542c683bb0682346405e43078f8e099c5488a17031e29aa159c46108c6213a14dc46108c623ba13bcca503910986003826101c213ea05bc3e50a9610d4329831d0566047405b80b906363a1c2d6854f0a321144116833d0a7e14ec29683cd1dee0bf4787829b060e09dc2258455154e331213bc53f19ce0d2c13b454b863a0c6c2a5454f84e6153c0e542b38636168c2d285991d0e0eec159834104e6089a2a7c14d044f2ddc113454b888a2f72151c3f3054514e61ba8c2e8a67110449a452b865a124424385f90865115e22b8c3506ba30fa290c12d041113ae22b8b3f08f70d6c5a3445786d20dd4614445587b624cc4538eaf121111467268d931b8510ae64b862a86ff179446f434f9cce2112183c85b1cce214a177c4691d7509ce094827285670eec154c38707990a8e1308d388537118423188ac853312dc6f0427f997208ea13ec5d9051909de29b80091a3109d6340811884e704ac0e0426784fe3bca118c61f1a0d08be17382e3052508b65df8b25031e2f7a113c11d0e8908963718472843f1114308416597ba2c940808b8882bf110c03983db06fd04d6233841a821f003478340f581ea04d4653864d0ad615c4010885910de21f432585dd0c9a1524425810f110e095c18481631c1e1b343688c5d0d7e087c0e7886305fe1e343c481650d222262087c64b0bba339408782ff004221f4447884b0f1a1e2421f815f02ca2262087c021112e2164278887d04a6218c0998e3f11320c04117810f176508460e7821e837336a47208d21078505966718634826f05f42ba823a826b008442580f510b2225c43e889b026a04dc0dc80b91d9208444438cbf0616095c0e681d502ca04cc43142119d7e0aac447823b09e211ac2f1843f0a92052431e41b98042225c44d886f0aa221642788c0518021d7c269847a826b008407a8859112e21f40dc8241062e0c444318133042204d444c42118a4a099a0dcc02101ea094c0dc8217113106e6010887d1cf6212a066c2fb0d0231746f18f57012a033207ac0f5004221f4425864d0ad615c40dc88870f1a1e243258e2d11320c0431b41b999ca223c32585dd087e21f43c4884b02be22641808b6e82bf172472240f581ea057c1628021113621f4010888704ae0c2c30b884b021a0bcc06f821111320c040dc82730cda21ba0dcc6c3037108461798eed18cd06e617980df069d057e07a802110fa225c09bc31f10960bbc18082ff01be22644318c6718fe1c0207ac3170042092c12280f5060204d643e884b01be18745ca850d0c6903d6010886310de226c44b88990a4a04d2061c4bb0bb5010e25b815e804303d4061802105fe0c7c0218189008e192c21582af023e02dc09b8da5037212cc32441b981ea010c0c482111c9206e2108c0f5166104de061864b00420bfc07a80430312011c215831f055a2c7c061864b00420bfc07a80430312011c215831f05523d9c157811f016e17bc30f8c7b00fa3584005855d015d03d618b80c30086062401080b501e9043e1808649095e12b4319402180420c04061804700860624087842b018606246538252821f19343258137063e043c10841378c9a192c129822d12d60acc08f4021818619342bb8020821f187c15482af05da08c408f402196ca010c0c48021026e0c3c061864d0c96177413b8d830422043c6dc89cc821f010c11386151782095c087830902c6383c53386cd0d02052c2c988b8821f010c464810f129d084630f82a9055e3dfa09bc0430312281447d89cb12f204dc13a82fb1ad2027c34a82db173d06860b18efb1c1d05266fd8610826b14840a48c1c821f04cc68e40c3821e)) (q (ReplayFast.packedGroup 6 0x2a640e28cfe8b7f2a2454685bf0d770bac17286ba8d9306240d981af036e1b24368c4c915121ba454c86d1093a3302374c6210c3a030a364c1b7036606bc0c486c58d8a132436886c915311b4630e861f093613dc2bd8657153d1b262038401149a040454746c58c6a013c3978cef0d8a2a5c26e8d7715151b1630c8a430e5e33bc25e83290992013c0b686230252047452d8d3301da2a6c73f81c515151b0e3378cef1ab20c62360c6210c3a2b6c3018ad901870a0c06146bd850216fa0dbc1b3036e06bc54846bb876a0ecc10646b98c42187c2fb85f908260a5c33546ad8bc62c22354c67515b919ae354831888b3188c310832b08b118fe1b480511ae9120e2d084828c670dd46a543458c462b1c55c8289865607120fec023004a28ba0d9c1fd036228645378345154618d40d98aa50512135c26e8ab303922aac557866b0c6a137455784d7155618fc319461b8c06186c0da46338c6a135c55586330d7106ce35681b315551ab60d88a1914de013c274836903921ab46ba86b99d1e167e55684830b3e2ada35bcab709a3187430f8656868b29bc1a28aa503662aac24e81b114320d74268804f031234f4356c61d0c3e15ec32b8ab6836706cc54343458c461884094832b068a2aac2598458868b29bc0fe81b114320a2455984cf06560624274837503920d1426e8aaf0c7e31b4335c57b0afa120c556463f8e5e1a8c30c863e868b188c3108129092a053c35642898c42187c21684e10bed07f60d881890c42187c17482b7150e06cc50c8a6f1556297426481fd15660a241a28aa30d6e19ac55284e101fe18042128aa88d6f188430f8c6d0af6120c3b586b7155919ae264804f0e5e1a8c6778d1119a90d160d88a1903662aac144804f0c4604a419484bd038a2a946ba863509b62abc09483290c4612f40e28aa5036228640d98aab051206241a2866b15610d16264849b068a13dc553857d07662ab2335c0ff08022aa2144c37506d22a8c55284e10c6907f60d88a1914ba2a1c0d98aab03fa180c558828901f629420feca8703662aac537818914ba34cc351872f099206c450c81fd0cd62ab41bd8d548d5b188430e860301862ac2335ca8703662aac537818914ba34cc3528c9d036228640fe81fb155a28e43568aa30cd618ce1be86328cd712645378a5d1a661a8c39785dd099219ac27b86490d6f15f455746ad8046126473a44838c461874241464989ba18d4324469f95a22af457584dd0c691a6e311861d0af615f4512848383fa120a34bc36906ea2ae2346cae906d2288233acacd06ba28b2336c80d0bc62012335ca6f14ba2a9438e8ab28cb3188430f8fbe8c930f1455d463f823a29120dac607155106c60da81b1150d18de2bf8a8b09ba2a5a31ac6230c4204a419484bd092918ce3018aa90c37100455845f18c0e2aca2f7cad3157e0d7451145d3893a126c562408180be00ec0cf80808b9b0a04690419585ce06522e5c55106c1171617c85250a9d0cde01484a319e505162558336806300c42548144873f0e7c748458585062d6a2adc55b0b0a2d2a2ddc3d907b621fa2c2cc2d06e631022adc55b16aa0d7461b455b86b20d9c5a1453b852e1a8c66a451d83f636a21d4c1fb1b690c662688d08862719043b786810a2d0b8617f831e85671114239420f8606051c10741eb84ae07aa134c2630ade3b1a111c5850cd21c6a062c4630ef21df415983010b62031442886511c9e147431a40c585662ad406242198602088a062c4630566212421c863b018a187422683e507c6213442384ef04d208647148df3108221142dd883d010a112c6f3421988720864170426988c60acc06283e5109a0f8c21c83010b620864285850309aa0b84231844d1c5237cc42085771089031610c846305661874062883f042e31dc2a286510caa0eec428884d06721004423844109de310c6628c891092178c62240c588c60acc18082190c3a113c22685c5198a0c4c4248439018a09a442840c58c3a146429d884d198a21240f083010c76336c2f188410ab620f41d484f10e1e175c6248bf30bf60c6412f80c48ab721242f1863b0b7621145b98df88627118c15985c50432187466288490872172c189833187ea117a189c2b303c2171429d83010b620ef411383130a061d2c2d5431388c60acc10c85c50a76212421c85cb060216c41aa831307460e34328863110a2178c2ad8c3b18662d4462584a7066200a402886e70dda33bc33a8d0b00f22f440c48e828ab7118c15984d50ab5172e298853b060216c43bc877d188e194431888510bc6311426a8ee50a05171615984630602086430e83bb193e18e419c84010ca21954662884710a2213442484410bc613bc6228c8918850c4e23182190566085c38783130753210c41f883d037204cc5d743138432304c15983010c6a1704231844f089a0b144228445188e112442485e701da183c20f870b0ea90b8666c847284330c4c10c83d708c61de43be82b30ab6211c1ec884d05c20f32189c21907ae118c15983130a76151442683d90752211a2dac57107990ea61d485ab89a60f321d4cce706720ea401b8d19079d0c4e10c83d708c60eec19c884707b221342b083cc84330f5c23182b30b6a086426b834b108e0f64426853b0b5a16ac1898222843316d423183d70ef21df4159855b108e0f64426853b0776) (ReplayFast.packedGroup 6 0xbe019802f15aa120c545402f811200bc5798483152100be1e2802f0906055c57e402f81860bac017861b018629ac0c78649071634b2017c02f006604a456084b708b20d12017c02f00022a5c2618c6d0cf315ec2688a9e805f00040618731193a2a5474b8a35005e35ea319c0c305d6186e65e8dbe875300cc567808915c20ea457186030c122b942df8ade806700cc0ad43a98dd22a9a19dcd05079900ce019833b086a0ea219dc033086a13b2019c61f0c3a0cec01986790cad0cee0198ab682af16a4268403382ae00cc164c31b161100ce1648032855b188430f84e3055a17e2164c31b0dd21174207833b0002030c310861f0c6e0a0424b8479059217dc15684131b5a186c55f8a2314ee00a418c8c6f0de1186e5168a81031e1ae2019c1570686000406186210c3e117455e8aef0dd22bb40198a550c6e11e42fb8d0f0bf100ce1a1862108ba187c39e803314e9055e30d868d0dd20cec34b863301860a040ab824f15211a5e34686e908ba103a319c6030c6616a454c468d8c362adc33cc5a9150d19265128483142d18ce2d786e9156d186e319861a8c6f01146e446338dd21ada30dc33b09a216be57d859b8c062c1a19dc33b073a0ea4276c45d08110ea60618dd31a750cee19d80c30752142a1d5c9351262154448b43a98b462a7a19dc15b0186120c1d483c08457187430f84ec82b7030c1154001818600040ad822b877a3a5c1dd415b84560eac06180451b9612cc0ad82e50c3a187c19d81fb063e13b62d1865686770eac061835509d9000611583ab01860cec00083550806166c1da84ed89da142a2cdc61b143a2b3c1bc8ad084570eac259835501860b94174850b0a12134c2768e971b6a08ac0fd859b076a16bc319831b051d18ce19d800108022a2c30dc61b143e0d7c510461b86c60d9c56f459b8756030c1aa850b09da3a5c19d80010776168c35444ed818613b46d483bd0b360f02276c2eb05ca14fc1df85a704190eae1d5833b0002030c17282e90bde288c5698db106ce0d8c34684ed15c1174e34b8a1d06b6286a1d5c00106760eac06182e505d2186c50e836506b628842e98a1a8c37000419d83ab01860b94174837506d20df455c8ad10ba736c4276c06b0802100c18b828e875733ec50f8369159d0cee1aa80c3010901ae06186bb1b5100061aa806b06760002035c06b01120eac55f855709da14722abc08915211476061859d0a3a0efa276c3ab011201ac55f84bd076a18d426e83b3018636a417582e5041a04a41958623038a12ee30e84bb15f50eae035837b06fa0cac06186230c3a04a41d58549036e36a425e81c509da180c30d86e915c62c1c25d86ba89db0cac0948623097a07140618da90c3a2b9435d8b09097716a46cf41b78c42187c55e8459036e2b1a22cc60315461ba456243ab86861a7c324832b0c4604a456184bd038a1004580860315fd01de287857d0a5100060448a2309da01ac50d832b0252188c25e81c51456022451180010756287a000c45900d6286c31a832b0252188c25e81c5145602f450a84c101860224511861f00ee1cd435184f5000205b42f287d488b304a40358a1b097a02f450a81230c6a1374513832b0c46071451584c1018636a4024808914460bac17283ab143e0ecc1da8077041a289439b850f0dbe16cc5148dcd14310eae1bb8a2108020db63018a2880ef18d426e8a27018636a40f0808914460bac17283b3076a0834512869b1ab501ae09486210c460cac035849509ba13040e280bd00ee0db41ba849d06420d5419d8a1f142a28ac51383c7141e086c50b81230d36120c512850f0aae1cec39285b314521ba450c433b818634b2035c07706da0dc41ba8355018601a46968a1e80d312ec25b849d06420f1c19d804b00d201ac0308a13142a28845128a29141e13241e28a270a1e086c0b785bf145505be09185b3053a11dc355816e867712ec197845d1d0211e41e380bb14420cec08f40bb8186020a03bc0c3011201dc51183551a59022609484b308b101de1b9836f06aa030c5708ae91556022405d8a5f0b7e2be46b38a77053a0bac1e283c715ea08f4523821b00ee245205dc5bf01860ba415f8ec91b7d02262df8af90dd22bdc2d984a706420cbc06180691986109c64d876d09820f1c53b8af5148e048c027821b07560a5c0b786a50d4e1c9433c850f15e63a5c51e80bb01110eae22e8cc9081d06ce2ca8adc817b188c310832b0179067620183aa833715fc54b40c3818606740cd8a86835f188430f84e30bed030e0d981af018629aa2dfc6210c3e06da212c329025212f431181c514fe1ba43018a7c8363188430f8f08818706c40d981af0186285a0dbc4e1084a17da061c1b70b7e030c1b4804f1a6d030e2df86a30e5e1a9464e81b7099206cc0d781890c42187436485d30c66030c31a84bd0652188c094863709362b6457681c50c0e2c12319c70b0ba71af437485d30c662b143048abc8d7b188430e80c307660bac172845d076a103410686bc8d9306dc0d981af02521ba43648329097a1c0a38fc49b153118de38f837b0c6e13da38fc623159e2b8c0e28cfc8e171c2c1bd837515751c2e19a8a888d9306cc37485bf0d4a32740db85d30c66187c55c8ac50c062b1c1628ea68b7f06dc0d981af0d920dec1ba83690dd216fc0a78a89065204a4381c6231516))))) (q (q (q (ReplayFast.packedGroup 6 0xd942818b4082b72cec1b88b4882af1e3c3ca85250efd049e1958329024e2cfc5a383571699049e1958329024e0d8c1b78c28824f0cac1948c2f06ba30e203cc355090e11fc281404d809a0cac194812680a301e40284127824e2cec1af8b3c824f0dac1ac8b44809b0dcc026407980f202ea043c0870a2d01e61eb832900d611cc21a8078824b004c005807e81e30494093865c817739ec05d40c385fa02fe12f82c11a7d02f63408717056502ee3c680470ff50226222846e810f31fc74640838aca0f3203cc329065a175420585c101b23d4203bc61f18e101ae38b80698d02317402dcde31d1a025428c83c080a30ca473583bd0a32013e04a80ea809b0cac194837906ce309a014c37b093a00a46798671009a02fc1bd8078805f127c27b402585f21494230862c8047008c49f84ef125d008e27884f513e500060008023004a2b7c0178635018636c4553828315c618243028ae509aa2b82024c41714c1009602480c3005e36c401282831ba6294402780c3005e0e54042404f82022862024c0c3004a00040178db105062aa2012c0c3005e000401284bd0c6e11742064025818600bc1728da905d60ecc1da820d0c3a187c55b85a90cad000600080c3005e36c417282e90339000618d802315ce00bc03581570c6a00042718b09005e01ac1c5802f0c6a000426c8023018636a418b86bb15c10006011802f0c6a030c6d483170d76000457084d3072e142c29f8dbc8003000401180c3005e36a418b86bb15ca36c4141860315c5000601780230c6a1354012800115c2055c57d4001818600bc012859d0c6a136c27081b302ae2a045818123005e030c6d882830c6a13046d481e1009200bc1c980c300021874499818f010a28b2024cadd160e2bf4191849b0a1e01dc6ed8734804b00bc01180c31b521aec5464023805e030c02483d7004600941cc8e8b010500960178635004a13841eb84db079900ce0da85f115dd009601280330be22aa4019c023005e12f4061845d010e03c2012c023005e00941cd80c300b62bcc2ce8a90804b0f5c01780230066030c0248e9f0105008e02d802f0186008c012804f0112155c2ce8af2809f00bc061804e804b030c017802300b60094027cad50b3a2a2a012c3d7005e1474094802f097a02f40288425005e18d426e819b018636c40348129097a02f4274815b03fa0144141805b09820004027802500f219cc399871f09ed01a6061802f1b6201441418023143a28a4044806914450146543805b0b3d008e0b6834307ae188c01783290c4212f419d8679005e18d4000802300a207f45358d0b0de61bfc1f0405186860f5c2d58a22804702ec50b84e9068600bc31a84e700b6030c6d880010c3e01440ad81b7038a07f403c802303f507f602d80c3018207ee54a8e9714690716337853b0d8506de02d80c314f229ec74b86ef146102ee05d8a6b018600bc6d884e902b6014402d8001004a2a5474b8a350182340c3624025805e12f40618025036e3a5c52b8637155906de01784bd0186008c0fe8637147102ee017863509b6030c6d88a2b14320a0c1b6405b817605b450b83d7006600bc061804900b60f3a0d9c51d005d05b601783d70a3902ee05d851907ae00bc25e80c308ba14741df8a870b0a03c631b840c81770f5c017851d005e18d407884df01760e141cb84c1018636c4000816d0b0212640ad84f70e5e33bc5458d0b14d505b601780bb072e2a420adc06d05d60c1c54340f1805e02ec1c280f0817702ec22540f187ae0f3205dc51907ae00bc31a80c31b5201241948129077e028c0ad80bb09b603c205dc02f018636a428c83d7077e028c0ad82e5080236c417483ad051e1474036863505d605b426a82ad017505b60178049065204a4078c0f11a89056e0178635018636c41a884270546331a05dca91151629ac54b830707f900be01783d702b501a63018609145616fc5104033818600ec6b8402f80d20ea401780330002030c05d8ab915a60c8425184b30366372c3748a5315b2334c373816d15ba168c282416d8982134c26a84d915ae2b6c539850f0b66048c32d40bb82da02ec0348089075206dc37484ed0b7e12ea0dbc089155505b60448069152102ee1e283a880d301a41d48033017605b456b41b380662a920b6c1b309a22b7205dc069075202ec1e2831b160502ee03483a9078a2aba034c3a900d20d1405d802f143205b464e8001066a2a8a0b6c4c30afa143c00080c30e621cec74781fb14dd01a61a280bb098600bc2be850f0932000406180690e621cbc64e86a30e7206dc374833702da286c514833319a628340e28a10866f030c0fdcd5d1b7d05b63748c9d005e126400080c302da18645388a7d0666334c5188a4b038b07ec2e6416d898611640c7804f02da0a5c64e802f00020e2c0d88337158d06de0008a170c6629ac0c786d080d300bc0008069142e18cc7478a6a80d31ba4195802f0002188c094838b090618241c481c50b7e0ab453a8e8f00d206da241ca29160a3a3c1568a7c87171ba427481570b5d0e260ab8b08868b02ec017857d093200cc0008ab9151628745528345193a1cc47478a73055a1b021a2c00101860ccc51d81fb0b0a348456c828119a6294a05dc03301760d1455240bb807601841c580ba80d328841c4806888b30f1c5204345818611740438dad0811) (q (ReplayFast.packedGroup 6 0xa61058a2d00c200045328acd095600d402a8b09156e068c0de8a8115f6133c0148c8b149215fc1e58b028417082c55b4061959a2adc0308afb06ea0b8e516820b9a8e2a7a030cacd02da2bc455b8061145a0dbc0d8cae7030f370454f406189ae2adc22e8061037e35b4697840e82db05b4566805516122adc3038afb030e0dcc6b18a2c830f002c02a8b0902da181c57d84d7156e188c3108187092a1f140d3c1bd153d061e21a845d095e10220b6c05502da135c0c38b0882db0154584816d030f181c57d416d80162adc3118621096212540b68d4f070e0f940df8ae706f228b20b6c4451021015655b85bf09c233745788a6100aa2bec0b68187070d05b65788ab702da061e0df80ff145905b622e8d2f0811015666e8a61156e16fc578800114ca05b451681a9150206342648055030e0ddc1b88ae7159a0f141d983c716062bf4524850f0afa086c39f41878002299455b816d145a06a4540818d093e337453085bf15e218240d88b07052e34a407e86a514b232742038da3159905b666e8a610b7e03fc57840bb801604ac311862106ca0d6457d8acd09b212c424a402d800229941af835915ce2b341da83b3147e00b457e40838806296203cc4790bed01de26d86b880a32adc005818900022994311862108ba2a7c0428a2d0322062c57d8a81025613640d384951a5e12c41dd8dc10811013617382e30515002e005877d00a205b43ca401d88c60e9200cc071018d002e05d80770016020c19583d5017205b4290818706ba11142c9400b817601e400580830bba193c195832d06a2004c1ca838b085e18741aa40138582332a005c0830bba193c1cf804d05fe121c00e80130016006465b820b0496148c32b861d06a2341c5c2834c86a302ec1d683df05661c5438b8c5b0d020f9c1a883bd07c21efa1f3c7e910060f862348e28877b11140cd43ad81760e7c3db88370ffa11a476643a987be0e9618685ca87470904641439f81060cac1ccc3e507990e5e1f383cc871714840c384451cce1e94028880886b709442914307860e1d9a1a6c2c11b8501360268c70819301cc064432986362f7a115c31d0636072a0dac2450a4506ce6f6871682af0e5c5d6412588721a0a026c08306560f3430e861f07ca049402680bb07ae0f8c3ec8819103a11a42e28814824b121c1cc83a3024a0e7411583a51b8e06ca092c3990c3a123423f812507ca151a092c12507320cac19483c1152a06d41948a8906562a4454584a30002020c00984c714c62a5c01a857d191606240c8839f142d04961d180a907320f5c21a861d01760cac194812502ae0d341e08ad515822bcc04a835b07510d36246847f0b42151a0abc3e3073104961d1839901520f5c21a861d01760ca428c83c1012a04941f4834d02ad049609283290a320f0404a83a3073202a41eb843501760cac1c583a9869a1e121d2c2e50c3e121c23f832b0b460e742d3844b0a12148c08e852a8747020c739439b8cca18b21ccc0831d0d0e4e1758392836f13945d74083810602ea0d9c1b703650e5e5df818d17bd0e163ba83078dc60aca0fdc2fd060d066e0fd85668107020c1c2832903360eec2c6858f17e9066e1f2838481070ca41eb83bb07ae0e140cd85190a7e0e5c1c280830a921efc3dd879b08d2118417c85690c5a1e7c3ae830d1c3d0e5e1c2858b0a7e0f5c0cd8051070a020c41d87e508d20f5c1958329072e20641d284350d061e521cbc3db0f290e1603b848d090e15e403cc0790709088e111847284eb09d438b43958cda17942f3882887270004104407980f231c21aac329065a0fe46be840e836b0d54092838a80f301e418d831d150d01e630e81b507c601e20dac32b15ba0ca41aa81b48717174c2f74187830e20ea1c4c00105d60b941208208870b0cac3ad436d848233e21aec79f00a21fba1a8c79f0ace1fa2041c3e501050d16280807e867732642b341278582049a19bc0df020d020e1958082866b0f042d083bc817702ec3d94333862e2c6212cc25904e102ee05d816d10650c1e160831e844b0bf411242b7860a0a3a141ceb71b41089612f82c1051d07f612f82c1056d07ee64c8472838b13c410f41b798e217541948acd0002299401a84a706562b74172861f05d2121c00e8013092206dc135828d038a0d542248da30bee1b9c3768b0919de198c266814314c216bc07c82ab07462a040c58a2c838b187403c832b15ba0ca4566801300160d6c33a8db315f506de0e281fb089206dc3f841fb8c3e200c24384910bee1ab43f941c5800229941948acd094e0cac56e861f090e00740098491156e07141aa84491b4617dc3738b0919de133453080f90556342c54041c58c3a06dc2e48818836f0cac56e8329036b004c005807f0ce906ce1968b0708bd067666c846c83370ca472b418780a21efa0b6c61d18e1056e1208c8e80f3206402887a8809b002c1aa801300fe0134194832b02b605b40c38078831f08943b3407986520cac0ad807902d9061e2d1855a82db115c1b3837d06e630aa0adc04d02da063c2d1815b030d063e194832b0ab5056e195832902b60d641b28b40824f0bf4713404d809a049a0a2c0350289061e1958329030d05b623f848706aa05b4194832b09d6140c5a9416d88fe121c1aa832b02da0d641b88503169105b623f848706aa0ca459f832b1676) (ReplayFast.packedGroup 6 0x1f8a030c7c1013e1e5a014c89b0bca221a005c02903aa0bf463d8c6900c60184005416d859609d20b5c461120102ce5d08b8d01f62cca030c2fd00c2018c102829103aa3c3c25a80b9008308e40b58234801731640a980410015018e0148c6b18d2075417e8c73040e054403181bd01663ba20abc5450cad050e06382cf08e10486023888c80c70bf40ea8207005236dc25b8f0f18f606bc66f8063074501860ea802905fa018479e82ec80c307540308c5905fa00a47de40618a8600a463482fd18f600fc005402985fa0ba4000828b05d600a4103856d063e187430f80e102da195a014c2fd05d20004145828d0c460bac310861d0c3e0c7c0908029047208d4030814309720eec2ca865682430bf430e861f063e195c17e82e900020a2c07182fd05d2000414580e105fa0c7c1758157065a163401a8120865b08e42c181a282af0bf4174800104f9048600086230c42018409085910386055c3e0416d80020bac1c982070b1a05b2195c3491d410c6609c851685c70f6c23942af8a323b62156c3eb081d0aae16780c6854f10ec76042018b62187422f83f107a20f3c153820107f618e2153c3d1079e08041dd429d88320e02134c5710ad6015a101c1f704060bb2105c009002201f2100c51109ba015a0dfc5fd046217da005c00b04d106f60058f248377002c6cc41b18016145204dc00b013506be005856e819f002c06741ab80161bf20d4c00b1d5105de0058176834f002c37540b1801602c20d1c00b0e21062e0058f2e830f002c2f9416d801615720b5c00b1cf9050e00582a68243002c70540bb80163612041c00b0a6d01de0058d0c80c3002c68240598016338a02bc00b0929007e005801e80ab195c010405188c211a4177846f059610aa024c46108d20e6a014c03f1a31009e014831d004d00a60148a86806b00045318a3503ca2a52017c5990a8d00b60008a6b14c6062c50b40298636009e028802f004e2bec0148add156e187c22e802d006a01245788367145a06fc74a8533085e10f44fe4049956e009c57d81a7004e2bec55b802915ba00bc01a84b10c3e11746708b09009229842198419127900d6566835706b22b9c0c38af0805b00bc0138afb00522b7455b845d005a135432c8055055e10c401a8060805b00bc0138afb00522b7455b845d005a10bc219803500b201266988a2d06c606c2016cb09009200bc0138afb00522b7455b802d14c2015c5788077037e28b433a80fb010501de55b802915ba009c57d802f00922c24016805715e20ba42f28927057e1364030ce1500b1015e5308b0905d20d9c05d8a2d15020afc0df829d124d00b6017802715f600a456e8ab7176e2a042f28cd50d4a1a7402b802d15e1015e017802715f600a456e8ab700ae0166693867480af000402b8a648093009c57d841300aa012458440578802100c583857514b10156310861f09aa17da024c02915ba104c20a844b15e100be0138afb156e187c017841300922a040d581af0d5a24d2024cab7004e2bec0d3800b004e2bec0248b0309a600bc209802915ba000453286230c42187c3e28935092a125c2588acd1d461a9466a82970bda18045844049804e2bec0148add0a9200d454f80570eb100d60138afb034e2ada017c02715f600a456e8ab7005e012458184cb00aa1bdc3558035150201640b58a9f037a015e109861f0756169c1e6403588ba00d202ac319068e2a0402b8bb714c10126005802f004e2bec0148add156e000453286230c42117426981a70f8a125424b84b1159a3a8c3788319150200d65db82ad086500be0138afb156e069c4964027806a2bc40308ab700022994013818d03222a040d48a2c804f00a456e803515e20d9455b861f055a2a0435c8479004e17ec14b82af009219aa013c02915ba0154581803515e20d940008a65153e131c55b845d082610c418c81bb005e009c516405580522b7401a8af10c42187c22e805515021cf401a806115e1015602a80618c0e2c2202ac00114ca06341b28076806b00d41058a2c806b2adc02a82ad150200d40148add098e0004532802706d21ae423c84db160600bc6dd8e7e805f000453286230c3a1bc437a869d0e661c4c01781e10af615f42a38afc80ab00d40148add156e1174584820b145a0da402a8a610866106438e892d00c22a0202ac02915ba082c5168369000229940138b09006a131c24f84e90646048430e861f00aa2a0431f802f0b5e050c2bd829702da33543358afd0d4a1aac2f185df0d3a11dc4fb851f0e25050e0148add06d200045328027098e127c30f81a30402179c0a18e7f19e233b2100c66b0bc627620a1c1e109d216bc1b4800114ca009c263849f0646048430e85e70bc239fc37886f50d3a1c9439981430a3e00bc1358afd0af610420d1c61d0c3e27dc2f289d682db000453286230c3a1d5c0f0840119222b3202ac02915ba2adc30f82ab00aa01860d18a9e80ab0da449a85e5124900d655b800114ca0644171402980a22adc0b68af1005200d457d84d71a56100c70a8a6114b206fc07d8a2c806b05b4578802900aa2c24200859a805305b4578805516122adc1058a2d0052061c57d80351b02298201ac0fb14b210142cd4029953e2b9c0308ee1147e00a40008a65159a12ac01a80551612188c30e83bb0402371457d84c51916180c2bd8757160d))) (q (q (ReplayFast.packedGroup 6 0x203a167c19904d2118c19383250c2a043436e861f08ce0b3a144c19908ce0f641b2427580120d2430e8cc5051209a40cc8463021a0c9c19281e5104e11bc36e8ecd0e2a1c5c16c82d105ba20043658681022e175c62780d904e90d7e0cc8445051220e430f819906be119c662882286bf09a40cc846308de0c9c192810d0dba1c6c37c832106461e4c0af881706720e0418d8aa0869311140cc4289833211a41348463064e0c9430b810d088a1b720f2c19908ce11a441341998f16079413480470ff2037c1798465106218741af88350646331440f8289087e201c0cc870705a61a0401a87de83cb0c94193835f106a185c134810d03ca116c3478269008e0e1a0f2c35f106a09a4235881f07de011c3fc8e0501be1a4c345810b102611241a48d231c26177407380f7100e0c2c0f2439396fe05da1afc35f001220c216bc64f07de0b5c08f438b867e0d040d383750252041432743879c0a1fe21afc3870b920d7a1c3c2691e9609a42328e0506bd09a613487b086cb0f7c1b2878686d30d2c02b4269888a09a21b2c32106460f7c3c18cc506720d2455c41ef998a0f9431080271db6015c224833903dd0b5e1e58432856f17d47004269856e1eac3d8826908c22ad43dc42698ef61ec41b284690c2e0adc190832706460c9436e846f05ae1c5438d845518b61be42a4815f0f4e0da43ce8e290f6a09a41cb436984d202e41ea43658f7a0d9466b87b486cb1dec15b87b106420c8c1ef84730e361be40af87a706ca047c13483690c9a0f2461e4369863a0c6c5ec4365856e1eac3bd87b106420c8c38d86f902be1e9c38c868b01ce0d9418d831d0212041c224806d01b205921b2c64b085210b462042c9992a1c6423942b78f620da407380ed0f460adc3dc846108ce0c9c191846f036e1c543d0870506ca0d3215bc2b700121ef215bc323056e066464a8719059106de23081b70dc90dd61ba845e87030c84193832515962b2436e436986d21ec21bac3f301610da6191832708ce107464a871908de0b2623087b904321ed4164877a86cf039c094428988d60c2c2f680ed0512095c36943658bba04d21afc7f9008e1e2a15bc35f05ae0ada1b1c4ef0c150d7e30b832706460c9423585e30e110cf62eb8c76859f33143c342b7864e0c8c23585e3189a3862027ced90a32013c6734289864e0c8c2f6842284eb0894405426986921eaa11bc2fd1a0d07d60fa8266811f023c0bb8204840f011c44c4205854604a2100c25f056d07967028f9918c50666227844d0bc6106a0b7c2fb0a9d0196032874a80a713c40388e170b0e04240638199032e184c308850f0a9a014c254816e837709147658e5502e20b9c2ee8563046d06c633486af0cfe13c40388e651c2e07940cc41af8a7e056a090c121137506ae1ef84f88013002416741a9801208020d3c00904d1068e0048cf4830f00241444177801206ea097c0090361026e004809a819f0024067412d801206aa095c009035104a60048176817700240d340b1801202c2041c009034501f6004818680b3002405d40578012020a00fc00900b1005e00480568023007c004c0170312081c094812b035e0024008807d0f8e122424085091d0a3b6c13a402f8a323d9200bc1af040a005c095812d025e04a417f833d005e081c18d81410386166432b4207835e2a7c1034205825206bc00b82ff025a082428c82050f9e0d7c04a80eb0f2d0d7e0d7812d0252359400b41818b4a06020c6cc1b179e06345dd435d88d20d521acc53f06af3b5c6f143119bc6044474641af862e0c7418881ae86ab0f7c2e243518bc638640a4c43f029101d6279807507050d1e0e4803b03850d16662874c800f001c00280f8865b0e74225420b8416159a175cb8f01f62cd2137c46b0841080e0008202806309bc01842e585ca0e4a0b3c5351dc5048e091816683430c240d042678002099a0c5c2eb03150b3e18082ce862b0fbc187c44917010b3e3288e1c85930f7c15941418c3a050213ac48909021412103c207002d09ce2348cda8473006c02342058c3a0812105c6810e2e0a9a0dbcc970b2d02ae2228e6680c710fc2f3860e80c31114230846e806b027c0894033804e3312017c61f18f500b617c852507b2153a00bc061005a009c240861d091e002400b80a7006a3d042a3402d805a120424980610c3a176c0318a98805b00cc03082e50c3a123c240812f025200b4163831f051a0a2c01785c101b206dc01a87e31ea21e62016c06105ca1874055802d04e902ae03080ab00c200b6095820b005902ae160827280670184172861d047202ac13a82c1006509d63e7812f02520a3414585c101b23d443cb40ab858e02aa019c61f0fa60b942448493025e04a42fc87c30bca09cc57c828d0516101401942738f86124c30f84890bf21f4c2f282c8847304ac0948a9114c606345354061840a0184096812f061e0bb2030cc7b00c20bf424084930bb6018c18a8c2280c331ec18a8061036e2dac09481e5176906de0048017014d018663d806105fa1de43c8878108ca35cc746406198f6123c24082390a8e0f9411c8009002e029c13a830f16be09cc095812900c206dc0608b2484eb0c3c105848f0902151c0048011068a02aa11cc3151805081e096812f05fe0bb2102c30118f506f62f68c62835f2adc63d410b80e6042a031c7d70b92) (ReplayFast.packedGroup 6 0x170c28c851b041e089423b805d0cc600c2057c46108d202bc1ef83db088a23d44f7846f03ea1c5a057c15f08d211840cb811505fe04bc23887170e361c6433f86af0cd21a2c33384451cce01841d280531326246412581fa80c323d405f89dc805f118401788f9088a018423983d707b6013c4f840619cf6272417d87170e361a0462e86af1da6378c3168977012a1464127824d015e3c0c49e813113e201c47ac402f88d208241eb83db050600bc066853f06ae1a0438b8060819b1184168821a805f1184084802f133a14fc76d402f849e111429f830d05f611a4230846f08aa00bc38b85490d0203346f18147012a0aa41e1410988d2231c222859308de177438c868b02110a0e144846905060b3e222868285070bec222828312d10a2645b88e9088a0be4141c2af00910826234846108e21c5c3408c5d04120c4410d420988c211a4238871718ba1a041048283118e145c39184451cce03642e0822513250a0e0f0846108d211c438c868b0e2e3174340871518b615ec30a830d06c219042a985dd021204346f185170e463a3404b80db094216cc29487350db20fb422d4109849e111473388df069a07ec073801b00da0422104c4690412231c27c894c8413118423484710e2e3174340831108c211a4238871518b60c3432085dd06c2152438b8c5d116e1114733852d11be180c160834d07ca0f346088d2b181d04be230820911f2272419d812e841311a423887170d020a0c1d28208850727142b388f48413231c2b38988822b04541ef8972832f0a0c23488f91da2280202ec3e1127a27840b1805c825f1184238847308d2110c14489f0822b25dc4a683a512e5031e04482090c3e335c4ff83df018e04544e383bd11ed04561ef82b30e3619a438b8681022a25d473188f6822b0754120800b1dea0b1c16e40c78112082466b89ff07be0acc38d86690cfe1c5c3408445134623dc23183bd1cc6271c4ba82fd059e0c7418d8115127601c427881971ec6031a08ac147022a1ca40e18bdd065a2f6a08ac14704be3d9c6d0828b01b2045404a80af0a8616e409742cf8c9a15242c384f1127609d6163824b05c108260448a03059e27fc16c89a313fe0f7c501846904ea23dc17f81d50482118c23887170e361a043348567138e002c13382c704120b766eb893a85b30f7c18685cb08c623da167cf1d140611a447b82cf1d9a271a167c9a311ee118c18684451cce164c22a89df0bba15241a6811d1cc10a0e1aa88f509f23abc1eb83db0a323b644f7427591ee27fc0d5897484371b9446a41a382fe1c5a0cbc2b309e21c6c3578196830f065c10d8c7482cf118405b412797962e6c28284af096212cc5e68bc9175617240a240898112049c447846900122252093c849112602244478469112a335c448812710c21c04292876701d61b8c04a82b307ae0f6413a4127911e049c044888f08d2225473d887b088a066432785dd02ce39142e081a31e16061c18e831b079a07fe5ee81a787c6112a0d1c2ff04620b0403e81531e59066630f85cf19ae069c2a1833f02a617641dd84bf07c6142c18e831b0505049e0448469112a187c325864d09b615ac73d887b05fe173c0df81a30bfa0b9c2a1833f03f607fc1e040898112223a069c0d3033100be2308049005e115205bc6650dc9022609380b70ca20222134c0d304820db40ca819980ce03e2044c12703322184424808905e60cf443d419990920bdc044c895024e031442480890e2a1c5c62d86811be6045c44285670332175c43d41e58a7a187463b83e51cb9049e424889304d222440f2812683eb1a0462e8de31d1a025428c8edc824f049c0fa8861196a21b4424889304d2224430f80c502de11c428c87170d02317428b8de30e461a4406c80950b8221ec76e8225041e0f0444588850e52215c2858331088213bc0b18bd284d309a4093c0b7024e195a0fac893109207d419282698ca602da0fac89310920c94093c895112621241678c5b04d237cc19040b7864e02dc10b8892816f0b7444a82d91092049c44880b703cb0f5c1ec81e483b31a0462e8de3150a3a3205bc12711220c9c16e88950c9a152406284710e3619a405b824b0b0e13c442b40b79092031423887170d02378c04a816f0a320c9c17f82dd112a193432584db0c3e033410681d9016e21ec0a981a2824f084c19382ff05ba225406288490a7e093c05b8e2710f6049c1638445110a1ca442b846f02c61c5c5ea80cd089607d47814323888a115216ec32311220b744368327018a212417f824102fe1c5c04442dd90920f843b78c5b18ba3a3428c82dc864f2184193889310921c3c766887a864f212419283271d722252193c84906460c9644885250b8a03ac1eb83d9012a09d2191c849059e316c1348df506431c5c442868118ba145c39185c1033102de42480c50ace1a0438b847108de0f5c02780b685bb118434787151bc611c404a83d7077d0b66653886c85a31d9c3718088859f1a3c3ae831084eb339c445426988ca11a4237847108820f5c0f2c04f1115066606c80df044a21ea0afc349033209a42318327064a09d41af8615021a1b740af81e5198a009c144c3e3009d057e13a835f033209a42318327064a185408686dd08ce0bec1908323059e335c7238821051211cc38b871b0d02317437c8de30c5a057c04a85191dba)) (q (ReplayFast.packedGroup 6 0xc0c69f804d028e247201bc5e305dd006e1828f7504f61d0400d812d006e3462168c597005d096622182e28323095c18482588307060c0c6c18d05a20dca0c6c36b06ee0de45a041838a962d3202fcbbb183606340c8818300be2ce21c6c0071a3d0e2e00280e480071b6c0014383860a3dda083c0df020e0e0c05f4387868205da1c2c4f106a10e0e1bf8686818f10f406341a18aa2068449b438184aa3baa0d0c7730d7e1dc436781a086e730c46218373169d02fe05f8e0486ff113c6324361887611a418585ed03be113c17742478bae091a0efcdf901da0d82066c617061a164c37085e90bd6033209cc24b0a4502fe06f813881330bfc05f4031806202640ef810f023d0186076806086fb03b42f3806082a30bfc0a883718582365216dc2ff02a20b0467442ab8c8a0702037cc5d0d0201ba0a8c1470c3e0c0c68381d704be3d9c0a9815100fa05dc32782ab023d087e38c86670e3619a42788c751e72087a12ec1db1a0d033612e80cc84e30b6c138436581da3b3a1b0c5ed1c550d7e05c826984d23b22100c11701b2175c10043578b8238946d080d91ec2228a0a1c0a9028507162f181c4869b315470c43498b82018a196c43f0657178c2c9432798ba0092192cc9700490c8e06c85d7044906ce0d9847283770b140dd4321858e324a0cec469033a18f20c7c3df031e0092143c551064505562ec80e302a901d61ee8074837f0a1c0df41bd861606f218ac625005d0176019805c80170904005431185ca3bd20dec0ed0379085e0398216846702342fa823285af03dc2fa82d6861f00ec01c804d0f990c1e18a811d06550af643580ab10e900ce183832b006508ce11982bc82af14fc0ab417b82f60db2183c3ef023a0c3c01942e1919a1b944604277871a0e3c13b42dd839207042598cba85b30f8c10d8ed881f703ec5d342d186fa0dc459e42bf89aa16da139c3df04e505060ea814080ef01dc0518010855f187c0ea82ec85571d4c12dc25f057d086e2a18535002d01de03b8010842f0aac23941bf80023ef203bc077012506862f281a0834b37cc2f28dfc80bb007410b802e803b022402e801d12e223cc04f8047034a270a08ac5dd0aed0176044802f0ca2195400e81bf0436118c02e897312ee045422283df074a0acc23487150e361c6462d867f0d5e19a4345866700a6242c0b8831d0636096a02ec0bd07be0174500421b837e22dc47c88f5043611a41ef82b30e2a1c6c62d81b1115205c412282c504b706ec09d811d0bba158c11d41bf837e118c12d8e5f017a1a3c1ef8c5b140237cc4ee425b92c602ac4bb40bd88c602f472f41bf91ea0f7c0df421b91f223d446381dd87c20f7c1c2401d863a0c6c00e800b005e0c040ea861d05da07740cb85bd027635e42aa41dd94da31da0dfc8df11f20e146f9401d805e0b4c017831b063a19543288c770b820cf40df801d13f2270c4cf89fd13b60bcc33d81dd04b50076044802f0ca2195418e831b037e0cf4157821b07be0072157c5fb17cd007610d83bd003906fe2fd81bf17cd0aa618e862e81f703ec5ca42a19dbe0212068c01501a23742144c34b0b69034e0698234825b16e4096428380e62ca200ec9891392007446a421b940217944ee410989420422104c47d091504260848d5a8247048c15041f58c3e117c1f985cf071506fe1bf88f883330f6c27c41978c423332084c7370211057e03e864a80a7057c029412382be048a001c15f000504be0af86608213057c36f40cd82be1bea063c4ef0c21030e0398fba817f093c713409180e63672030c30918c500be01789fb011223cc23280471cd2270a017c02f050a00bc063808900c2195c04882ff03aa090405c8ec904d22a7c1764091832e11844b988b712ee11141ef82b31cf6399c38b89590186258a030cf1d005d017623482ce805f031c017808919ae017403080cd0122111473d82b30e2e1c6c3408c5d0df2378c74680950a323b741e089b9065e02be03984ef0705024673d89c480c3118447a821b07be0c1a02eccd701120174066806113420acc76884450e2e1c6c4a6868118ba1be46f185170e463a3404a80d90b82146476e83c1041e267419780751231018604480cd0c3e024405785490c9e177422284730e2e1c643408c5d0cce378c28b87231d1a025406c85c10a3208941078729017e0182066c3d707be0f6c02789ee815f0224048861f088a11cc38b871b0d0231743348de30a2e1c8c746809501b2170428c8225041e1ca4030858718ea13bc76e892c80c3317474685190d02378c04a808905fa018449c845f078207d40b1807107ea02145914091888a02bc23980910e2e1c642a4868118ba199c3278ed31d1a17744b980bf8afa087a057c3d707be0f6c4b989ef055e3aba048c4730e2e1c6c3408c5d0cd23b4c6f18e8d12e6025428c85871dba13bc4b4405d91ea11141ef82b30e2e1c6c38c8c5d0cd2199c01288b700ba177404880af0b8202fc0e288a8817f0bf4163814704963cb411880311736345a057c60b0afa189a048c2fd0446161c63a851909de22a447482c7028e092c75b83e31b420a2c2028bf080bb192c0cc864e80633c3c0df402f818e0224017865702be11840cb8115015e20944d288f914020f7c159812f0e2a1c5c38d8c5b0d02317435786691bc6145c3918e8d0122025406c85c10b8e) (ReplayFast.packedGroup 6 0x10c4b089d511ba3abc28c807680871114186846900561184237871518b63864018c1ef005d00ae46d868312bd000e2338027006216ec21b84730e2a1c5c62d8681008600ac1f087ff13aa237430a84610a2e05bc28d810d0b7611cc38a8c5b00861c6c33f845f07d6016c04680dd01b6025c05680030db900ae4e988d900562742046c5bb0191016e22185bb08e61c5462d8217008500c614d80308087220c1f0887e8063270443c83a91379006e0e183470085004e009801b0062187c004808100ba03142cb871718ba1a0438a87050876119c30f845f03ea0fac046805b00ea2222046c075108900c6009801b0c3e00c404080b300ba00cc39480090876119c66b82fd0c3e0a9c38a870508be0fac03a89e907be087c49582c7028e092c04640b399ae002402e843b08ce00cc48083df0166087c45682c7049602ea018c4610036004c02e843b08ce11bc38b868118ba026c009801b0c3e00c4040c1510a1a0b6a018c05d08ce118421d846f0e2a1c1466b80330c3e00c418d831d08be0fac04083df017502360e082ab061e0812040c8e300eb03b42f3841e80631934325857104b5004e00d803100ea031418e831b0ca20bf430f808d10ca213c22282f71c8e00bc23385970e2a1c5c3828681009613ec08b8889012a036400980f11dbe0202046c0c519ae391c01785970e2e1a0462e808d0137378c746808f812a146413d408d907e0094426407580620c7418d801b0ca2335c17e861f00ea097c0468237005e119c21d8013011e07d4078809b054e1a0c4bf83df043e2fc45f5890f07c605140bc80a1068a25b45d88503033e11ea04dc0b301361c6a078cd7d07f2089204dc8bd12020f7c0d88bf1115a0f8c477807309de2ca40d68bf6811f097c66b84610b2e1c5c62e8d3f09fe07d404788bb07be087c45080a1013601f415a8513040a15b41e040bb83fe2f6a047c25f05f214b431685c10a322dfc04783c0810336540408164802707f4009811d0c8e041203ac65119ae187c723802f08ce10ec03a845f07d602ec15386830e2a259c382804a817710ec23388e5016603b42f38c650e2901d621d846719ae187c23085970e2a1c5c382868118ba07d402d804b00e900c600d82fd0c3e1934325856b01760b0401840bb803619342b5864b19ae0bf430f831f04a602ec018ccc5006102ee17e825f017602860a7827c80eb22d40c788e28063136c018404b8bce03b420f83eb08bd00de21c803680570c3423182ef08aa17a42f585530055006e00d80a1060a187410c80f110a2240c22283df05661c6c33485d7032616c427f80750a3214c400b81b104461624457854909de0b1c02588f081e3028410c830d01e20314143884c81e3111410c803308d20c1430e845f07d6175c0c9870f07e6146400e82731f720d843b888e30bc6325412f82c1083e2dfc1b340b181623982050c0a101e207bc01781098876178c7dc85930ee2113c64a813506860f94095839881e3028432b80f108d200cc13a802f08763ee43b887750cce1b8c059884d038a20f2078c0f101a902ce059847281e311a421d8fb90ede1dd462e86e308e602cc066c84d109e009441f40b387be05ac23740a1814202cc066846701ab00cc01740cd819a2144482823908c20f94095806d02863982059c0a1006602cc066c3d710a20f6c27f812b11e20e641b48ed8816700bc21d83e502562b9c6238bf51cc20e641fc844b071e0c5c08e80b28143240c428890501420f7c23382b300ba1c5c19388be8143195c4818851120a0f7c15983550e3622fc33f86af0cd209d40c388ae811710ec6f180951e06112c5ff407787ca04ac762402b88d21a0c234846308de1c5c62e84550c2e043417d80490c5603c4084401b803600cc0f28033024a118c01585d703261c3c28c801d1d821c5c38d86810d6619a403a82f7039e045c06c81e902620c6c148407589fe0c142d881930a62005c28c85d718ee18744c0886707be088c2c4854909e213bc488896f058e012e14a83e306ea0f4a015c463006604940178ec10e2e1a0462e87190d16033415b871b0df219fc233810d0586185417d8de30a2e18ac31680950056036406d85c10a32146c76f83c1004e0cbc1a0833108be0dd406a83eb0dba022c36c83b10cee0284171820f00ee012c097881b00ea1f42171c7e712de04bc05680c28587118c76087170d02317438c868b019a0adc38d86690d5e19fc44f898307be195c13a8947030f006403884f1030d0ade44e898114160bec6f185170c5618b404a80d90b821464112820f13d60d944a240cd819a398c012889c824b0494387843b0039079623182b70e1e0cb400e4125887600ba00dc01b08c607bc092802f056e0794088c2fb08763b0438b868118ba04446f141e5930614fc127806587ca04ac76d8e61073201942d6401b83ca006a092c1e1003600bc16180cd05ee118c21d8ec10e2e1a0462e84fb0223044431640cd88ce049444f40cb88760c3430b81cf05ee118c0868ec108aa164c02487150e2e1c842a985ed0a4e1b5c34080f1019a032c08b42c383c2006c15bc02f0876118c19542a3935e37e44cb40d58546038406a840c8257158427f812b00ae0cfc1dd425b89fe17f20ebc0ef0545023675f808d056e17d407b825b05861d4a049c1d7012509ee0fa83c0825b3634141404d85ce)))) (q (q (ReplayFast.packedGroup 6 0x34a066c00901aa000c0db80d501e2000c66b820b08762404466806908e61c6c38c86f90d16199c06588ef019a03e627f83e305120b62066c06908e61c5c35988bd05e20332078c0f10c3e000c0db8cc5005d03c600180d501a7082c42740cf836e00ba066cedf1df2025471a40cb80e604f4277829d018d03260e78e1a817b089c6af40bb8d261a2c7b040b584aa052a059c8cf03d6230a058cef911e102b61f2812a80eb10fc03a40a788d6077a050c4350319026e001898a8127028c049408d8612048a035c3d700d611c2045c9bd06aa26fa016c88110fe00b443c40318062210a040c27103cd01f628c8ef880ef234c43c8e6312ad01be164841e80d324041ef884e80cf0f7c48140518112242c34188a8809b0bdc09f84fa8097033c1148f0e808303ec59c4007800e09ac78e8002800f09ac00180b9009a09ac001804b04d6000c764800704be0134020805104d6000c17e8241062e10ec0338b2103e606fc11b828d080a2bc2033c25f10561c3c3428177068205542a383c0800f0144209810f000e0134020826b0006090418b80a70876306476f844a808309ac0018041009a012a020c26b000602e4026826b0006329c1358003009a0bf418f806703aa0c442a18f0f0081019e033804d05fa09ac00181fb00a23b24233841304d6000c0f8810f000e01dc0538bd7088a0314237871718ba033403488890156227a034c06f1b5201a2033c70f009b09ac0018ec9023a09ac0018ec9009a0b1c1358003048a0bf4028841300fa01dc14280a10cae17ec30e85d705da0a3c25280e116e2062c07c806702ea0b740b9407d848a0b1c17e825f0aee05c46f2823b03b634d41c9406782ea13f40e4404d8636047c135800300160bf4026825f048e195c1188169063a09fc327404d80a2104c135800300160bf413080f900ce0c74005823505ce091c026407785ce034a02dcde309f62192028c033005e0074387404d850a195a025c2fd0641004e17e8012806f2f6c18e8c12804b025476f4013858e09447134003804a000c009898d006e2644234886907be111415987150e361c6462d867f0d5e19a434586671be6014c4c289130096263c32b85c512920bfc09c404b8006004c4348025131a0f7c15987190cce1c5c340871518b6111401b899108d223042318683129201742a28c771c32178c2e082cb06c604647788986806f000c0098869004a2634004898f08c20f7c15987170d02317404d82e08057233c46588b106ba2332009c003004a00dc17e8033088a004c02e802b1082031415382bd0e2e097c1608d3f067a21ca015c44500961c64333868b0e3619a4357867f0e2a316c38b805d05fa0cf432b82750056013412f82c11a7e26c44d6891d07be014a026c2a307be01341b08053122901364cd8365123d00ae02e802b1199004e009803305fa21740448841018a0a9c17b82bd0e2e097c16086811a7e045c1918872802700cc17e804b0e2a1c5c62d86810d6601342318e6312a6004c4a6825f0582386469f82cb04022542026c8cf116201344638df3119a3864461870f03260b54165825f05820e0a025c47307be232c15389a0806f0024019802f08ce10ec01b805108c2165c38a87170e0a1a0462e809b0c3e012c04088c280a310ec23380090c3e233415387150e0a012c0408998806f00bc01b887110e6217406283250b2d00de017843b006e118402d804d9196063c4584037935a254403b88cc804b335c00180250432263c23088c103de04444c44025843200cc0178467004a21cc4d8843b06c2266416088cd08c60a9c34180370e2e1c644a882cb0d021a2c29f824f0232045c172809501b208dc781824d009a112c04282eb1d9d00962308219006600bc2cb87170d02009429f824f00560d4c18d808a805711842cb87190d1610ec17e8841119e0d842f188c300a2097c1608356804b11842cb871718ba1a0421d8467004a145c39180d90b82089415e86830025009623085970e2e317438a8c5b05fa22c4467852d06c21c342e088c30a92097c16081d716fe02c2009c9530156252a001c0130006009401580c5108602d4440805d00b7165c38b868118ba026a015c0250026000c02e8033087602d4015871b0cd2023402d89d107be087c491824b012e02b428c85430a6a088c2c4854909de193c4df807d07c62fc41e6831b04ed02b62428ef90896363414189be80b7017405a802b0e2e3174340809b08c2017405a802b0e2e317438a86cb087600cc46c83df043e229412580ad0a3218b416582cd189e016c05d40ad890a3be4225812d11a5025e5ff81a717e9016e16288d08057165c153846111b5009600180130056217c06280091102335c43f80250ece1b8c01982d08057004c0018009011a00cc01784670876016c015408d99ae000a018c03111b5016e23384610b2e1c5c3408c5d013600c6459835511b1000e009803100ba000c44180c50659000e02e808d00b6274c1ef82b30e32199c0018c770b82018c16989b680070acc38b868111ba27546f180951dbe000a02dc30d03ba016c46c408d80ba042446e8219054e275438b83e503b1016e23180368063004c018805b1106274c4b088dd00ef0f7c05e405b861a016c062828710fd016e23481dd12ba0b3c46c4043861a0a1a018c0130432010c441885f1086220406580308087) (q (ReplayFast.packedGroup 6 0xc01440238006008a07ac00301e900860018020827f000c650413b8006221a09cc00310dd04d6001894e825f000c4d4412d8006225a095c0031409049600188fc8247000c4704119800626ca08bc00313c9045600189708223000c4794109800627e207dc00313f503de00189fc81d7000c4ad40d5800621f2069c0031385033e00189ca819b000c4e640cb8006273a062c00310c502de001897a816b000c49040b38006246a058c003121902be0018940815b000c45c40ab800623fa052c00311d5028600188d6812f000c42540938006250a048c0031155022e001893e80ef000c42c4075800624ba037c003113101ae00188c880d3000c4d34067800623ea02ec00313c5015e00189f480a7000c503405180062822027c00311350126001897c808f000c4f940438006223201bc003137500c60c180a100620dcc1b78c3480630dec29c402d8bfe18aa00dc003040d00660018046800f0e44001c00700063c7400d80430c4a013c2348019005a00c4024895d033200dc04540498062013c00c8043005a11a4230801b07be11c40b787170e36146434086f91bc602541e0832f067201dc22180ae806300640248042805b006402784690086189400d887f0092217c292802d004a03aa00cc04f08d2010c23086250036000c42188d900620f7c02e847108760d8438d88d10cfe0062027c0430036033444188dd13a63b444b0804980ba10ec04b40438036000c028805708d2010c4e888810356257c02e803306c20122021c44500a2015c180806700d201ac23484630036000c109868308de013c4ae87150e361c641ef80ab18b619fc35786690d16199c4aa805301ee010a035c469088a01ba034c30100ae11a402884630006017412085450876178c63c846f05de02540b640678602015c234805108c6006c00180ab088a21dc041809303f2013a02bc05108c6006c00180cd1106274c4ea844507be11cc0d9871912c2199c0418091136d014600d88db088a006c180884311b20f7c06688dd08d2000c10984730e2a1c6c38c8c5b0cfe1abc334868b0cce37cc468807500a6229412281bb02e2047411d83a100a10066033836d074602a42a48019033a0454452404f81121a0c4ac404981720d7c1b6814100ce26d201bc463067201ac027401b888a012423480570092006c01b846902ce213c4728361005e37cc0d287750b821b8c799825911dd012600d804908c6000c5b380be806f006c0348036812f000c02e824105fe068c76040698006082c0fc802e806f00dc230801b009211a405b40378036029401b802f03f2000a01bc8bd019a213c0018413006e03ec32b806908e61c6c04b81b1048a22b2052c00301470854033c1d505fe065c0be821b00cd0126066885100922412033c38900cd01260db8e510ece1b8c084401b803611a40248057014a028c10c80ad08a21c54239825907be23b418388f4815b00cc46f40a5818a0d3a024c01b08d2015c10c80490602006c0018075014602940fc88f4814b000c10983df08e61c6c38c867f0d5e19a4345866700a60146234800303f2000c00e81b500a1028e180809388d201be2f1861d00063b2405c80e70352117c1eb83eb00dd01d604180028093006c001802b08d2031423787150e0a316c001870d0a923b2405c80e707aa0d0c137401b8006006c180819b07ae02e40d4401b819a214410c801b12060124473811908e61c64333868b0e361be438a8705019a119c0658075067223c2048c05d069231da00dc0cd10a2000c180821912060124239871b0e32199c04188bf036222bc12282c502e204ec2ee860f0c221704274801b0c71020e30e854500cf075417f815b05da02940518265010605ec008405788c60cec2374049819a019c428404392aa06ec48340379e3a000a015c1f90111000e015800304320352001c02b07ca00dc001820b0876045c10c88cd015a0bd40248e610a3202c2015c037008611a402b8033005601744d088c703562532015c04308d2033402b80370006082c21d80b311960f7c239871b0cfe02d401588cd05ea153c28c8ef9118a0244061809501520f0408f8093070d02d621d8057006e000c10588cb07be11cc38c86670d161c6c37c80cd01660b4c45881b10196228c08888c480af00dc00181231081010e01b80cd022e00cc4d24037808600dc00180b507ca086427f8033015a00bc7308399041610ec05480b10a32015c1a580cf05ea0122067c8ef07b6085a05ac4450086033c12c8033006e0c342348617000611bc239845308c611841ef890111ea23b430e83011df23b7c7dc85451b2e1dbc45d80b505d9033e019803700061c5438b8c5b0d020f842b38fb911e902c61dd8ef9068202c2021c105008608640698002808700dc23480031d9a00dc0628043109902c60138374806f000c01b86250066033a01bc0cd000600dc10c8905041600cc5014037824a03340018033006e23e450083df077900de066820b0876240c1ef82b30e2a1c6c38c86cb0df219a4345866706fa032c47380b111e214641f18e17006e0b144574125819a000c42881238416041208cc03311f1045e00180cd0416233a088c2c507c600da084c0cd11f2096418388f0820b00cc04440fb9202082c4ff40cd850a033203ac06301d201d42e080d9055903c675f80f719ca0c6c11940d3836e) (ReplayFast.packedGroup 6 0x6c2bd800d009e005409d8df50ede317417d84650c5617043b886670d9e0c2c014802505fa000401f829301120ba46624001858e025c74685190002099c02281db1b523a741e04029809e04e401c87710d9e00a416082c7027601dc0b182a5020900a609c804f00721dc4367876f18ba1a043bb830d0c2e0bf404b810d0056119417d85171a7e18ac06e80db04aa097c2e385c30dc204ec01481d103a60232015c0510035009617e801b012e0364012804f0056011c5c3813900721dbc340851700a30874037404780560094027801501b20bf400d80970caa01bc28b8f5101c6038434785c118b637d409d825f051a06fc01c813903b62c3c00840399f720412015c025009e005406c801b0af6025c160813b005200341858312804b006c2b986530026192c03b80250502360c18b8b1f01c63c12012c01b002601dc761855f0ca615cc17e8099063e060402f81bf1b52363c19a401b8036002404b801b004a01bc01580d9050a00e2022cc6904f2002a01cc61f000a04e401c81e102a204ec3948045028e054c03b8fd109e2058c0938317178901160a8813b05fa00cc044843f0bce39142e08291052608bc18d83170622098c3258f0b00b100e609c82fb05fa03140e787010a4a1d743b187650d96199c35a81e9026200e409d8309017600fe0318381189d00e617e8370805701bc01280970036001404385171ea2149434985c1018a1a2c16d813b01d20412012c09701aa009473d806e804b006c32880f4803700e409c8097003604ec01280d5009e005401f804f0bc600aa01fc033011210fc76480e7020d00e604b801b0276009406a80df05e6013c00a8617000a0434109830d0aa238a43b787710ee6317433386bf0d2201bc30e8301007200cc04485e301ae031c1c283510b82010c03b84e90c720b1401f8047008a01ec0e581c70496058410880c4808f039468f82650d420aec0e685130a0e1974068826d04062ee201fcb910e562e4a01cc097003604ec07a8025809e0054002825f05fa0b040128e290ede1acc01c8d3f00dd00e616082fd04be18740c9870f0bae08dc14681cd03ee031417b8382804b075c16082fd04be04e40208b0f03f6134432b825d00aa004200dc105009e005418585e50c821dc433386cf052e001420985fb00360104209804f0616179414b8143189e0a9403180ed05fa0e141a8825502c2170403b84e9058e07245d28b71051d006e209804f002a0c2c2f286410ee2199c3678297042615440d080770286313c03180ed05fa0b1c60f8ab304aa17045d282ed1b42043c6e7401588d60412006c005001a194c32a8051022e006c06681eb007d0036002800d022e3ae403780050036033412b812505e6037c086805102360c2c00a812f004a0b7c6298113012a027c0d780b6804b001400d80cd00de0054097804102b90056028830b0236095c09282f301be001400a80b7049e0bfc01281cd0072044c34786cb037a00fe01980fa807302dc04a813f041900961798257023601441858015016e043416f819118a604c408980951f0d0056086809f039e14ba006c219000b059c0b5800500ba014c00681eb00660422006c15b019d0016096803300ce05a40108019019e037c002808b001a009400a80191a3e3db2012c00d000a019c0848169004a01cc023806d0116006406780df00420c7408e8b8900420c74022803f04562d5c1ce843f16c5009600680050116019c00ac073008e006406780df0042042400a80250edd0056095865100a611ac7dc81bb00d1003603381090032033c06f802102d20c7401c816f0252003400a807f02061a24012c6810049040e1b381028253019c00c80cf02d2037c01c81770252003c03f865f004b033c1798025022505be0b48021063a2c9201ccb2500722e22002c0670032033c06f807102d200640c48021063a05bc0028b251aa22e220b7c18902d205bc0728d6b164905be0c481691e0a2c420b6c31b004105ae328812b82b604aa0b4c31b02cf0084096415b803204b2095c0cf025639ec03341559d060e8a03cc47d00f1053e127814a8237185c30a8050817f14141d3850a813b10fc04e40bb998a022204ec107089a02fa040c0df0176145a025c0671c7e0282020c0810492052c0aa8081063a010412480f48083046c17e8077013a09040628249025a0c5c02082910b82056c027814f0ca201bc27882f90c521d8c2ec866700963e14306414f829e056e020831705220bf46ca8077049204b418e863b005213c461282bf1835053e653804e8237036404e8b0b010d027612080c5049204b428c852500de0c0404e40b385ee046c0f64041862e09240a58241008237ac720824901660314096852500de0c0431c40b380820904720814e8083092412080410166006409680c500de14940a7c31d183902ce17e8041013b0c7464f40419d260924120831d0e1e38440028299096e000404e80b3023a0102059c209029e062c11e8237030902060598081026902ce18e824f02b502060aa80b30272006404d82f1026601ac04f80df02261a5434986b50d8e02020adc021027105561228251029604e206bc43f01ad053e23c8f1882032c5c5d181011705052e18e8020828b0ba4000828a828704ec06a81eb009d021e00c801b010e025a02ac5d701c60892001c00300a9048600181208053))) (q (q (ReplayFast.packedGroup 6 0x8c22580170bc6305c26a8c14803f009c009800f0002015c00681130d1e1a4c34c8c5b0d161da401a8691016e0c0401680490026000402b800f00a6001400f8f7b08d6039c0dd8134806b0b14014c2ff0496055c18f4027801e0bdc28c8001013e009c34a86b51c6601040068013058a027c0f08d40804f002c0068034802b02bc000800d00e200463ee8b24801b002c06f801a80170004006800f001600142b98006801700341098041003202842bd804d0022049400585c9196a15ec056831b0051002e050800f0016048a008c00f002900360078011001a04942bd804d002b1944003401180d60064050800f0246172400885e700c21b54031401180660052007c0110122000403880330222008400c80a1004e02ac2f1800f015a04cc6c581591b4e01e4597400f806600040078011012200040198111004e02ac002800309e20d44041830d00d5009e01080110122000400c803319ae0444002804d0ca2049402580ad01f2112c285803e804300f418e804c802300cc08882c5004201ac02080b91d9205c42bb8de501e603bc72c823b0bba076c00880ab0a920d1c23584e9029218f2010c2c50042009c0198111087e1944092861f08be0c745ee83f707f22f94112803a804300041628021007a2fa2013c0ab061a00cc088846b007200142a88e290ee21dcc64a86bf008a049421f85e306a2009c0274045800218940014039861a00cc0888655024a004c01d8038808700f40a5403f80a2013c5fb400f8a7e003c032401580020c5400a403d8002003e02c8251001e016c1288091049e02c404f805900aa010c2328041039e01f4059400f80ba01641358219049e0944099803f00e200f40078d51062e286421f8cc5022900f612780ad00b201c402a803d01ce09441358219007e10d402f83170089017e12782511d323d04042405d80aa016417a826b0082093c12883e503722ebc02f805d1d320a8202fc0c100e2024405880c91da501761998b1a80b7037c04840598026015a02ac24f0432094405b80af0082049404f805480af006c050405585ee3c5400d405380660452011c4470045014621e8022809f13bc011400f801e0e2a026c0210001011e0398022808b040417580fd01fe2c42018c0bf00620ebc011402d8caa0d6a015c53f049e00960198064803f10fc19b401b8032007c00d80250486026a012c019003600941868cd70195006e015801f004a0064010801b061a032c32880cd029e00b200dc0190136075402083ff003500ae00f8025003204641858309019632d404d401f803203ac04f802505960b54015800500423b4406683010ca2032c18680070136010401980b91d92065409b80d301ce20ac235843f0bc6007c31c851903da01341bf86b08057335c065830d1e3a026a012c019004a033410c8019004a03340108651000e032c01980d308d6386421f85e30ede1dc43408c950056026c02080b91d9206540738141083e03ac2278e5e805700640108651019600cc0698e190ee619a435f8771192a178c2358007000a15445de8023004f084c328861d07c6117c1f5841f0836039c1a1811f079a02a418d872b1f2a0882012c01905f61194012809b0056032c0228005004200cc0698f7b0ede1a0462e8de30a2e18b404a80d90a323be41e0802706820cc41ba811f06360c746758164808b006402280eb0056032c01980d306b20a7c3474045803200ac0658ed30d1e316c0198e1901a500ae00c8045029e03ac768802a808b335c016c46505f600b43408c5d1bc6023c316402d8032001476880eb0cfa1d0c01980d3087e03e4011844b00e60f7406184ef08ea2ca40548bf70a9232041ea40258032084c020802d03c20bfc0bf876f0d9a0114065861f004a0abc08c8255189e33140694045806632b406985490c8500b600c80eb1da200b2021c0df00460bcc08986930d16042a01fc0ad016203ac04080b680771724050403988d6178c21f8e42806f04cc05740238026008c05280371cf6086402b40238086029409080231cf6015a011c0210ca2001c01182c5004200cc22589ed199d008e03a80850046142c038816d166d00b678e80048057335c002402983c214941584025804a0bfc014806b017203c413482ae805339ec051809a803701040108005016a026c278801b065100960568e7b01d5006e12082ff057235fc25681548027006400040078002004c09180330032046473d800d0af600842fd80070049004e00080130052006c01980f7000e03b404e40298032032c014800d0066006417d84650616034c70c80ed087e00b43b787710632029c2e0868118ba1a2c06c83eb1bc63a3409e80950a320484793840c805317942bd8021006617ec012c31b063a2f9a00dc001002600cc0f58e7b002b0074006857b0041004e00c80a1001700cc05581eb0221000600080d50036025c73d821900dd000600d8025000215cc7618653002604e42ac8077001604ec3948163179e0c5c03b8f010275002e17e825f05821fb40af4001804a0bf400d80290492000412f82c1044a365458787ed1056051412e81d70ba2004400b814d007605f403b822d09aa332a000c029009e005430b802505fa006c2bd8097021a04ec006830b1bea189423282fb0ede1ddc3408c5d0c563a342e0800100160a3c062825500b6078c3704001812e) (ReplayFast.packedGroup 3 0x4009801b1cf60052001c003007a001401240038002000c1698001009a13440018005060218e4000800d00663be42868d7d19a2011c4f683c1017a2c4a002c013001e000400280171c82004410c803d1b16015c73d8037016d00460028001002e004c007801f013e02c4038816d001a004200fc0130002000c180804d0c6214641548e9907721cb41db85b10062328c21a8057001a007417981130d1e1a543498c5b0d6a1a2c7b08093069a02c200bc02b02ae0132008c0430021001616280290002009c007801300ae0bcc00f8095000a15ec73d813e800b012400082c5000a000c298854100663b7c27f8115009e)) (q (ReplayFast.packedGroup 1 0x19445c4838d173203b473d8116800b001c001c00319ae000c00082d7001200340108005058a2e24017861f047d001600080430006003c004804d0636) (ReplayFast.packedGroup 0 0x40018cd70009000e00c8057001a002c0268033003a010c18d8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26430 : (runProg 6 (evenMask 217) (s26430,get4 s26430 0) p26430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h60 h64 h72 h76 h79 h80 h96 h102 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s26430 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4467,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1137,Z5859,Z1137,Z1137⟩,⟨(R u106 Z2176 106),(R (R Z7677 u24 24) u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3051⟩,⟨⟨(R Z190 u72 72),(R Z4836 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1347,(R Z6448 u64 64),Z1347,Z1347⟩,(R u113 Z2510 113),Z3397⟩,⟨⟨(R u12 Z580 12),(R Z5188 u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6696,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,Z2673,Z3691⟩,⟨⟨Z984,Z5505,Z984,Z984⟩,⟨Z1843,(R Z7176 u24 24),Z1843,Z1843⟩,Z2852,(R Z3998 u72 72)⟩⟩,⟨⟨⟨Z35,Z4679,Z35,Z35⟩,⟨(R Z1171 u24 24),Z6004,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2214,(R (R Z7729 u28 28) u64 64),Z2214,Z2214⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z270 u38 38),(R Z5073 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1382 u28 28),(R Z6495 u28 28),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u49 Z2527 49),Z3496⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5347 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6807 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2745,Z3764⟩,⟨⟨Z1019,Z5573,Z1019,Z1019⟩,⟨Z1863,(R Z7345 u28 28),Z1863,Z1863⟩,Z2882,(R Z4139 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4754 u72 72) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1229 96),Z6120,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u60 Z2259 60),(R Z7781 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3234 u64 64)⟩,⟨⟨Z366,(R Z5102 u78 78),Z366,Z366⟩,⟨(R u96 Z1440 96),Z6552,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2575,Z3559⟩,⟨⟨Z906,(R Z5410 u112 112),Z906,Z906⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6842,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u102 Z2777 102),Z3826⟩,⟨⟨Z1036,Z5616,Z1036,Z1036⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z7568 u24 24),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,Z2946,Z4254⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4807 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R Z6292 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2332 45),Z3327⟩,⟨⟨(R u106 Z495 106),(R (R Z5133 u78 78) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1485 93),Z6608,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2615 113),Z3596⟩,⟨⟨Z936,Z5442,Z936,Z936⟩,⟨Z1824,(R Z6974 u24 24),Z1824,Z1824⟩,(R u103 Z2819 103),Z3875⟩,⟨⟨Z1095,Z5697,Z1095,Z1095⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z7638 u24 24) u28 28),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u60 Z3003 60),(R Z4352 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1143,(R Z5868 u112 112),Z1143,Z1143⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z7687 u24 24) u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u1 Z195 1),(R Z4847 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R Z6456 u24 24),Z1353,Z1353⟩,(R u113 Z2514 113),Z3433⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5317,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),(R Z6712 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2678 u124 124),Z3719⟩,⟨⟨Z989,Z5515,Z989,Z989⟩,⟨Z1849,(R (R Z7227 u24 24) u28 28),Z1849,Z1849⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1178,Z6020,Z1178,Z1178⟩,⟨Z2225,Z7734,Z2225,Z2225⟩,(R Z3180 u64 64)⟩,⟨⟨Z300,(R Z5082 u78 78),Z300,Z300⟩,⟨Z1390,(R Z6508 u28 28),Z1390,Z1390⟩,(R u49 Z2531 49),Z3505⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5358 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6822 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2757 u38 38),Z3771⟩,⟨⟨Z1023,(R Z5579 u112 112),Z1023,Z1023⟩,⟨Z1867,(R Z7489 u24 24),Z1867,Z1867⟩,Z2886,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4762 u72 72) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1236 96),(R Z6168 u64 64),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u106 Z2270 106),Z7806,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3259 u95 95)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5110 u78 78) u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6565 u64 64),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u49 Z2579 49),Z3569⟩,⟨⟨Z921,Z5418,Z921,Z921⟩,⟨(R u103 Z1796 103),Z6850,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2787,Z3831⟩,⟨⟨Z1040,Z5642,Z1040,Z1040⟩,⟨(R u103 Z2013 103),(R Z7578 u28 28),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u60 Z2959 60),(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4813 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,(R Z6403 u24 24),Z1304,Z1304⟩,(R u45 Z2385 45),Z3335⟩,⟨⟨(R u12 Z515 12),(R Z5151 u78 78),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1495 93),Z6632,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2628,Z3633⟩,⟨⟨Z954,Z5467,Z954,Z954⟩,⟨Z1828,(R Z6980 u24 24),Z1828,Z1828⟩,(R u103 Z2823 103),Z3879⟩,⟨⟨(R Z1117 u24 24),Z5703,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z2068 102),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3011,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4570 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1147,Z5964,Z1147,Z1147⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7706 u28 28),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4890 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,(R Z6472 u24 24),Z1357,Z1357⟩,(R u113 Z2518 113),Z3452⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5326,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z6753 u28 28),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R u113 Z2708 113),Z3737⟩,⟨⟨Z1005,Z5520,Z1005,Z1005⟩,⟨Z1854,(R Z7244 u28 28),Z1854,Z1854⟩,Z2871,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4703 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,Z6052,Z1190,Z1190⟩,⟨(R Z2237 u111 111),Z7742,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3195⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z5088 u78 78),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1400,(R Z6524 u28 28),Z1400,Z1400⟩,(R u113 Z2551 113),Z3527⟩,⟨⟨Z883,Z5378,Z883,Z883⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z6828 u24 24) u64 64),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u102 Z2768 102),Z3794⟩,⟨⟨Z1027,Z5586,Z1027,Z1027⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z7505 u24 24),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z2892,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4767 u72 72) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1245 96),(R Z6192 u28 28),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u45 Z2300 45),(R Z7832 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u65 Z440 65),(R Z5115 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1472 29),Z6576,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2591 49),Z3577⟩,⟨⟨Z926,Z5429,Z926,Z926⟩,⟨Z1811,Z6861,Z1811,Z1811⟩,Z2796,Z3860⟩,⟨⟨(R u29 Z1056 29),Z5648,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z7610,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,(R u106 Z2982 106),Z4309⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4822 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1328 u28 28),Z6412,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R (R Z2459 u16 16) u64 64),Z3352⟩,⟨⟨(R u79 Z551 79),(R Z5156 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1505 29),(R Z6652 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u60 Z2646 60),Z3644⟩,⟨⟨Z967,(R Z5494 u112 112),Z967,Z967⟩,⟨Z1832,(R Z7095 u24 24),Z1832,Z1832⟩,(R u103 Z2830 103),Z3883⟩,⟨⟨Z1122,Z5778,Z1122,Z1122⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7660 u24 24),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3041,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4584,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,(R Z5988 u28 28),Z1165,Z1165⟩,⟨Z2209,(R (R Z7717 u28 28) u64 64),Z2209,Z2209⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z250,(R (R Z4896 u72 72) u112 112),Z250,Z250⟩,⟨Z1374,(R Z6484 u24 24),Z1374,Z1374⟩,(R u49 Z2523 49),Z3458⟩,⟨⟨(R Z695 u16 16),Z5334,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1650 96),(R Z6794 u24 24),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2734,Z3760⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5530,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1859,(R (R Z7332 u24 24) u28 28),Z1859,Z1859⟩,Z2877,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4731,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u95 95),(R Z6060 u28 28),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u60 Z2248 60),Z7769,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z5097 u78 78) u112 112),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R Z1408 u95 95),Z6536,(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u113 Z2556 113),Z3536⟩,⟨⟨Z900,Z5404,Z900,Z900⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z6838 u28 28) u64 64),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z2773,Z3818⟩,⟨⟨Z1031,Z5611,Z1031,Z1031⟩,⟨(R u102 Z1969 102),(R Z7518 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u113 Z2927 113),(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4794 u72 72) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1266 29),(R Z6232 u64 64),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u45 Z2308 45),Z3317⟩,⟨⟨Z459,(R Z5123 u78 78),Z459,Z459⟩,⟨(R u29 Z1476 29),Z6592,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2605 113),Z3591⟩,⟨⟨Z931,Z5437,Z931,Z931⟩,⟨Z1820,(R Z6947 u24 24),Z1820,Z1820⟩,Z2815,Z3866⟩,⟨⟨(R u93 Z1077 93),Z5671,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2047,(R (R Z7634 u24 24) u28 28),Z2047,Z2047⟩,(R u106 Z2992 106),Z4332⟩⟩,⟨⟨⟨Z164,(R Z4828 u72 72),Z164,Z164⟩,⟨Z1335,Z6432,Z1335,Z1335⟩,(R u113 Z2506 113),Z3385⟩,⟨⟨(R Z562 u76 76),(R Z5182 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),Z6668,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2660,Z3656⟩,⟨⟨Z971,(R Z5499 u112 112),Z971,Z971⟩,⟨Z1836,(R Z7111 u24 24),Z1836,Z1836⟩,Z2835,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨Z1131,(R Z5853 u112 112),Z1131,Z1131⟩,⟨(R u106 Z2166 106),(R Z7668 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3047 u124 124),(R Z4451 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4468,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,Z5862,Z1139,Z1139⟩,⟨(R u106 Z2177 106),(R (R Z7681 u24 24) u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z191 u76 76),(R Z4837 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1348,(R (R Z6449 u24 24) u28 28),Z1348,Z1348⟩,(R u113 Z2511 113),Z3399⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5189 u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1531 93),(R Z6700 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2675 u124 124),Z3697⟩,⟨⟨Z985,Z5508,Z985,Z985⟩,⟨Z1844,(R Z7177 u28 28),Z1844,Z1844⟩,(R (R Z2862 u24 24) u64 64),(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4687,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),Z6008,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2215,(R (R Z7731 u28 28) u64 64),Z2215,Z2215⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u102 Z283 102),(R Z5074 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1383 u28 28),(R Z6496 u28 28),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2528 49),Z3498⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6811,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2747,Z3765⟩,⟨⟨Z1020,Z5575,Z1020,Z1020⟩,⟨Z1864,(R Z7346 u28 28),Z1864,Z1864⟩,Z2883,(R Z4143 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4755 u72 72) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1231,(R Z6124 u24 24),Z1231,Z1231⟩,⟨(R u12 Z2260 12),Z7797,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5103 u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1441,Z6556,Z1441,Z1441⟩,(R u49 Z2576 49),Z3563⟩,⟨⟨Z907,(R Z5411 u112 112),Z907,Z907⟩,⟨Z1765,(R Z6847 u64 64),Z1765,Z1765⟩,(R u102 Z2779 102),Z3827⟩,⟨⟨Z1037,(R Z5638 u112 112),Z1037,Z1037⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z7570 u24 24),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u60 Z2947 60),Z4266⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4808 u72 72) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R Z6356 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2333 45),Z3328⟩,⟨⟨(R u106 Z505 106),(R Z5134 u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1486 93),Z6620,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2616 113),Z3613⟩,⟨⟨Z941,Z5448,Z941,Z941⟩,⟨Z1825,(R Z6975 u24 24),Z1825,Z1825⟩,Z2820,Z3876⟩,⟨⟨Z1105,(R Z5698 u112 112),Z1105,Z1105⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z7639 u24 24) u28 28),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u60 Z3005 60),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4511,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1144,Z5871,Z1144,Z1144⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z7696 u28 28) u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u1 Z201 1),(R Z4862 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1354,(R Z6460 u24 24),Z1354,Z1354⟩,(R u113 Z2515 113),Z3434⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5321,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),(R Z6719 u24 24),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2679 u124 124),Z3722⟩,⟨⟨Z992,(R Z5516 u112 112),Z992,Z992⟩,⟨Z1851,(R (R Z7237 u24 24) u64 64),Z1851,Z1851⟩,Z2867,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4696 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,Z6024,Z1181,Z1181⟩,⟨Z2231,Z7735,Z2231,Z2231⟩,(R Z3181 u64 64)⟩,⟨⟨Z303,(R (R Z5083 u78 78) u112 112),Z303,Z303⟩,⟨Z1394,(R Z6512 u28 28),Z1394,Z1394⟩,(R u49 Z2532 49),Z3506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5361,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6823 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2759 u38 38),Z3773⟩,⟨⟨Z1024,(R Z5580 u112 112),Z1024,Z1024⟩,⟨Z1868,(R Z7490 u28 28),Z1868,Z1868⟩,Z2887,(R Z4167 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4763 u72 72) u78 78) u112 112),Z88,Z88⟩,⟨(R u96 Z1238 96),Z6184,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z7815,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,(R (R Z3260 u95 95) u111 111)⟩,⟨⟨(R u1 Z414 1),(R Z5111 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),(R Z6567 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2587 49),Z3572⟩,⟨⟨Z922,Z5419,Z922,Z922⟩,⟨(R u103 Z1797 103),(R Z6855 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2791,Z3837⟩,⟨⟨Z1041,(R Z5643 u112 112),Z1041,Z1041⟩,⟨(R u103 Z2022 103),(R Z7582 u28 28),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z2961 60),(R Z4295 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4814 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R Z6404 u24 24),Z1307,Z1307⟩,(R u45 Z2394 45),Z3337⟩,⟨⟨(R u12 Z520 12),(R (R Z5152 u78 78) u112 112),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1497 93),Z6640,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u60 Z2633 60),Z3639⟩,⟨⟨Z959,(R Z5468 u112 112),Z959,Z959⟩,⟨Z1829,(R (R Z6981 u24 24) u64 64),Z1829,Z1829⟩,(R u103 Z2827 103),Z3880⟩,⟨⟨(R Z1118 u24 24),Z5704,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2083,(R Z7645 u24 24),Z2083,Z2083⟩,Z3016,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4571 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,Z5968,Z1148,Z1148⟩,⟨Z2189,(R (R Z7711 u28 28) u64 64),Z2189,Z2189⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z4892 u72 72),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1358,(R Z6475 u24 24),Z1358,Z1358⟩,(R u113 Z2519 113),Z3454⟩,⟨⟨(R Z692 u16 16),Z5327,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 Z1647 96),Z6757,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2714 113),Z3756⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5526,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1855,(R Z7246 u28 28),Z1855,Z1855⟩,Z2873,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4704 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R Z6055 u24 24),Z1193,Z1193⟩,⟨(R Z2241 u111 111),Z7746,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3206⟩,⟨⟨(R u103 Z342 103),(R Z5089 u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1402,(R Z6528 u28 28),Z1402,Z1402⟩,(R u113 Z2552 113),Z3528⟩,⟨⟨Z894,Z5380,Z894,Z894⟩,⟨(R Z1735 u38 38),(R Z6831 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2769,Z3799⟩,⟨⟨Z1028,(R Z5593 u112 112),Z1028,Z1028⟩,⟨(R u102 Z1962 102),(R Z7506 u24 24),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u49 Z2895 49),(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4787 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1250 u72 72),Z6200,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u45 Z2301 45),(R u96 Z3299 96)⟩,⟨⟨(R u65 Z446 65),(R Z5117 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z6580,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2602 113),Z3578⟩,⟨⟨Z927,Z5430,Z927,Z927⟩,⟨Z1815,Z6863,Z1815,Z1815⟩,Z2802,Z3861⟩,⟨⟨(R u29 Z1057 29),Z5649,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u103 Z2028 103) u111 111),Z7612,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u106 Z2989 106),Z4310⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4824 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1329 u28 28),Z6416,(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R (R Z2460 u16 16) u64 64),Z3357⟩,⟨⟨(R u79 Z555 79),(R (R Z5178 u78 78) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1506 29),Z6656,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2647,Z3645⟩,⟨⟨Z968,Z5495,Z968,Z968⟩,⟨Z1833,(R Z7096 u28 28),Z1833,Z1833⟩,Z2831,Z3884⟩,⟨⟨Z1124,(R Z5779 u112 112),Z1124,Z1124⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7661 u24 24),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3043,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4585,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,Z5992,Z1167,Z1167⟩,⟨Z2210,(R (R Z7722 u28 28) u64 64),Z2210,Z2210⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z258,(R (R Z4897 u72 72) u112 112),Z258,Z258⟩,⟨Z1375,(R Z6488 u24 24),Z1375,Z1375⟩,(R u49 Z2524 49),Z3488⟩,⟨⟨Z696,(R Z5335 u112 112),Z696,Z696⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z6795 u28 28),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,Z2736,Z3761⟩,⟨⟨Z1016,Z5531,Z1016,Z1016⟩,⟨Z1860,(R Z7333 u24 24),Z1860,Z1860⟩,Z2878,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1199 u95 95),Z6068,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u12 Z2249 12),Z7774,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3211⟩,⟨⟨Z354,(R Z5098 u78 78),Z354,Z354⟩,⟨(R Z1409 u95 95),Z6540,(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u113 Z2557 113),Z3538⟩,⟨⟨Z901,Z5406,Z901,Z901⟩,⟨(R u106 Z1752 106),Z6839,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u102 Z2774 102),Z3820⟩,⟨⟨Z1032,(R Z5612 u112 112),Z1032,Z1032⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R Z7521 u28 28) u64 64),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u113 Z2928 113),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4798 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1267 29),(R Z6248 u24 24),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2312 45),Z3318⟩,⟨⟨(R u12 Z460 12),(R Z5125 u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1477 29),Z6596,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2612 113),Z3593⟩,⟨⟨Z932,(R Z5438 u112 112),Z932,Z932⟩,⟨Z1821,(R Z6959 u24 24),Z1821,Z1821⟩,(R u103 Z2816 103),Z3868⟩,⟨⟨(R u93 Z1082 93),(R Z5693 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2048,(R (R Z7635 u24 24) u28 28),Z2048,Z2048⟩,(R Z2994 u124 124),(R Z4349 u112 112)⟩⟩,⟨⟨⟨Z183,(R Z4832 u72 72),Z183,Z183⟩,⟨Z1341,Z6436,Z1341,Z1341⟩,(R u113 Z2507 113),Z3392⟩,⟨⟨(R u12 Z567 12),(R (R Z5183 u78 78) u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),(R Z6672 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2661,Z3661⟩,⟨⟨Z979,(R Z5501 u112 112),Z979,Z979⟩,⟨Z1837,(R Z7114 u24 24),Z1837,Z1837⟩,Z2840,(R (R Z3979 u72 72) u78 78)⟩,⟨⟨Z1133,(R Z5855 u112 112),Z1133,Z1133⟩,⟨(R u106 Z2170 106),(R Z7669 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R Z3048 u124 124),(R Z4452 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4492,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,(R Z5864 u112 112),Z1140,Z1140⟩,⟨(R u106 Z2178 106),(R (R Z7684 u24 24) u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3055 60)⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4843 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1349,(R (R Z6451 u24 24) u28 28),Z1349,Z1349⟩,(R u113 Z2512 113),Z3401⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5192 u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1533 93),Z6704,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2676 u124 124),Z3716⟩,⟨⟨Z986,Z5509,Z986,Z986⟩,⟨Z1846,(R Z7215 u24 24),Z1846,Z1846⟩,(R (R Z2864 u24 24) u64 64),(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1173 u24 24),Z6012,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2223,(R (R Z7732 u28 28) u64 64),Z2223,Z2223⟩,Z3158⟩,⟨⟨(R u102 Z292 102),(R Z5075 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1384 u28 28),(R Z6500 u28 28),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u49 Z2529 49),Z3500⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5353,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6818 u24 24) u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2749,Z3767⟩,⟨⟨Z1021,Z5576,Z1021,Z1021⟩,⟨Z1865,(R Z7351 u28 28),Z1865,Z1865⟩,Z2884,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4756 u72 72) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1232 96),(R Z6128 u28 28),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7801,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3237⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5105 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u96 Z1444 96),Z6560,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u49 Z2577 49),Z3564⟩,⟨⟨Z908,Z5414,Z908,Z908⟩,⟨(R Z1788 u39 39),Z6848,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u102 Z2780 102),Z3829⟩,⟨⟨Z1038,Z5639,Z1038,Z1038⟩,⟨(R u103 Z2009 103),(R Z7572 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u60 Z2950 60),Z4274⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4811 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R Z6400 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2339 45),Z3331⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5136 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1488 93),Z6624,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2617 113),Z3620⟩,⟨⟨Z942,(R Z5449 u112 112),Z942,Z942⟩,⟨Z1826,(R Z6976 u24 24),Z1826,Z1826⟩,(R u103 Z2821 103),Z3877⟩,⟨⟨Z1114,(R Z5700 u112 112),Z1114,Z1114⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z7640 u24 24) u28 28),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u60 Z3006 60),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1145,Z5956,Z1145,Z1145⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z7704 u28 28) u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z4863 u72 72) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R Z6464 u24 24),Z1355,Z1355⟩,(R u113 Z2516 113),Z3437⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5322 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),(R Z6736 u24 24),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2680 u124 124),Z3733⟩,⟨⟨Z993,Z5517,Z993,Z993⟩,⟨Z1852,(R Z7240 u28 28),Z1852,Z1852⟩,Z2868,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4701 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,(R Z6028 u64 64),Z1184,Z1184⟩,⟨Z2235,(R Z7740 u64 64),Z2235,Z2235⟩,(R Z3182 u64 64)⟩,⟨⟨Z306,(R Z5086 u78 78),Z306,Z306⟩,⟨Z1395,(R Z6516 u28 28),Z1395,Z1395⟩,(R u113 Z2549 113),Z3509⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5376,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6825 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u102 Z2763 102),Z3774⟩,⟨⟨Z1025,Z5582,Z1025,Z1025⟩,⟨Z1869,(R (R Z7501 u24 24) u28 28),Z1869,Z1869⟩,Z2889,(R (R Z4169 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4764 u72 72) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1240,(R Z6188 u24 24),Z1240,Z1240⟩,⟨(R u45 Z2297 45),(R Z7826 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3261 u95 95) u111 111)⟩,⟨⟨Z429,(R Z5113 u78 78),Z429,Z429⟩,⟨(R u29 Z1469 29),(R Z6568 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2589 49),Z3574⟩,⟨⟨Z923,Z5425,Z923,Z923⟩,⟨Z1799,Z6856,Z1799,Z1799⟩,Z2792,Z3854⟩,⟨⟨Z1042,(R Z5645 u112 112),Z1042,Z1042⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R Z7585 u28 28),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,(R u106 Z2978 106),(R Z4296 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4820 u72 72),Z141,Z141⟩,⟨Z1316,(R Z6405 u28 28),Z1316,Z1316⟩,(R Z2456 u64 64),Z3341⟩,⟨⟨(R u12 Z522 12),(R Z5153 u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z6644,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,(R u60 Z2642 60),Z3641⟩,⟨⟨Z960,Z5471,Z960,Z960⟩,⟨Z1830,(R (R Z6991 u28 28) u64 64),Z1830,Z1830⟩,Z2828,Z3881⟩,⟨⟨(R Z1119 u24 24),(R Z5774 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2107 u42 42),(R (R Z7651 u24 24) u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3018,(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4576,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,Z5980,Z1160,Z1160⟩,⟨Z2197,(R Z7712 u28 28),Z2197,Z2197⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z247,(R Z4893 u72 72),Z247,Z247⟩,⟨Z1359,(R Z6476 u24 24),Z1359,Z1359⟩,(R u113 Z2521 113),Z3455⟩,⟨⟨(R Z693 u16 16),Z5328,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z6767 u24 24),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,(R u113 Z2720 113),Z3758⟩,⟨⟨(R Z1012 u24 24),(R Z5527 u112 112),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1857,(R (R Z7247 u28 28) u64 64),Z1857,Z1857⟩,Z2874,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4707 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u95 95),(R Z6056 u24 24),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2242,Z7748,Z2242,Z2242⟩,(R Z3207 u110 110)⟩,⟨⟨(R u79 Z343 79),(R Z5090 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1406,(R (R Z6531 u28 28) u64 64),Z1406,Z1406⟩,(R u113 Z2553 113),Z3531⟩,⟨⟨Z895,Z5381,Z895,Z895⟩,⟨(R Z1736 u42 42),(R Z6832 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u102 Z2770 102),Z3810⟩,⟨⟨Z1029,Z5596,Z1029,Z1029⟩,⟨(R u102 Z1963 102),(R (R Z7511 u24 24) u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2916,(R Z4175 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4789 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,Z6208,Z1254,Z1254⟩,(R u45 Z2305 45),(R u96 Z3305 96)⟩,⟨⟨(R u65 Z447 65),(R Z5121 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),Z6584,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2603 113),Z3579⟩,⟨⟨Z929,Z5431,Z929,Z929⟩,⟨Z1818,(R Z6868 u64 64),Z1818,Z1818⟩,Z2805,Z3863⟩,⟨⟨(R u93 Z1070 93),Z5652,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R Z7617 u64 64),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,Z2990,Z4311⟩⟩,⟨⟨⟨Z160,(R Z4825 u72 72),Z160,Z160⟩,⟨(R Z1330 u28 28),Z6424,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R (R Z2461 u16 16) u64 64),Z3359⟩,⟨⟨(R u79 Z556 79),(R Z5179 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1507 29),Z6660,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u60 Z2648 60),Z3649⟩,⟨⟨Z969,Z5497,Z969,Z969⟩,⟨Z1834,(R (R Z7107 u24 24) u28 28),Z1834,Z1834⟩,(R u103 Z2832 103),Z3885⟩,⟨⟨Z1127,(R Z5781 u112 112),Z1127,Z1127⟩,⟨(R u106 Z2164 106),(R (R Z7666 u24 24) u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3044,(R Z4449 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4588,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1169 u24 24),Z5996,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2211,(R (R Z7726 u28 28) u64 64),Z2211,Z2211⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z259,(R Z4900 u72 72),Z259,Z259⟩,⟨Z1380,(R (R Z6489 u24 24) u64 64),Z1380,Z1380⟩,(R u49 Z2525 49),Z3489⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5338,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z6805 u64 64),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,Z2738,Z3762⟩,⟨⟨Z1017,Z5545,Z1017,Z1017⟩,⟨Z1861,(R Z7336 u24 24),Z1861,Z1861⟩,Z2879,(R Z4135 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4752 u72 72) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1200 u95 95),Z6080,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u60 Z2250 60),(R Z7775 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3232 u64 64)⟩,⟨⟨Z357,(R Z5100 u78 78),Z357,Z357⟩,⟨(R Z1411 u95 95),Z6544,(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u113 Z2558 113),Z3539⟩,⟨⟨Z904,Z5407,Z904,Z904⟩,⟨(R u106 Z1753 106),Z6840,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2775,Z3823⟩,⟨⟨Z1033,Z5613,Z1033,Z1033⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R Z7551 u64 64),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u113 Z2933 113),(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4799 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1278,(R Z6252 u28 28),Z1278,Z1278⟩,(R u109 Z2323 109),Z3321⟩,⟨⟨(R u12 Z470 12),(R Z5126 u78 78),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1479 29),(R Z6600 u64 64),(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u113 Z2613 113),Z3594⟩,⟨⟨Z933,Z5439,Z933,Z933⟩,⟨Z1822,(R Z6960 u28 28),Z1822,Z1822⟩,Z2817,Z3873⟩,⟨⟨(R u93 Z1083 93),Z5694,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2049,(R (R Z7636 u24 24) u28 28),Z2049,Z2049⟩,Z2999,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4833 u72 72) u112 112),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1343,Z6440,Z1343,Z1343⟩,(R u113 Z2508 113),Z3393⟩,⟨⟨(R u12 Z569 12),(R (R Z5185 u78 78) u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6688 u64 64),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,Z2664,Z3665⟩,⟨⟨Z980,(R Z5502 u112 112),Z980,Z980⟩,⟨Z1838,(R (R Z7117 u24 24) u64 64),Z1838,Z1838⟩,Z2841,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨Z1134,(R Z5856 u112 112),Z1134,Z1134⟩,⟨(R u106 Z2171 106),(R Z7671 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3049 u124 124),Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4495 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R Z5865 u112 112),Z1142,Z1142⟩,⟨(R u106 Z2182 106),(R (R Z7686 u24 24) u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u60 Z3060 60)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4844 u72 72) u112 112),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1350,(R (R Z6452 u24 24) u28 28),Z1350,Z1350⟩,(R u113 Z2513 113),Z3432⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5314,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),(R Z6708 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2677,Z3718⟩,⟨⟨Z988,Z5511,Z988,Z988⟩,⟨Z1847,(R Z7216 u28 28),Z1847,Z1847⟩,(R (R Z2865 u24 24) u64 64),(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1174,Z6016,Z1174,Z1174⟩,⟨Z2224,Z7733,Z2224,Z2224⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5078 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1385 u28 28),(R Z6504 u28 28),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2530 49),Z3501⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5357,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6821 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2752,Z3769⟩,⟨⟨Z1022,(R Z5577 u112 112),Z1022,Z1022⟩,⟨Z1866,(R (R Z7352 u28 28) u64 64),Z1866,Z1866⟩,Z2885,(R Z4151 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4758 u72 72) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1234,Z6148,Z1234,Z1234⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z7802 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3242⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5109 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u96 Z1450 96),Z6564,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u49 Z2578 49),Z3566⟩,⟨⟨Z920,Z5417,Z920,Z920⟩,⟨Z1789,Z6849,Z1789,Z1789⟩,Z2782,Z3830⟩,⟨⟨Z1039,Z5641,Z1039,Z1039⟩,⟨(R u103 Z2010 103),(R (R Z7577 u24 24) u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u60 Z2957 60),(R Z4293 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4812 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R Z6401 u24 24),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2383 45),Z3333⟩,⟨⟨Z512,(R Z5137 u78 78),Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z6628 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2626,Z3632⟩,⟨⟨Z953,Z5452,Z953,Z953⟩,⟨Z1827,(R Z6978 u24 24),Z1827,Z1827⟩,Z2822,Z3878⟩,⟨⟨(R Z1116 u24 24),(R Z5701 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2062 103),(R (R Z7641 u24 24) u28 28),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u60 Z3009 60),Z4365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4567,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z5960,Z1146,Z1146⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7705 u28 28),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4889 u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R Z6468 u24 24),Z1356,Z1356⟩,(R u113 Z2517 113),Z3451⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5325,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z6737 u28 28),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R u49 Z2682 49),Z3735⟩,⟨⟨Z999,Z5519,Z999,Z999⟩,⟨Z1853,(R Z7241 u28 28),Z1853,Z1853⟩,Z2870,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4702 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,Z6036,Z1187,Z1187⟩,⟨(R Z2236 u111 111),Z7741,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3183⟩,⟨⟨(R Z323 u39 39),(R Z5087 u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1396,(R Z6520 u28 28),Z1396,Z1396⟩,(R u113 Z2550 113),Z3512⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5377 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z6827 u24 24),Z1712,Z1712⟩,Z2764,Z3793⟩,⟨⟨Z1026,Z5583,Z1026,Z1026⟩,⟨Z1870,(R Z7504 u24 24),Z1870,Z1870⟩,Z2890,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4766 u72 72) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1242 96),(R Z6191 u28 28),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u45 Z2298 45),(R Z7829 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨(R u65 Z434 65),(R Z5114 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z6572,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2590 49),Z3575⟩,⟨⟨Z924,(R Z5426 u112 112),Z924,Z924⟩,⟨(R u103 Z1808 103),Z6857,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2794,Z3858⟩,⟨⟨(R u29 Z1044 29),(R Z5646 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R Z7587 u28 28) u64 64),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,Z2979,Z4306⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4821 u72 72) u112 112),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1327,(R Z6408 u28 28),Z1327,Z1327⟩,(R (R Z2458 u16 16) u64 64),Z3351⟩,⟨⟨(R u79 Z550 79),(R Z5155 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z6648,Z1500,Z1500⟩,(R u60 Z2645 60),Z3642⟩,⟨⟨Z962,Z5472,Z962,Z962⟩,⟨Z1831,(R Z7083 u24 24),Z1831,Z1831⟩,(R u103 Z2829 103),Z3882⟩,⟨⟨(R Z1121 u24 24),Z5775,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7659 u24 24) u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3038,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4583,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R Z5984 u24 24),Z1161,Z1161⟩,⟨Z2198,(R Z7716 u28 28),Z2198,Z2198⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z249,(R (R Z4894 u72 72) u112 112),Z249,Z249⟩,⟨Z1360,(R Z6480 u24 24),Z1360,Z1360⟩,Z2522,Z3456⟩,⟨⟨(R Z694 u16 16),Z5330,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z6768 u28 28),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R Z2731 u101 101),Z3759⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5528,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1858,(R Z7308 u24 24),Z1858,Z1858⟩,Z2875,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4720,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1196 u95 95),(R Z6059 u28 28),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2247,(R Z7753 u64 64),Z2247,Z2247⟩,(R Z3208 u110 110)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z5096 u78 78),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R Z1407 u95 95),(R (R Z6532 u28 28) u64 64),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u113 Z2555 113),Z3533⟩,⟨⟨Z896,(R Z5403 u112 112),Z896,Z896⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6833 u28 28),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u102 Z2772 102),Z3813⟩,⟨⟨Z1030,Z5597,Z1030,Z1030⟩,⟨(R u102 Z1966 102),(R Z7514 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u113 Z2921 113),(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4793 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),Z6216,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2307 45),(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R Z455 u77 77),(R (R Z5122 u78 78) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1475 29),Z6588,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2604 113),Z3589⟩,⟨⟨Z930,Z5433,Z930,Z930⟩,⟨Z1819,(R Z6889 u24 24),Z1819,Z1819⟩,(R Z2810 u39 39),Z3864⟩,⟨⟨(R u93 Z1076 93),Z5670,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,(R (R Z7633 u24 24) u28 28),Z2030,Z2030⟩,(R u106 Z2991 106),Z4318⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4826 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1332,Z6428,Z1332,Z1332⟩,(R u49 Z2505 49),Z3372⟩,⟨⟨(R u79 Z557 79),(R Z5181 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1508 29),Z6664,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2651,Z3651⟩,⟨⟨Z970,Z5498,Z970,Z970⟩,⟨Z1835,(R Z7110 u24 24),Z1835,Z1835⟩,(R u103 Z2833 103),Z3886⟩,⟨⟨Z1128,Z5788,Z1128,Z1128⟩,⟨(R u106 Z2165 106),(R Z7667 u24 24),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R Z3046 u124 124),(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4675 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1170 u24 24),Z6000,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2212,(R Z7728 u28 28),Z2212,Z2212⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z261,(R Z4903 u72 72),Z261,Z261⟩,⟨(R Z1381 u28 28),(R (R Z6492 u24 24) u64 64),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2526 49),Z3495⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z5339,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R u96 (R Z1654 u95 95) 96),(R Z6806 u24 24),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,Z2743,Z3763⟩,⟨⟨Z1018,(R Z5572 u112 112),Z1018,Z1018⟩,⟨Z1862,(R (R Z7342 u24 24) u64 64),Z1862,Z1862⟩,Z2881,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4753 u72 72) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1228,(R Z6100 u64 64),Z1228,Z1228⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7776,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R Z3233 u64 64)⟩,⟨⟨Z360,(R Z5101 u78 78),Z360,Z360⟩,⟨(R Z1412 u95 95),Z6548,(R Z1412 u95 95),(R Z1412 u95 95)⟩,Z2574,Z3540⟩,⟨⟨Z905,(R Z5408 u112 112),Z905,Z905⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6841,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u102 Z2776 102),Z3825⟩,⟨⟨Z1035,Z5615,Z1035,Z1035⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z7567 u24 24) u28 28),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,Z2942,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4800 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z6272,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u111 111),Z3325⟩,⟨⟨(R u12 Z471 12),(R Z5132 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1483 29),Z6604,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2614 113),Z3595⟩,⟨⟨Z934,Z5441,Z934,Z934⟩,⟨Z1823,(R (R Z6971 u24 24) u28 28),Z1823,Z1823⟩,Z2818,Z3874⟩,⟨⟨Z1091,Z5696,Z1091,Z1091⟩,⟨Z2050,(R (R Z7637 u24 24) u28 28),Z2050,Z2050⟩,(R u60 Z3002 60),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4834 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1344,Z6444,Z1344,Z1344⟩,(R u113 Z2509 113),Z3395⟩,⟨⟨(R u12 Z574 12),(R (R Z5186 u78 78) u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6692,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,Z2667,Z3670⟩,⟨⟨Z983,Z5504,Z983,Z983⟩,⟨Z1840,(R (R Z7127 u28 28) u64 64),Z1840,Z1840⟩,Z2846,(R Z3992 u72 72)⟩,⟨⟨Z1135,Z5858,Z1135,Z1135⟩,⟨(R u106 Z2172 106),(R (R Z7672 u24 24) u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R Z3050 u124 124),Z4465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26430 ok26430)
