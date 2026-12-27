import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350985551916) (lf 57349) (lf 57349)) (node (lf 97318524510351) (lf 1130500273559961622) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704818709) (lf 8560081965106489327636) (lf 5704818709) (lf 5704818709)) (lf 139104933028069)) (node (node (lf 1006739467) (lf 117659287601196) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 1130537658700693552) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 8781713129760258621496) (lf 15101305045) (lf 15101305045)) (lf 2072827)) (node (node (lf 47830836371475) (lf 9150449851752004452406) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107741) (lf 1108015258624950299) (lf 8389107741) (lf 8389107741)) (lf 15503777959) (lf 3227941)) (node (node (lf 99517413499013) (lf 1130511268005314572) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 8707800026287440527368) (lf 57729259986953) (lf 57729259986953)) (lf 131407344877742) (lf 3195245))) (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 1107970730551590934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839052823) (lf 7674584207470803320854) (lf 5839052823) (lf 5839052823)) (lf 8121147507)) (node (node (lf 94567463469188) (lf 109963377180726) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076626847213796245654) (lf 1130538758749208632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1594336947366314084) (lf 9076861048134287851600) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1024097)) (node (node (lf 7896026205551422750854) (lf 9150666047623862812768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516151) (lf 8781289765007005958152) (lf 516151) (lf 516151)) (lf 136905372803273) (lf 3244337)) (node (node (lf 127005338427527) (lf 698139315632504846) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147913) (lf 6789068428839538032652) (lf 128106595147913) (lf 128106595147913)) (lf 7584194609) (lf 3506557))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 1130504672680280102) (lf 3691421747) (lf 3691421747)) (node (lf 712789) (lf 8707745998485074772004) (lf 712789) (lf 712789)) (lf 1117028513516011702)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 1130517868967493702) (lf 136902151184565) (lf 136902151184565)) (lf 7852564549) (lf 3219847)) (node (node (lf 1269899) (lf 1130500272620437512) (lf 1269899) (lf 1269899)) (node (lf 12953526449) (lf 9076473698983914684424) (lf 12953526449) (lf 12953526449)) (lf 1941613) (lf 3260741)) (node (node (lf 59926672416805) (lf 1062934733740933134) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315431437) (lf 9076536751577721241612) (lf 7315431437) (lf 7315431437)) (lf 1085498367919587536) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 131951999451166) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 1130538757541249062) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 8560172052492199690288) (lf 1827019) (lf 1827019)) (lf 66528306077753)) (node (node (lf 99516339626117) (lf 7822203208151649861676) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466539) (lf 1130534362313244752) (lf 1466539) (lf 1466539)) (lf 7047274567) (lf 3244303)) (node (node (lf 12819095703) (lf 1130537656016338952) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520135) (lf 8781478916191355863048) (lf 127007083520135) (lf 127007083520135)) (lf 1135039063399415980) (lf 3359067)) (node (node (lf 6936768500368374268044) (lf 891797948303196180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15034097864) (lf 7305739393590442262542) (lf 15034097864) (lf 15034097864)) (lf 68727329415253) (lf 1572928)))) (node (node (node (node (lf 1161938600137375748) (lf 109962840309806) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 131403519221927) (lf 1130511268676403222) (lf 131403519221927) (lf 131403519221927)) (node (lf 117112149942421) (lf 8781478922788425629716) (lf 117112149942421) (lf 117112149942421)) (lf 136905641205941)) (node (node (lf 11476787339) (lf 100067235512366) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 1130511270958104632) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 8707755023276515573828) (lf 14832803997) (lf 14832803997)) (lf 8389566573)) (node (node (lf 100615985488019) (lf 7896107289032050409536) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 1108016360619688046) (lf 12685058221) (lf 12685058221)) (lf 108807751488355205487820872) (lf 3162407)) (node (node (lf 125356406571173) (lf 1130517865075179532) (lf 125356406571173) (lf 125356406571173)) (node (lf 7047028805) (lf 9003074032256896827400) (lf 7047028805) (lf 7047028805)) (lf 62129856946257) (lf 3195253))) (node (node (node (lf 2483200005) (lf 116561118134336) (lf 2483200005) (lf 2483200005)) (node (lf 11216124835161333678124) (lf 882795697320525860) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135804116164807) (lf 8560117995003019984918) (lf 135804116164807) (lf 135804116164807)) (lf 65428660084791)) (node (node (lf 1171471) (lf 109964048269376) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 1130517868833275972) (lf 35737953558581) (lf 35737953558581)) (lf 1925351) (lf 991297)) (node (node (lf 188425) (lf 698134917183275016) (lf 188425) (lf 188425)) (node (lf 12953575607) (lf 6789068426640514777096) (lf 12953575607) (lf 12953575607)) (lf 1117020816129425608) (lf 3424567)) (node (node (lf 126456052375686) (lf 1130494775464869902) (lf 126456052375686) (lf 126456052375686)) (node (lf 128107132035209) (lf 9002677717688710758412) (lf 128107132035209) (lf 128107132035209)) (lf 62129454063665) (lf 3473791))) (node (node (node (lf 1543577607) (lf 109961632350236) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 1130512369261789222) (lf 16308936883) (lf 16308936883)) (node (lf 6510256201) (lf 8781587017975575740452) (lf 6510256201) (lf 6510256201)) (lf 2039929)) (node (node (lf 14161207443) (lf 138552693194836) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1130533262130511942) (lf 136352328261814) (lf 136352328261814)) (lf 16443580645) (lf 3482023)) (node (node (lf 10478164998020038606860) (lf 1130511267736879112) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5704818693) (lf 8707601867903835865096) (lf 5704818693) (lf 5704818693)) (lf 8389500973) (lf 3211591)) (node (node (lf 90673421238059478307651596) (lf 1107970730014720014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747527) (lf 8707691942095406694412) (lf 7449747527) (lf 7449747527)) (lf 1085498367650955440) (lf 98966650126366))) (node (node (node (lf 11208417415) (lf 7084369466302363254814) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 1130511270421233712) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056403) (lf 7674728341350577111096) (lf 2056403) (lf 2056403)) (lf 991289)) (node (node (lf 810733704834072708) (lf 7822320301741961707564) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056363) (lf 1130538760359821392) (lf 2056363) (lf 2056363)) (lf 7986798663) (lf 3440925)) (node (node (lf 15101075615) (lf 1130481581190922252) (lf 15101075615) (lf 15101075615)) (node (lf 126457260597382) (lf 8560172030501967134728) (lf 126457260597382) (lf 126457260597382)) (lf 925807) (lf 3318163)) (node (node (lf 8707709974640019669132) (lf 1044920335634071572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 8781532962685419290638) (lf 1728595) (lf 1728595)) (lf 66528305913909) (lf 1835104)))) (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 1130517865746268182) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364932) (lf 8707745989688981749780) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104664330421)) (node (node (lf 1155085) (lf 138550143057966) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 1130517868027969592) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038111) (lf 8560226106682844512324) (lf 14967038111) (lf 14967038111)) (lf 1139548161054703804)) (node (node (lf 118208171532423) (lf 8855392028460266979400) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091053) (lf 5460866824533992112136) (lf 16980091053) (lf 16980091053)) (lf 13282196226605860044872) (lf 3326247)) (node (node (lf 1368103) (lf 1062934733606715404) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 5460875833932270125068) (lf 5436416009) (lf 5436416009)) (lf 62129856913457) (lf 3309943))) (node (node (node (lf 10000343173) (lf 131954818023496) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783085) (lf 1130517866685792292) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068439) (lf 9076680872263355498518) (lf 135804653068439) (lf 135804653068439)) (lf 136905775538359)) (node (node (lf 96217938911367) (lf 136352327729216) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639543) (lf 1130533261996294212) (lf 8120639543) (lf 8120639543)) (lf 1876069) (lf 8389599345)) (node (node (lf 466965) (lf 698139315229851656) (lf 466965) (lf 466965)) (node (lf 12819226783) (lf 8707529810309797806088) (lf 12819226783) (lf 12819226783)) (lf 7449976939) (lf 3350935)) (node (node (lf 15772000427) (lf 1130504671069667342) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 6493929530858903093260) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507192107185) (lf 94568469331996))) (node (node (node (lf 2617368583) (lf 7379508363183486566428) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 1130531060959739942) (lf 1482805) (lf 1482805)) (node (lf 12691900407449786155080) (lf 9076626837863919976486) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 8121147497)) (node (node (lf 29139004465171) (lf 138552827412566) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548467) (lf 1130537660177088582) (lf 1548467) (lf 1548467)) (lf 15906676933) (lf 3211529)) (node (node (lf 12684861581) (lf 1130517864806744072) (lf 12684861581) (lf 12684861581)) (node (lf 116561655931012) (lf 6789194527430081380360) (lf 116561655931012) (lf 116561655931012)) (lf 139104127639725) (lf 3342663)) (node (node (lf 130303739125901) (lf 747682760227078164) (lf 130303739125901) (lf 130303739125901)) (node (lf 183625824469062) (lf 8707745985290935238668) (lf 183625824469062) (lf 183625824469062)) (lf 16577896691) (lf 116558836432926))) (node (node (node (lf 1122313) (lf 7822320294045380313118) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 1130517867491098672) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 7674737348549831868472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905775456441)) (node (node (lf 7822230220957683957892) (lf 8855256906177794457646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 1130534363923857512) (lf 4362575917) (lf 4362575917)) (lf 16577798375) (lf 3359007)) (node (node (lf 123158188507292) (lf 738675560435449868) (lf 123158188507292) (lf 123158188507292)) (node (lf 4899528773) (lf 9076680864566774104072) (lf 4899528773) (lf 4899528773)) (lf 909359) (lf 3309923)) (node (node (lf 26941189316623) (lf 1071941933398343700) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 6493929535256949604372) (lf 16309215443) (lf 16309215443)) (lf 112434676557187077582258228) (lf 95669054717996)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 1130533258909286422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 9076689878363098628116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9150688575524852891828)) (node (node (lf 95118293049483) (lf 116560312827956) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968320663) (lf 1130533261190987832) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305041) (lf 9076861041537218084932) (lf 15101305041) (lf 15101305041)) (lf 974959)) (node (node (lf 963857191810515078) (lf 9150548947436481200212) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592287) (lf 7305541231908302716936) (lf 4362592287) (lf 4362592287)) (lf 136904835915977) (lf 3506479)) (node (node (lf 1324114369164140550) (lf 1098963530625744908) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128106595147973) (lf 8707502790911056789516) (lf 128106595147973) (lf 128106595147973)) (lf 7584194665) (lf 3219847))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (node (lf 105564995961004) (lf 1098968479434702884) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 7674638258362913259556) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 135805995245751)) (node (node (lf 95668115988618) (lf 123158724870216) (lf 95668115988618) (lf 95668115988618)) (node (lf 8120705081) (lf 1130537660042870852) (lf 8120705081) (lf 8120705081)) (lf 7047258149) (lf 7584096321)) (node (node (lf 253979) (lf 738675560167014408) (lf 253979) (lf 253979)) (node (lf 106115691389105) (lf 6493929528659879837704) (lf 106115691389105) (lf 106115691389105)) (lf 15906726059) (lf 3547567)) (node (node (lf 1053937981860438154) (lf 1130512367651176462) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15705137290) (lf 7231862344203410636812) (lf 15705137290) (lf 15705137290)) (lf 132507057856721) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 94568603549726) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 1130534359494672422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 8560118009296671146032) (lf 1810635) (lf 1810635)) (lf 8121147449)) (node (node (lf 46732801187861) (lf 136355548954736) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 1130531063778312272) (lf 1564851) (lf 1564851)) (lf 15369543845) (lf 3195149)) (node (node (lf 1288063580369010710) (lf 1130533257969762312) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1630279) (lf 7231952413996934955016) (lf 1630279) (lf 1630279)) (lf 139104127590573) (lf 3457359)) (node (node (lf 103915728511117) (lf 828747553519894548) (lf 103915728511117) (lf 103915728511117)) (node (lf 794705) (lf 9076861010750892507148) (lf 794705) (lf 794705)) (lf 16577880243) (lf 1409068))) (node (node (node (lf 109960357789828) (lf 95669054717996) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 1130533260654116912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820701) (lf 8707800052675719594040) (lf 6241820701) (lf 6241820701)) (lf 136905708437688)) (node (node (lf 3691241495) (lf 9150404814656219037748) (lf 3691241495) (lf 3691241495)) (node (lf 4094074909) (lf 1071986464089030764) (lf 4094074909) (lf 4094074909)) (lf 16040911047) (lf 3490079)) (node (node (lf 1315079681447600132) (lf 1130500272888872972) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729796874311) (lf 8781541966586139164680) (lf 57729796874311) (lf 57729796874311)) (lf 1080995317913796782) (lf 3260777)) (node (node (lf 34637770711055) (lf 1107970730417373204) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135158341) (lf 6493992585651732906004) (lf 64327135158341) (lf 64327135158341)) (lf 136905641320661) (lf 109962706092076))))) (node (node (node (node (node (lf 90117) (lf 138550008840236) (lf 90117) (lf 90117)) (node (lf 131403519221931) (lf 828747553654112278) (lf 131403519221931) (lf 131403519221931)) (node (lf 7852433429) (lf 8707655917696434176020) (lf 7852433429) (lf 7852433429)) (lf 139104933028053)) (node (node (lf 9597722763) (lf 123156845821996) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 1107982275759226928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 9076861034940148318264) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 47832446984211) (lf 7896107283534492270646) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559221) (lf 1108015261108060268) (lf 12953559221) (lf 12953559221)) (lf 9076870068535266164902) (lf 3260709)) (node (node (lf 125906229502117) (lf 891797947766325260) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 9076734907762302648328) (lf 5436416069) (lf 5436416069)) (lf 1974385) (lf 3285391))) (node (node (node (lf 1409392645) (lf 116560447045686) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 747687708499165220) (lf 1450033) (lf 1450033)) (node (lf 7986667543) (lf 6789149499130388987926) (lf 7986667543) (lf 7986667543)) (lf 8121147479)) (node (node (lf 94568470126730) (lf 117659958689846) (lf 94568470126730) (lf 94568470126730)) (node (lf 9076653869361651826838) (lf 891820488761327684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 9076861061328427384936) (lf 1892581) (lf 1892581)) (lf 1024065)) (node (node (lf 1543675913) (lf 9298240000213807661152) (lf 1543675913) (lf 1543675913)) (node (lf 4228243487) (lf 9076437670186895654920) (lf 4228243487) (lf 4228243487)) (lf 9150666052579048063176) (lf 3309873)) (node (node (lf 100067236438150) (lf 698140415144149006) (lf 100067236438150) (lf 100067236438150)) (node (lf 128107132035269) (lf 7305577262904345001996) (lf 128107132035269) (lf 128107132035269)) (lf 62129722499121) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 86871887822876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7717953587) (lf 882796796832153638) (lf 7717953587) (lf 7717953587)) (node (lf 794711) (lf 7674737337554715590692) (lf 794711) (lf 794711)) (lf 9150697582724241866934)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 1044943975603830854) (lf 105565532897460) (lf 105565532897460)) (lf 7852564517) (lf 3293443)) (node (node (lf 1286173) (lf 828747552714588168) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 6789140484234552836104) (lf 869299194305118384) (lf 869299194305118384)) (lf 8389501035) (lf 3293509)) (node (node (lf 59926672416781) (lf 1130533258372415502) (lf 59926672416781) (lf 59926672416781)) (node (lf 1495245659191148556) (lf 7305658327697637818380) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 1085498367919587504) (lf 1294366))) (node (node (node (lf 10134610055) (lf 138549069316126) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447589) (lf 828759098861748272) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056415) (lf 8707746005082144538672) (lf 2056415) (lf 2056415)) (lf 8121131065)) (node (node (lf 117108525670533) (lf 7822230229749414133804) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466523) (lf 1098992668690514000) (lf 1466523) (lf 1466523)) (lf 7047274535) (lf 3277079)) (node (node (lf 14966579351) (lf 1107970729612066824) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044231) (lf 9076626821371245559816) (lf 127008023044231) (lf 127008023044231)) (lf 1135037413930598572) (lf 3391835)) (node (node (lf 8707709976289488486564) (lf 1130512368053829652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16107839688) (lf 7674674275065304383502) (lf 16107839688) (lf 16107839688)) (lf 68727329415221) (lf 1638472)))) (node (node (node (node (lf 1106053) (lf 116559910174766) (lf 1106053) (lf 1106053)) (node (lf 131404458762415) (lf 891797948437413910) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206597) (lf 7305793440084505690132) (lf 134705007206597) (lf 134705007206597)) (lf 136905641074869)) (node (node (lf 13624270987) (lf 109962840309806) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 891813891691561016) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 8781541999571487998020) (lf 16980353181) (lf 16980353181)) (lf 14020088509751603462204)) (node (node (lf 118208171532435) (lf 8855337980866691924032) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 1130538762373087342) (lf 12685058205) (lf 12685058205)) (lf 13282196226605860044900) (lf 3211559)) (node (node (lf 125355869642884) (lf 1044920335097200652) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899512329) (lf 9076861008551869251592) (lf 4899512329) (lf 4899512329)) (lf 62129856946225) (lf 3277173))) (node (node (node (lf 4630683653) (lf 138551351017536) (lf 4630683653) (lf 4630683653)) (node (lf 1369155862660497452) (lf 891802896575283236) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 118211661586583) (lf 8781478923887937257494) (lf 118211661586583) (lf 118211661586583)) (lf 7986667575)) (node (node (lf 3154370575) (lf 116561118134336) (lf 3154370575) (lf 3154370575)) (node (lf 3825655861) (lf 1044942876092203076) (lf 3825655861) (lf 3825655861)) (lf 1990887) (lf 925793)) (node (node (lf 466967) (lf 1130480481410842632) (lf 466967) (lf 466967)) (node (lf 12953575599) (lf 7231790284410349322248) (lf 12953575599) (lf 12953575599)) (lf 1117024664621465800) (lf 3359035)) (node (node (lf 1035927981531652230) (lf 792718756098211854) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747652) (lf 9076464693983683182604) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 111225344864161882050265136) (lf 3506559))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 936839992360697894) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 9002947946860493013028) (lf 794709) (lf 794709)) (lf 8121147509)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261812) (lf 1071965573368102982) (lf 136352328261812) (lf 136352328261812)) (lf 15638241477) (lf 3514795)) (node (node (lf 85837127663780156267462668) (lf 891797947497889800) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910847266820) (lf 8781388844198808289288) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 110016824881924623630630956) (lf 3227975)) (node (node (lf 97318390292645) (lf 698140415546802196) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436399631) (lf 8781478918390379118604) (lf 5436399631) (lf 5436399631)) (lf 1085497268139327664) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 7379517371482252951582) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 891809493645049904) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 8560172056890246201400) (lf 1728667) (lf 1728667)) (lf 8121032761)) (node (node (lf 954848892909928580) (lf 7896107278036934131756) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056347) (lf 1062977065811017832) (lf 2056347) (lf 2056347)) (lf 7986798631) (lf 3473693)) (node (node (lf 15101075613) (lf 698139315498287116) (lf 15101075613) (lf 15101075613)) (node (lf 1035945575462789254) (lf 8707745983091911983112) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7584210991) (lf 3514795)) (node (node (lf 8707709976289488437388) (lf 1130531059751780372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 8781587005880947834894) (lf 5839167571) (lf 5839167571)) (lf 68727329169461) (lf 1966192)))) (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (node (lf 131404458746023) (lf 1044920335768289302) (lf 131404458746023) (lf 131404458746023)) (node (lf 990909030104334484) (lf 7674737328758622568468) (lf 990909030104334484) (lf 990909030104334484)) (lf 9298276040563618513108)) (node (node (lf 1946263563) (lf 100067638165556) (lf 1946263563) (lf 1946263563)) (node (lf 135801968418967) (lf 1044936279022436408) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843297) (lf 8707800059272789360708) (lf 1843297) (lf 1843297)) (lf 1139548161054572732)) (node (node (lf 118209782210711) (lf 9298113886230101524552) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 5534653800828964536328) (lf 16980091037) (lf 16980091037)) (lf 13282196226605860028488) (lf 3375405)) (node (node (lf 1324087980348203014) (lf 1130533258238197772) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729796874249) (lf 5534662810227242549260) (lf 57729796874249) (lf 57729796874249)) (lf 7584211025) (lf 3342711))) (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 1044925283906158628) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 9076861016248450646038) (lf 135804116066455) (lf 135804116066455)) (lf 136905775440087)) (node (node (lf 783713206178758790) (lf 138551351017536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 1071964473856475204) (lf 4362543157) (lf 4362543157)) (lf 7315726437) (lf 8389599297)) (node (node (lf 466953) (lf 1130484879457419272) (lf 466953) (lf 466953)) (node (lf 1581121) (lf 8781316786604770230280) (lf 1581121) (lf 1581121)) (lf 1630363545496281130) (lf 3375425)) (node (node (lf 11745452171) (lf 882790748645785614) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747592) (lf 8559964867118130970636) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507192074449) (lf 95667980976156))) (node (node (node (lf 4764852231) (lf 7822320292945868685340) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 1062940781927301158) (lf 31339638464533) (lf 31339638464533)) (node (lf 190221686292506) (lf 8707745999584586399782) (lf 190221686292506) (lf 190221686292506)) (lf 991351)) (node (node (lf 3557007381) (lf 131956428636256) (lf 3557007381) (lf 3557007381)) (node (lf 1548459) (lf 1107994370387132486) (lf 1548459) (lf 1548459)) (lf 15906676901) (lf 3227913)) (node (node (lf 121506572181645) (lf 1044920334828765192) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357748953220) (lf 7231916385199915925512) (lf 125357748953220) (lf 125357748953220)) (lf 139104396091621) (lf 3457357)) (node (node (lf 103915728511141) (lf 1130494775867523092) (lf 103915728511141) (lf 103915728511141)) (node (lf 183625824469006) (lf 8560181039900245147660) (lf 183625824469006) (lf 183625824469006)) (lf 16443662547) (lf 117658348077086))) (node (node (node (lf 1188989884648439812) (lf 7896107270340352737310) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 1044931880975925296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810525) (lf 8781541992974418231352) (lf 1810525) (lf 1810525)) (lf 136905641238713)) (node (node (lf 954862087519248516) (lf 7379562416274619760686) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575901) (lf 1130537662458789992) (lf 4362575901) (lf 4362575901)) (lf 15638257863) (lf 3408159)) (node (node (lf 15033958558) (lf 747682759690207244) (lf 15033958558) (lf 15033958558)) (node (lf 57729259987013) (lf 7674737322161552801800) (lf 57729259987013) (lf 57729259987013)) (lf 132507192090799) (lf 3178857)) (node (node (lf 61026184060967) (lf 1130534358286712852) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 6789077440436839301140) (lf 14430134419) (lf 14430134419)) (lf 112434528969722038816768052) (lf 98967589650476)))) (node (node (node (node (lf 872488965) (lf 136351522422836) (lf 872488965) (lf 872488965)) (node (lf 8781442908838841073806) (lf 1071941933532561430) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269653250196) (lf 8560226080294565445652) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9298262528114529304756)) (node (node (lf 95118293049477) (lf 131953475846196) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010591510958326464662) (lf 1071957876786708536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958095056) (lf 8560226107782356140102) (lf 123709958095056) (lf 123709958095056)) (lf 210014640652350)) (node (node (lf 963870386419851410) (lf 9150666041026793046100) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 532543) (lf 8559919828922833928200) (lf 532543) (lf 532543)) (lf 136905372803301) (lf 3522863)) (node (node (lf 10847144912193109417990) (lf 1130537656284774412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 5534689831825006821388) (lf 110514274869385) (lf 110514274869385)) (lf 62129722695761) (lf 3391869))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564880044) (lf 1107975678689460260) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108003719927611542) (lf 7674674287159932289060) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 135805189939383)) (node (node (lf 95668115988614) (lf 131954818023496) (lf 95668115988614) (lf 95668115988614)) (node (lf 106115288719541) (lf 1107993270875504708) (lf 106115288719541) (lf 106115288719541)) (lf 7852630117) (lf 3162371)) (node (node (lf 1286299) (lf 747682759421771784) (lf 1286299) (lf 1286299)) (node (lf 12953575609) (lf 6789077433839769534472) (lf 12953575609) (lf 12953575609)) (lf 16040943819) (lf 3178821)) (node (node (lf 1417261) (lf 936833944174329870) (lf 1417261) (lf 1417261)) (node (lf 7315529797) (lf 7305649320498383061004) (lf 7315529797) (lf 7315529797)) (lf 132507057856689) (lf 109961632350236))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740197) (lf 1098969578946330662) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 8707691961886615994416) (lf 2056413) (lf 2056413)) (lf 8121131113)) (node (node (lf 99516339626131) (lf 138554572243056) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 1062963871671484496) (lf 1564843) (lf 1564843)) (lf 1892455) (lf 3244301)) (node (node (lf 1288063580369010702) (lf 1071941932593037320) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12027736550504451858438) (lf 7674674271766769500168) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1135039063399416036) (lf 3539279)) (node (node (lf 130304007577741) (lf 1130504671472320532) (lf 130304007577741) (lf 130304007577741)) (node (lf 925777) (lf 8781316789903305113614) (lf 925777) (lf 925777)) (lf 9224480056519836713138) (lf 1425454))) (node (node (node (lf 109960357789828) (lf 105564659515436) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 1071953478740197424) (lf 1499191) (lf 1499191)) (node (lf 1024093) (lf 8781587028970692018232) (lf 1024093) (lf 1024093)) (lf 1121531563521933496)) (node (node (lf 5838725143) (lf 9150449850652492824628) (lf 5838725143) (lf 5838725143)) (node (lf 8389107765) (lf 1130534364192292972) (lf 8389107765) (lf 8389107765)) (lf 16040911015) (lf 3522847)) (node (node (lf 1315106070263595045) (lf 828747552983023628) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 44535120453641) (lf 9002902895471056437256) (lf 44535120453641) (lf 44535120453641)) (lf 1080995317913796782) (lf 3309929)) (node (node (lf 61026049777679) (lf 738675561106538518) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 7674584206371291693076) (lf 64327135158293) (lf 64327135158293)) (lf 136905641320629) (lf 116559775957036))))) (node (node (node (node (node (lf 155653) (lf 98967723868206) (lf 155653) (lf 155653)) (node (lf 105015240155303) (lf 1130504671606538262) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135043605) (lf 7231952420594004721684) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028021)) (node (node (lf 11476770955) (lf 131952938975276) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 1130538758212337712) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 7674737355146901635140) (lf 15101304989) (lf 15101304989)) (lf 2056427)) (node (node (lf 47832447049751) (lf 8855401025763917086774) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 1130538762238869612) (lf 12953559213) (lf 12953559213)) (lf 1908841) (lf 3309861)) (node (node (lf 125905692565637) (lf 1130512367516958732) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 8707908112678497615880) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946281) (lf 3457393))) (node (node (node (lf 2483134469) (lf 136351656640566) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 792723704772952100) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426781003799) (lf 7305739397988488773654) (lf 65426781003799) (lf 65426781003799)) (lf 8121147447)) (node (node (lf 774704907278172292) (lf 131953610063926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653868811560468630) (lf 1130512371275055172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 9076870070726705397868) (lf 1925349) (lf 1925349)) (lf 991345)) (node (node (lf 188437) (lf 9298276037806919712880) (lf 188437) (lf 188437)) (node (lf 516143) (lf 5534689829625983565832) (lf 516143) (lf 516143)) (lf 1117024664621465828) (lf 3424565)) (node (node (lf 126456052433063) (lf 738675560569667598) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912455598217) (lf 8559955859918876213260) (lf 114912455598217) (lf 114912455598217)) (lf 7584161873) (lf 3359103))) (node (node (node (lf 1105927) (lf 8855148809891132719132) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 1130511269750145062) (lf 12282405043) (lf 12282405043)) (node (lf 712777) (lf 8560226089090658467876) (lf 712777) (lf 712777)) (lf 1117028512710705334)) (node (node (lf 14161191059) (lf 131955623329876) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780468) (lf 1130531063107223622) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 6778560549) (lf 3326211)) (node (node (lf 10478164980977407000588) (lf 1130504670667014152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 7231862342004387381256) (lf 1613893) (lf 1613893)) (lf 8389533805) (lf 3342661)) (node (node (lf 33538124849165) (lf 1071941932995690510) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495254456089575436) (lf 8707610877302113878028) (lf 1495254456089575436) (lf 1495254456089575436)) (lf 8892402629997261095088) (lf 94568603549726))) (node (node (node (lf 11208351879) (lf 7895981169550786134046) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447573) (lf 1130504673351368752) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826971) (lf 9076843016143592292400) (lf 1826971) (lf 1826971)) (lf 991337)) (node (node (lf 117110136348821) (lf 7379562415175108132908) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056371) (lf 1130537660848177232) (lf 2056371) (lf 2056371)) (lf 7449927751) (lf 3375389)) (node (node (lf 8191210140077751713934) (lf 1130538755527983112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126458200129735) (lf 7305793433487435923464) (lf 126458200129735) (lf 126458200129735)) (lf 1135039063399366828) (lf 3473755)) (node (node (lf 8707655931444491223180) (lf 936833944576983060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16107962577) (lf 8781478919489890746382) (lf 16107962577) (lf 16107962577)) (lf 68727597867093) (lf 1736788)))) (node (node (node (node (lf 1138821) (lf 117659421818926) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 1130512368188047382) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330671253) (lf 7674728321559367811092) (lf 121510330671253) (lf 121510330671253)) (lf 139104664461525)) (node (node (lf 13624500363) (lf 117659421818926) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669463) (lf 1130512370469748792) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321431) (lf 9002902928456405270596) (lf 15101321431) (lf 15101321431)) (lf 139104664527037)) (node (node (lf 118209782145171) (lf 9150666030031676768320) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 1130538762775740532) (lf 16980091061) (lf 16980091061)) (lf 13282160193960349040712) (lf 3227943)) (node (node (lf 125356406513796) (lf 1130531059214909452) (lf 125356406513796) (lf 125356406513796)) (node (lf 57729259970569) (lf 9003083039456151584776) (lf 57729259970569) (lf 57729259970569)) (lf 7584211049) (lf 3162487))) (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (node (lf 1369155863667154990) (lf 1130512369127571492) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 135804116164759) (lf 9076626829067826954262) (lf 135804116164759) (lf 135804116164759)) (lf 113038991888536552793096246)) (node (node (lf 9961448981879698046982) (lf 123158187999296) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362543159) (lf 1130531062973005892) (lf 4362543159) (lf 4362543159)) (lf 1990891) (lf 925761)) (node (node (lf 3825377289) (lf 698136016694919176) (lf 3825377289) (lf 3825377289)) (node (lf 12953575583) (lf 7674512142180183867400) (lf 12953575583) (lf 12953575583)) (lf 1117024664621449416) (lf 3473723)) (node (node (lf 3154485291) (lf 1130500273023090702) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 6051207673089068548108) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192107241) (lf 86871887822876))) (node (node (node (lf 4764803079) (lf 6641602571436743295004) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 1130517866820010022) (lf 16308953267) (lf 16308953267)) (node (lf 696393) (lf 9076734923155465437220) (lf 696393) (lf 696393)) (lf 66528440393833)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (node (lf 11584834534455200006170) (lf 1130534361642156102) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15638241445) (lf 3547567)) (node (node (lf 10537312397) (lf 1130512367248523272) (lf 10537312397) (lf 10537312397)) (node (lf 125908377215173) (lf 9076536749378697986056) (lf 125908377215173) (lf 125908377215173)) (lf 139104396091627) (lf 3260743)) (node (node (lf 97318390292621) (lf 1130485979774369812) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747471) (lf 7305793435686459179020) (lf 7449747471) (lf 7449747471)) (lf 1990771) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 8855256897381701435422) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 1130512369932877872) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 8707746009480191049784) (lf 2056395) (lf 2056395)) (lf 136905775554793)) (node (node (lf 954862087519248530) (lf 8855446056262632734764) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9224227824150015983770) (lf 1130533264412213352) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6912794663) (lf 3490077)) (node (node (lf 12886196380) (lf 1130484879725854732) (lf 12886196380) (lf 12886196380)) (node (lf 126458200121478) (lf 8781532959386884407304) (lf 126458200121478) (lf 126458200121478)) (lf 7584210991) (lf 3162467)) (node (node (lf 1433647) (lf 1062934734143586324) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8781695092272004923406) (lf 14430150867) (lf 14430150867)) (lf 112434676557187077582389332) (lf 2031736)))) (node (node (node (node (lf 1204363) (lf 100067638165556) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 1130531059885998102) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 8560181044298291658772) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9298276040563618513076)) (node (node (lf 3020136461) (lf 105565196386356) (lf 3020136461) (lf 3020136461)) (node (lf 135802505322663) (lf 1130531062167699512) (lf 135802505322663) (lf 135802505322663)) (node (lf 794705) (lf 8707908145663846449220) (lf 794705) (lf 794705)) (lf 1139548160517701820)) (node (node (lf 118209782145159) (lf 8855446071655795523656) (lf 118209782145159) (lf 118209782145159)) (node (lf 9298023808193998979228) (lf 6124949611188743929864) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136905372803303) (lf 3506477)) (node (node (lf 1324114369164197927) (lf 1071941932861472780) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7047028745) (lf 6051171644292049518604) (lf 7047028745) (lf 7047028745)) (lf 7584210993) (lf 3449251))) (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607919) (lf 1062939682415673380) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951430) (lf 7674593222366639472676) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775440055)) (node (node (lf 86871016292486) (lf 116561655005256) (lf 86871016292486) (lf 86871016292486)) (node (lf 66524816023605) (lf 1130534361507938372) (lf 66524816023605) (lf 66524816023605)) (lf 7852597349) (lf 8389533761)) (node (node (lf 1269787) (lf 698140414741495816) (lf 1269787) (lf 1269787)) (node (lf 4362543153) (lf 9076464691784659927048) (lf 4362543153) (lf 4362543153)) (lf 16040960235) (lf 3408193)) (node (node (lf 15772016811) (lf 1130511268139532302) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 6125057699778824273932) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507192074417) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 7896161312436369653788) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 1130533259983028262) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 8560181054193896308774) (lf 1827037) (lf 1827037)) (lf 8121147497)) (node (node (lf 5704491029) (lf 136354475212896) (lf 5704491029) (lf 5704491029)) (node (lf 1548443) (lf 1130538759688732742) (lf 1548443) (lf 1548443)) (lf 16443547845) (lf 3293449)) (node (node (lf 8117414155484147122316) (lf 1130531058946473992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404100) (lf 7305703361494888349704) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132507057823917) (lf 3359055)) (node (node (lf 97318390243469) (lf 792718756500865044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 8707754992490189996044) (lf 1712209) (lf 1712209)) (lf 16443662515) (lf 136350046027806))) (node (node (node (lf 9195012228) (lf 8855337962174994251806) (lf 9195012228) (lf 9195012228)) (node (lf 9002857885867424759972) (lf 1130531061630828592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761941) (lf 9076689898154307928120) (lf 761941) (lf 761941)) (lf 136905708437736)) (node (node (lf 1237015) (lf 8855337970971087274030) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 1108013062084804712) (lf 8389140541) (lf 8389140541)) (lf 15638257831) (lf 3440927)) (node (node (lf 15033958556) (lf 1130494775330652172) (lf 15033958556) (lf 15033958556)) (node (lf 40136939708425) (lf 8560181037701221892104) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058031) (lf 3211625)) (node (node (lf 61026184060943) (lf 1098963531162615828) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 7674521155976508391444) (lf 1744981) (lf 1744981)) (lf 112434676557187076642734132) (lf 100067101294636)))) (node (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651726) (lf 1098963531296833558) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 9076861015148939018260) (lf 1761367) (lf 1761367)) (lf 9298276040562678857908)) (node (node (lf 774704907278172292) (lf 136351522422836) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 1130534360702631992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 8707908146763358076998) (lf 843877) (lf 843877)) (lf 1024121)) (node (node (lf 963870385950048390) (lf 9298239993616737894484) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 8707493781512778776584) (lf 4228309039) (lf 4228309039)) (lf 132506789388489) (lf 3178801)) (node (node (lf 100617059360903) (lf 1107970729880502284) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 6051198665889813790732) (lf 128107132035271) (lf 128107132035271)) (lf 62129722695729) (lf 3416479))) (node (node (node (lf 11074183301) (lf 131956428636256) (lf 11074183301) (lf 11074183301)) (node (lf 131954281685166) (lf 792724804284579878) (lf 131954281685166) (lf 131954281685166)) (node (lf 1108007568553853078) (lf 8707691955289546227748) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1117028513516142806)) (node (node (lf 783713206178758790) (lf 136352864600136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136901614297269) (lf 1130538759554515012) (lf 136901614297269) (lf 136901614297269)) (lf 7315693637) (lf 3187075)) (node (node (lf 1302683) (lf 1130494775062216712) (lf 1302683) (lf 1302683)) (node (lf 12953575601) (lf 7231799291609604079624) (lf 12953575601) (lf 12953575601)) (lf 15772246187) (lf 3195205)) (node (node (lf 24741897609229) (lf 1130517865209397262) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436383245) (lf 7674584201973245181964) (lf 5436383245) (lf 5436383245)) (lf 132507057660081) (lf 116558702215196))) (node (node (node (lf 10134560903) (lf 109961766567966) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740181) (lf 1130537658029604902) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810587) (lf 9076626843361478115376) (lf 1810587) (lf 1810587)) (lf 8121131065)) (node (node (lf 117108525670547) (lf 138555109113976) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564827) (lf 1130533262801600592) (lf 1564827) (lf 1564827)) (lf 7449944167) (lf 3162383)) (node (node (lf 10551816850382935736334) (lf 1130534357481406472) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023060679) (lf 8560117987306438590472) (lf 127008023060679) (lf 127008023060679)) (lf 9298240007368016167084) (lf 3178841)) (node (node (lf 103915460010125) (lf 882790749048438804) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965257) (lf 6789077437138304417806) (lf 7583965257) (lf 7583965257)) (lf 2007157) (lf 1474612))) (node (node (node (lf 13422895238) (lf 109962706092076) (lf 13422895238) (lf 13422895238)) (node (lf 31339772698647) (lf 1130534360165761072) (lf 31339772698647) (lf 31339772698647)) (node (lf 761885) (lf 8707908139066776682552) (lf 761885) (lf 761885)) (lf 136905708339384)) (node (node (lf 5838921751) (lf 7822320306140008218676) (lf 5838921751) (lf 5838921751)) (node (lf 4094009373) (lf 1099008061853302892) (lf 4094009373) (lf 4094009373)) (lf 16577781959) (lf 3178789)) (node (node (lf 1315106069726666756) (lf 1130504670935449612) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 7047028807) (lf 9076689871766028861448) (lf 7047028807) (lf 7047028807)) (lf 131957436268718) (lf 3342697)) (node (node (lf 91277957943850287122169870) (lf 747682760361295894) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241820741) (lf 6789194534027151147028) (lf 6241820741) (lf 6241820741)) (lf 139104664576213) (lf 117659287601196))))) (node (node (node (node (node (lf 90119) (lf 105564793733166) (lf 90119) (lf 90119)) (node (lf 97318524477583) (lf 882790749182656534) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470319301) (lf 8560117993903508357140) (lf 134704470319301) (lf 134704470319301)) (lf 136905641205973)) (node (node (lf 13624254603) (lf 138550008840236) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091751) (lf 882806692436803640) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353237) (lf 8560181070686570725444) (lf 16980353237) (lf 16980353237)) (lf 2072701)) (node (node (lf 84023517546408279781031942) (lf 7822320312737077985344) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980123837) (lf 1130537662861443182) (lf 16980123837) (lf 16980123837)) (lf 66528037642341) (lf 3326245)) (node (node (lf 98967590576260) (lf 936833944040112140) (lf 98967590576260) (lf 98967590576260)) (node (lf 44535120437257) (lf 8781713103371979554824) (lf 44535120437257) (lf 44535120437257)) (lf 7584211053) (lf 3482023))) (node (node (node (lf 4630618117) (lf 138550679928886) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688749) (lf 828752501791981604) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 7674674279463350894614) (lf 65426780905495) (lf 65426780905495)) (lf 66528440148023)) (node (node (lf 94568470126724) (lf 136351656640566) (lf 94568470126724) (lf 94568470126724)) (node (lf 1515577) (lf 936856485035114564) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 9076897092324469669996) (lf 1990885) (lf 1990885)) (lf 991329)) (node (node (lf 3825393673) (lf 137997836312584) (lf 3825393673) (lf 3825393673)) (node (lf 516127) (lf 6493920521460625080328) (lf 516127) (lf 516127)) (lf 1080992019110461640) (lf 3359031)) (node (node (lf 126455515504774) (lf 747682759824424974) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595131529) (lf 8781316788803793485836) (lf 128106595131529) (lf 128106595131529)) (lf 7584161841) (lf 3383707))) (node (node (node (lf 1006706695) (lf 94568469331996) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 891803996086911014) (lf 12148170899) (lf 12148170899)) (node (lf 991319) (lf 8707800041680603316260) (lf 991319) (lf 991319)) (lf 1112522164304265398)) (node (node (lf 12013723795) (lf 136353669906516) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 1062958374113345606) (lf 136351858475188) (lf 136351858475188)) (lf 15906709733) (lf 3350935)) (node (node (lf 10478164998020038606868) (lf 882790748243132424) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5704851525) (lf 7674584199774221926408) (lf 5704851525) (lf 5704851525)) (lf 7584194605) (lf 3162439)) (node (node (lf 59926403915789) (lf 1130534357884059662) (lf 59926403915789) (lf 59926403915789)) (node (lf 1495254456089477132) (lf 6789194529629104635916) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 1085498367919390896) (lf 95668115193886))) (node (node (node (lf 13355835527) (lf 8855211861385427648542) (lf 13355835527) (lf 13355835527)) (node (lf 134702859493557) (lf 882802294390292528) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728715) (lf 9076861030542101807152) (lf 1728715) (lf 1728715)) (lf 8121032761)) (node (node (lf 117110136283269) (lf 8855301941074556616748) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400987) (lf 1107999867945271376) (lf 1400987) (lf 1400987)) (lf 7449927719) (lf 3391773)) (node (node (lf 15100797085) (lf 698136016963354636) (lf 15100797085) (lf 15100797085)) (node (lf 117661167575174) (lf 7674728314962298044424) (lf 117661167575174) (lf 117661167575174)) (lf 1957999) (lf 3490139)) (node (node (lf 8707709976289488486540) (lf 1130517865612050452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131956429430984) (lf 7674728318260832927758) (lf 131956429430984) (lf 131956429430984)) (lf 68727597867061) (lf 1753174)))) (node (node (node (node (lf 1204357) (lf 131953073193006) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 936833944711200790) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 8560172037099036901396) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461493)) (node (node (lf 7453250302387237781643) (lf 131953073193006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 936849887965347896) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 9076689904751377694788) (lf 15101321375) (lf 15101321375)) (lf 1139548161054703836)) (node (node (lf 100615985488007) (lf 9298276011418640646208) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992669) (lf 5239505895649074839560) (lf 12684992669) (lf 12684992669)) (lf 13282196222757368004680) (lf 3309863)) (node (node (lf 1026919682631049348) (lf 1062926485121359884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047094345) (lf 9076870015751124008968) (lf 7047094345) (lf 7047094345)) (lf 62129856913489) (lf 3252619))) (node (node (node (lf 9463472261) (lf 123158724870216) (lf 9463472261) (lf 9463472261)) (node (lf 1369155863667154988) (lf 936838892849070116) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 135804653068487) (lf 8707745990788493377558) (lf 135804653068487) (lf 135804653068487)) (lf 136905775538391)) (node (node (lf 96217938911371) (lf 131954281152576) (lf 96217938911371) (lf 96217938911371)) (node (lf 66524816023607) (lf 1062957274601717828) (lf 66524816023607) (lf 66524816023607)) (lf 133056612319460) (lf 794689)) (node (node (lf 172041) (lf 1130481580922486792) (lf 172041) (lf 172041)) (node (lf 12819292335) (lf 8559955857719852957704) (lf 12819292335) (lf 12819292335)) (lf 1925227) (lf 3506491)) (node (node (lf 11745468587) (lf 828747553117241358) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 6124994649384040972300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192107217) (lf 1277980))) (node (node (node (lf 1543626759) (lf 7379472334386467536924) (lf 1543626759) (lf 1543626759)) (node (lf 1089971177462849682) (lf 1044926383417786406) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 991317) (lf 9076861023945032040484) (lf 991317) (lf 991317)) (lf 8121147509)) (node (node (lf 1946329107) (lf 136353804124246) (lf 1946329107) (lf 1946329107)) (node (lf 1564861) (lf 1098987171132375110) (lf 1564861) (lf 1564861)) (lf 16443613413) (lf 3178761)) (node (node (lf 12684861589) (lf 936833943771676680) (lf 12684861589) (lf 12684861589)) (node (lf 125358554284229) (lf 9076545756577952743432) (lf 125358554284229) (lf 125358554284229)) (lf 132507057873069) (lf 3293511)) (node (node (lf 95119232770189) (lf 738675560972320788) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449665551) (lf 8560172032700990390284) (lf 7449665551) (lf 7449665551)) (lf 7986913395) (lf 109961766567966))) (node (node (node (lf 7305658333200028598407) (lf 7379562407478526738462) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915996881045) (lf 936845489918836784) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 8781532985775163473976) (lf 1663131) (lf 1663131)) (lf 136905775554745)) (node (node (lf 954862087049461892) (lf 9298239971626505338924) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 1071984265065775208) (lf 4362575925) (lf 4362575925)) (lf 16040927463) (lf 3522845)) (node (node (lf 15033680028) (lf 698140415009931276) (lf 15033680028) (lf 15033680028)) (node (lf 1646665) (lf 9002893888271801679880) (lf 1646665) (lf 1646665)) (lf 7449960495) (lf 3195235)) (node (node (lf 26941189349415) (lf 1130533258775068692) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309199059) (lf 9076861011850404134926) (lf 16309199059) (lf 16309199059)) (lf 112434676557187077582389300) (lf 2064508)))) (node (node (node (node (lf 80273610948740) (lf 109963242962996) (lf 80273610948740) (lf 80273610948740)) (node (lf 7010555477762724118670) (lf 1062934734277804054) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098995421161226388) (lf 8707754996888236507156) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9298276040563618382004)) (node (node (lf 9887652997285959254020) (lf 109963242962996) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135802505322647) (lf 1062950677531951160) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321425) (lf 8781713136357328388164) (lf 15101321425) (lf 15101321425)) (lf 9335178535360133824700)) (node (node (lf 819742003734659206) (lf 9150666034429723279432) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 6493884492663606050824) (lf 4362592311) (lf 4362592311)) (lf 132506789404873) (lf 3457327)) (node (node (lf 1324114368627269638) (lf 1130534357749841932) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912455614661) (lf 7305550241306580729868) (lf 114912455614661) (lf 114912455614661)) (lf 62129856716849) (lf 3187075))) (node (node (node (lf 10000375941) (lf 136353669906516) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 1071946881670430756) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917328870719638) (lf 6789194542823244169252) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905775308983)) (node (node (lf 95667109314694) (lf 117661166649416) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639541) (lf 1098986071620747332) (lf 8120639541) (lf 8120639541)) (lf 7047258181) (lf 8121098305)) (node (node (lf 237595) (lf 1130485978969063432) (lf 237595) (lf 237595)) (node (lf 11806208975238779568176) (lf 6051207670890045292552) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906726091) (lf 3440961)) (node (node (lf 15771984011) (lf 891797947900542990) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 6789140486433576091660) (lf 15772246155) (lf 15772246155)) (lf 132507191877809) (lf 100066027552796))) (node (node (node (lf 4764917767) (lf 8855446047466539712540) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 1071947981182058534) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 9076861025044543668262) (lf 1810643) (lf 1810643)) (lf 66528440295481)) (node (node (lf 5704687637) (lf 138553498501216) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 1044949473161969744) (lf 2056381) (lf 2056381)) (lf 16443547813) (lf 3326217)) (node (node (lf 1302559) (lf 1062934733338279944) (lf 1302559) (lf 1302559)) (node (lf 125358554259588) (lf 8560081958509419560968) (lf 125358554259588) (lf 125358554259588)) (lf 139104396091565) (lf 3408207)) (node (node (lf 130304007577765) (lf 1130500273425743892) (lf 130304007577765) (lf 130304007577765)) (node (lf 663625) (lf 9003074034455920082956) (lf 663625) (lf 663625)) (lf 16577880275) (lf 138549069316126))) (node (node (node (lf 109960357789828) (lf 9298059819944828796958) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759956) (lf 1062946279485440048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369941) (lf 8560226100085774745656) (lf 8389369941) (lf 8389369941)) (lf 1121531563521933496)) (node (node (lf 2080563219) (lf 7084369478396991160372) (lf 2080563219) (lf 2080563219)) (node (lf 4094074925) (lf 1130538761970434152) (lf 4094074925) (lf 4094074925)) (lf 16577847527) (lf 3473695)) (node (node (lf 1351717) (lf 792718755963994124) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 8707754990291166740488) (lf 5436416071) (lf 5436416071)) (lf 131957436268774) (lf 3228009)) (node (node (lf 25841409253391) (lf 1130537656821645332) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933445) (lf 8559964871516177481748) (lf 5704933445) (lf 5704933445)) (lf 139104933028083) (lf 105564659515436)))) (node (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 1130537656955863062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7986667591) (lf 6789140491931134230550) (lf 7986667591) (lf 7986667591)) (lf 2023543)) (node (node (lf 85771370446980) (lf 105565330604086) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651925142) (lf 1130537659237564472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 9076861042636729712710) (lf 942181) (lf 942181)) (lf 1024113)) (node (node (lf 963870386419851398) (lf 9150666042126304673878) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309023) (lf 9076428662987640897544) (lf 4228309023) (lf 4228309023)) (lf 136904835899593) (lf 3211569)) (node (node (lf 127005875364007) (lf 1130538755796418572) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 6493920523659648335884) (lf 114912455614601) (lf 114912455614601)) (lf 7584194641) (lf 3441021))) (node (node (node (lf 13221666949) (lf 138554572243056) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 1130500274633703462) (lf 131954281685164) (lf 131954281685164)) (node (lf 9076798001593970114710) (lf 7674728330355460833316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1117028513516142774)) (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 936857584546742342) (lf 136902151184567) (lf 136902151184567)) (lf 7315693605) (lf 3195139)) (node (node (lf 1269907) (lf 792718755695558664) (lf 1269907) (lf 1269907)) (node (lf 12953559225) (lf 7674521149379438624776) (lf 12953559225) (lf 12953559225)) (lf 9224444023324234301610) (lf 3227973)) (node (node (lf 26941055082509) (lf 1044920335231418382) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315529741) (lf 8707601870102859120652) (lf 7315529741) (lf 7315529741)) (lf 132506789224625) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 116558836432926) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025331) (lf 1107976778201088038) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827027) (lf 7305793455477668479024) (lf 1827027) (lf 1827027)) (lf 8121131113)) (node (node (lf 117110136283283) (lf 7379481350381815316524) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056383) (lf 1071971070926241872) (lf 2056383) (lf 2056383)) (lf 7986815079) (lf 3211535)) (node (node (lf 10671546511) (lf 1098963530357309448) (lf 10671546511) (lf 10671546511)) (node (lf 118210990497927) (lf 8707691939896383438856) (lf 118210990497927) (lf 118210990497927)) (lf 1080994218402152620) (lf 3277145)) (node (node (lf 130303739076749) (lf 1130511268542185492) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 7674584203072756809742) (lf 132506252353737) (lf 132506252353737)) (lf 68727597867123) (lf 1490998))) (node (node (node (lf 13422895236) (lf 116559775957036) (lf 13422895236) (lf 13422895236)) (node (lf 65424767508519) (lf 1098975076504469552) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369885) (lf 8781695115361749106744) (lf 8389369885) (lf 8389369885)) (lf 136905574121656)) (node (node (lf 30238650327059) (lf 7896161325630509187124) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107757) (lf 1130537662727225452) (lf 8389107757) (lf 8389107757)) (lf 16577781927) (lf 3195173)) (node (node (lf 1315106070263537668) (lf 882790748511567884) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 4899528713) (lf 8560226073697495678984) (lf 4899528713) (lf 4899528713)) (lf 131957436235950) (lf 3457387)) (node (node (lf 97318524510375) (lf 792718756635082774) (lf 97318524510375) (lf 97318524510375)) (node (lf 7852433477) (lf 7231916391796985692180) (lf 7852433477) (lf 7852433477)) (lf 139104664576181) (lf 131952938975276))))))
set_option maxRecDepth 524288 in
private def p28377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bca709cc3f07320da2708c0210879383e010834b087a0fd462584c90c8937966f28c449c1b13b40cc4e0b89ea350a704cc3509ea06a2700c3350459379670086691876379461a84f51bf5379662184091bf219a461d8649051a38246f28c389c1319a461d828d09da0134097844717f60d6c67b874f02be1da45ef870f1c0f07c40cb4e0589da06641ad827b083a190a700cdf71bfe30d470084089c0707b405e4409988613b40268c4d1be21d3c3a387690f2e1c3c367819900e609ec140812f003200846e68c2117f630fc0a680c119ee029c08e8163081210d2700c6710fd937fe27a8dfd9bee37ee6a18df9825230826fbc133187537d60a68df3806e029a6f8c4e9083e0d6a6f7c6650a1d37b63a787690ef619942844dcf9b9e1c426f5c12f17f507660ec81cd05d937a607e835a9bcf339c3a44de586820b226f1c7690e1d3786259850e9bbf13dc32384ad0b0137760348c3500d6310c276806317be000c00081f11b7a065c0ab87110e621d441ad841d083e046c6e4c28d189910c600e8bfb0182008461f8dcd003228c4517814d01d61024206809f010e11c42188dc89bb707cc0cb443d89820ffc1a5443b8876117c21e4dd980da33f26ebc3ed08713756200834a9ba700dc6c9c14d1b2537461408db69b9f1cc43be850a9b9b007c00d8bbc9b9713a4213835a9b93058c6d142a38ed21b52150c2a105b20a8a6e3c4c90ce614a26e2c04f010200226e1c5830e1e065c6e0c1ed017536fe13f81991ae614426dec1f1032e02b4386878f0dc136ee007800b022d36e600581189b6f138c02a81989b6b174433786428dc71e0c3714db380ce0da2672c06d19c936c61d184cb0a451abe35786a311ad047e01780750022028208dc11f0026046a30ec039030d185e06080e88acb187425386168ac3159425285609b5f13842874dad89b2063a6d5c40908e115e629a85789b53020c04e4da78ba2135430a4da5865e0a6a6d1c0c102313686252857898f331dc63d858518f1367e398877c9b3b00940e3817c9b3703040774d9981060282322c5d10c31190632084ab0c89365e27f81aa9aa30cac6a847298f2a1ca26cac63f0c7a0a6421b4d938106027a6c8c1410276027a6c7c3ef0bb536363a48d8b8f321e226c4c0830169317612e80e898b3317462c4d8784fe06626c2c05906b5360e381878b8f061e2a6c0c24505d935fe16a82e703c135f627d84ae98ab012c0268c549af715f43674d6986f635a22f3c5e7103a179440c45e78bce17a441c46ff80e61bfc3cc86d09af31ddc390c78f0e4135de2868d75832e35ce2be87729adf1e5c38e4d699ad235bc0394d7180e61d1c6b7c7970d9d34ee0098d3a9adb06bc10b4d6b895e1a0c2ebc5d708e135a638487470332189c1ad4d67807e0d526b2c4ef0a49358e3cb87469ac309fc4504d5f80ba01da6aec6830ba611c26adc253097200a40bf4d59896e0e2428746118c221a4a053c0c101d5028e051800d014d355e09c831f01f205626aac139064602ac0ad4d538c1a17f42574d51835e08c410e4d4f8d02121c30186968d2b1a7c34e892081e71a0434986950ba2133c25740ed81da003c0794d4d8066135c03fc26b031901f603f800b00f9352e01f83508d83002436086be8a7714ec1dc4c6580d610cc6784c5998b219646324c5d8cd6195462e4d4989960d3a6a3c59109ba14426a2c4b902f9350e14481a8881716dc05d4407880e102c2384d4189ea069a69fc4dd0b1a1442107c089041e02ca69ec62d093e143a69dc015016934e60b9848502d934de12682ec9a6b182c33d4d33848a0a72698c03f1a5f103c0774d2d8f2e1dca687c13b1a1d34ae060811c9a53010400b4d2789a20d3a692c3991a2927164e389c508e10f9e24c83e69a47136402083528e871da43a14d2182be045c00a80b29a3f16fc11e4d1d8f321bfa68dc15f0171346612882c49a2f0e7468ac4f306d1340606182ec8e0f057c68046c78d8e1c1a047c141011d07fe10281ff05d9344e3c1875e9a23022c05a4d0f88e20b5c0aa4d0d86da0ec2685c4f91a13140410c4d07802a0482682c32b0685340e36486f69a0302d4659c015022d1d66659875899ff14d42bb4cfd8a020da267dc4ff035133e6063811699ef030408b4cf581c6037400b4cf3835e0872678c4fd06d933be280836c99db14040d546db8f1e1b6a3aac7a70ea933ae241830d19d31a0434a4ce78f321cf2672c50103511b26364875899c71d0c3b4870499c30c146634cdf8e4a1e5437446ed89421bb439d4cdd8e7a1e643ba4cdb827a050405a479f8e4a1e543cf4cd989ee15da66bc1af04313356278852299a7128c31f452d889e2442295c52b094614b2668c4ab095a15da667c4a3094a15da3d0c6cb0f41333627b863e8f0b1b243c24ccb854a33261708220998f06bc0f34cc585a60882661c00d0169330603180b48edb0c5c3b64cbf8e6a1b9e3ce86e6997b096c65b4cbb80d60da265cc245196f06bc18482ec996b04dc23f81468edb0904141471b89aa0d522bfc6fd0afb1e5c38440bb8afa12a42bf40b98172004405d46cd8d9a1c6a35ec6bd0eda1282659c7870f511c5e3c3871699630fb420a479b8f3a1e6a657c7330de31e9c37846f98ed61be23d2c7a70f4932b618481e2995712843b986ed8f2e1db2365c6cb0dd932a629f82e708e1) (q (ReplayFast.packedGroup 6 0x4a465d8c209c7301ac219836a9c6b01841b44e2b881e0d52707c36f06d13826199816c9bbb37745a3807b1bef0dbc03e4ddd98860dfc03d47818f321e0236ec7970db937266b7822a977b02f40f6822a8f23057c08c478f801a38ba395c03500ed080e3d3872b059901ee03d820300c22d1c0358df88f130d0411f420b89e637da101c07b008a311462187890406017402f805b184230d45ef84ed0f1e082c210835b0e9e1da43878341059209ec0cd81ed03f638e411e478f89da19243388673189a312c2108df10b9e0a04715420b80be30d402d8bdf187207c4022805d184213b4005801108420d6c3a4874f0f321da439e870f033609ec14082c7189a13c47078c3f024a2fec1368c4b087a009c71b8bbc8407311403d8789188628c45178b470f1e30d42768dc90c9219c43398c4d1896173420f85cf0e9e1da43c8862d04f60a0434c8c211892377461c85b5025e2fec1a082c304ba099411e820b04060bb26e4cc4500f6310c3c78c3509da2d1c3c480451b8a018c5ef8ddd18723724097874f17f61da41a0879105960b24720826d04f63134625841f0b9e193c3164ddd80c62f7c0228e070e121e5c3678ddd00e537266218df1079e313462484f10b6a38d26e2cdf9168d361e2e8863c8f1f2d1c0348df88f131d7461d805d025630823aecc3b02662d1a3a5c4c70a6a16b42af44e980ea00c45fd8295824a308203dc295168e311403d841b89e60e841b444098c6e0a8203dc295168e311462184090c92396c3388673189a312c20f85cf083630847058c3500b237c43a487470f321e5c39e87890eba13a403d83a7187e13041ff85ed0d421142274c019006a10f461f441b89d2015c6e5874f0ed21e44316827b0502382220bc41708ae106a370c03100ed1b7e02c8d868d8b18dc21d440998860a545a38c451cb61b7c6108e0b186a0164276807d074e30fc03a800f003200c401786c517f62ef41ad84010e921d3c3a587990ed21e3c39e87910dc20d2c24f84091b760b240ab815f06822f7c61c808103e202b2204c27b051a102462646df824a3952361c6c30e951b1620e841f1b920472361c78f0dc202b235fc4ed00b202040f88dc50d8a1b0c35f87310ed21e643a8870f0dbe0d6c0cd81050159396e61d81311ca9396627885249caf119c23084349cab2fec729c03100e9394601780749c9f065c1168d6f9ade1c22726c2d3042d392e01780769c1f0e9c7074d079a0e02ca724c49d1c8f09f40cc4e4580760d4a715c74f1c5618b2721c26d0595390614682c89c7f099412e82ec9b0f37c46f18d869c7b00dc0a680a702da05d40b1c48102c6126a376c5310dd938ee13680ec9c7316d46244e37829a027a71ac5250a56132c1d64e33829a05b2717c15f0169389e1038d409c470a046e58e0d1bc7378c3a74e2182be362270dc4c7007637fe1cc83529bef132c7114643885211c2314c1ed016d10c63cc873d08790a56622829508611026329862c852b12743218c47052a31346ff8c35009610242798e1b0daa1da4387819703da1a6471942958c520a52321c2950976312c3398df68b9b01346f84295852a190c2e684f31c4d15be2ea82ec852b127432185cd052a30d4025856e852b38842e6429185220a5417645cd9c5e190c2e68e269c3f16ec29245cd9886013432184b1093a387c61a81331876173429285830b5a16ec6248c3903e6065c164870906661e5c38e822c9c673124718c5ad0af1190e62384bd187e349462186431c5f13d427884091869190e0268c470976312c70286d70e621d446f88c4d0ba2190a702c073026604a409780191b9a30ec6108bfb029a09b430b4643893a1b5c36a87310ed21d44387835b1c0a10742108643186938b61cc85268edf1e643b784a09c571da43c8478d8f2e1e32707c4cb0a5137ee207826d0c31359e04180b6839b00dc0a68085039a0272218cc451ace10c42798e0f026630ec3388c4d1bf630d402584eb1c361b543b4870f0332065c094812f04f607b46108bfb19ee057c5ef81f103f630e462485bb0af137ee2798dfa9c1f13cc7078e268adf386c36a87690e1e065c2b784f31c53131c2924e27989a131c29285ad1c4b1a646244d8789d6361a709c5350abd383e2798e21186a012c70d86d10f321cf40998c3b1c1e384a711c3990a4538862798e1f826630ec70ec28b03513796010834a8863359c6228de5186a10c420486298ce237da2b7c5ad0b7638746244431988615bc2048129086230822e6c28d1bf115be276804d00e61b4436b86d50f321cc43b4876f0ea21c3c1ad8e0d032e07b42e68c4d0c521284297856f189216b4277857a8b9b13b40cb81ed0b99385e20e8dfd84f604726f2cdff1889366e2d68cfe8b9b13c470284ad0b9a12842b78c490b5a15ea321c643053230826b3cc45188e37946fe8c35009604cc61d8e1b0da21e643c48e171b3619c43398c4d1896173c34485ed07ea0ffc2018c3f1ace2fea6cdc6d10f321cf46cd4e178da21e6439e86491b37385c68a8399187e00841a5843d0802383c1fa83c118962fec6268bbd04da0a0401b8d9b184138760f98c389c3701cc00c8021187e0e6470cc4cb06a5385e02586d10daa1e643b4873d0e1e06642758c4d1a2a0e6461f8e0f80420d2c21e84011c1e312c1368bfa9acf0e642658d669bfb13cc6fe4e158dce) (ReplayFast.packedGroup 6 0x389e030836698bb195c62e4a2d945628b42384ccb865e332a711c5ad0a4d387e004873a9ae735cc6df4e0d9b7e12dc015877519ce0d2a705c0511cd1378e27181969b7f12dc2864db59bc6310a6d5c67f0ba219f26cec4b50cc2144a6cac4d106a5363e2778cfe9ad308246a1c4fb034d34f613d811a9a4313cc1b54ced89d635a2654c4ff1b2931762718dbe989b00dc7364c4989c631223d3c4e31a791e762718e628f33018c690470780c61c1a3cbc68519511e5602d80748f0f01a46d5477f86fa39823b8c0471cd11db60258e068ed301547244765898e387a3b1c0591c451d860618c5c8c231a043084147826e051a0adc13902b5052609b8148829704dc0a54145826e051239cc2a90ed9057609c815c82b304e40ac4731871239ba37dc7390df51bbe39c86ee8daf1cc436b474f8ed21d3a299c7870a651d4e3c387528e4b1e5439246bb8f3a1aea396c7a70e591c9e3d387268db31e6436c40098f2e0022299c77f0a6512863b884a088a71d94229472d8ec2114a35dc76308a50b3639682cc80131aec0044c4b89f20d92621c0591c1917361bf85cc987f1a0c6c74c35897e3672610c0691a85083e032820e819704fc06545db8d06176a0aac13b02a914fe342853e8d271a0434946918d021a42347c6810d1d059609e81648d2f1a0434b477d80d21df23b5c4fd1c711b560348e0a89d30194713429580da33b203dc07b18860a5436a84e900ba014c3b54bdf87da10d203dcc210daa13a402e807b1cd6396a3c9c2510c2d1dae5ef878f00e901ee03d86d50ed60e6c61f836f186a138c274805d0f26395261dc3890f253086274807b0cd6195432f8c3b189a312c21984fd17f70a346da478389c61e0c0cc41eb80be081c0d341e583ca0b4c0f544e98daa2fec02f84e897f7308461a812517f6015414a86d5006239de03080748ecf1614284472f88a60b3439787669a630e246984e7589fa0da2738c06100ed39be0158d309cdb053407480150139391e0308deb89f20da214ace6f0daa01ec28282951842017403e8075006a0eaa14bc29702c2045a6f4c0311c5534b62708deb1a5a36ba14ac07b18860df414a812502561c247118bfb187612d425b8c4d1896371461f474789a23912384c4e11b5e1dcc3cb87090e8e37a40cc4e2b80ba01d265cc32f19711dae03e86d48e5f1dac3974295986a0a5436a8bfb1c4b00c470bc05f00e936ae0608daa9873094407742958daa30d402f8e171bf2313414a8c389c2f04c461d4dfb82be02ca6fcc05f1c391c4639887109bd71c243a381991c2e0d6a6d5c299023935d614282ec9a7b351c0f98d7499f700d403a4cc380b601da05bc00d016d31260f985911aed311e2d3850c968f01745a3429585120a5261cc1a909f638925a3c11d001e01d2518c5d10c8d1e4e0158d5919ba34c23c1cd730a1d1df614c8cfa8ef3330c03a475f85161d7627f81a48e7b06a40d3828503fd1b565a3807b072a000e5a38c47186a012c03d8c47186a138c3ae877d083a000c61c8b471cde36ac5fd8c4918421cf461f8a310ef21dec3c187690ebe1b541a087931bea05341fa81750926114239ec07b096e00846ac87750ef61e643b4873d0daa0d2c1fa8d3c9b8b19bc6fd4c47988e1d746fc8b469a6312dc6ea4c478eba1df420e8b4700f6141462183b309c201341ad87490e9e1e643b4873d0ef639840978c4b17f6311c6d78d59096230fc01f8e2a988f04bc5fd807b0c9219546268dfb187e12dc010844f069528c601f807b0a1e12c425a8c4b145f103c1ab477d968e01ec3ae8e6f1b8a28bc62684df14620304623806b1cd634ac61a827b0096066438887310efa34c2623c07b145e31342828c430766107c45b4a319bd62d1a517cdc51cde1d740018c39168e28c4517828d1b562fec0608d2b02360044005804500d601a40b08c43186a311c3c9814d18ba076404e4dab825e2d1a65fccbf066d31260948b46881b10346d54c4780f6138436b86d50e621da43be870f1bc214440cb8c470b0607b46244e0583f6065a6e6c58d0a19370e2718e469a330ccc68c4c498ada31246dec4f70af134f66fa87939b9a01ca0b1c0690532365a001cb4700f60e540b1841d1c0a310c3ae8e6d1bf230d42718129184201ac2198c4d0caa370c0978bfb0f2609ec67b815702be2f7c6de800300e51e4e27181990e221cc43be87931a79370e03d84e30dae1b5439887690efa14446a38dc3189137e67358df89cdf199403d4e0580f60e54270804d06b61d3c3a387690f2e1dec3678e611c0a312a0b1c07b168e0e540b1875d1cda04a4610806b1cd630d42718e6f0e221cc43be812f17f60304695828d189a1954698cd590a1e30fc25a8c4b04da34c2737c07b09c639bc738836c82c701ec5a3850518860ecc3ae807b072a22dc20f8c4d08423084146811b0886110445c8163116939ce210835a9ce3140427c8c351bb63122737c07b00da019c61a8e6917bd39b60258049186a3084735c28919c939a62718e069ccf019c1b64e65896e13742c8850c9cc7169c2884e61896a196c6d74dfb8ba213546fd4e1d89fe3872720c53708e138d60368cee9b3f1b5c6cf850c9bbb367c36b4c4589661674286407b988a3774279807b06de390471a8b468c8710bc3214e5f8daa08ac3b487229cbb13cc7074e41988a3774279807b06de))) (q (q (ReplayFast.packedGroup 6 0x329427984f5193e315c1e78bef079232841d183550b7e14ac3058eb5160a2c0c450806302be3b8413b82ed01ca33dc194816c9dc3091467c4edf899a114276ec4f30a4d3b46122829e9c7b13340c5803d1d9107660ec8e3c9a3f00145c5804b008e315c2748bee8ec30e2c768423f88021b0a0ecc5bf000a2e2c5828b031db2320c0978c1d068200dc0a68d1f047e05b43b0833103b13b660028133171537ee0318dfa9c7b38f476c4edb825a307276cc0051d762e2a450c191190630cc150827d11413b5e0028391171538f61a08005171604bc60e81291c7a30ca76ac0051716006400f818b189d3b4e45488bd0d6622fa768c4cb19313b3e273804b1d9b07ec765c0731af6065a764cec318393b1e2df823e9d8b0e746d94ec3800a04bc5c54ec1800a2e2c75e8ebf825230ca75ec00517161b5475dc13319053ae60918c3288a30dbc0028b8b06fe0e4464f8ca109e6114275bc0690fa53ad60028b8b04d23ace0978c1c9d6300145c581270246320c1348c1c8e7b3ac439e84a3031a062c12d81cb03fe0bb414381a29d63074c13181869d5f345c6504ead8a02069a754c00502522e2a027c263009d02de05b807686f316a41bc850c9d4f00cc0c54e9f804a06fc0be4e9189ae0632739c05f1ce53a1e1158d799af2144a22ac4550871392625183689c4b0c246634dc3899a062a689cd1d19a31dd42864711805a13146ea825300471d14363817e800b00146338023193e33446278711003200d4018802f193230745ec8371080206fc3614cd180661c423a8c0331c55008e011805d000a319c3888019006a00cc018802f1932313c60e8bd9080206fc3a881bf19a234546514cd187121b0a3a8c36f0d851c46715802283bb01440f884e31c9d013e0ee81868047013c64f806100463a42027ccd100fa30cc2108bef009e0014633836f1a26328c270835b0ea21c446e18e0718ad370e1b78c3308422fbc0278d13194613841ad874919ce017c6e18ca1074a32643988e531839370e1e58bee9a272fbc1d48ce387963282668c02317b21afe0178794874310841bb835a804730cc0118bef0d7e0e82371c03300ed0e8602d83a08d8713140be8ce306951afe35f86e3193d1afe6198359084210ec3f340239866020403e836f0d7e055c0118e53009e0014633806100be327c62b842109da07c4361835a8047008c61947d389ea13340d481a7031a32e40c546bf80fa0dbc0028c6718661b8c64f843b084204ac3e98c83024a03dc60e8cd10d7e389462b4cd1806200940138c4f193209a43a6c4d903191b8e1cd839f092732641de8ca0874301dc018802283d70b6c0f34005800a315c7248ca503d62fbc1d083cf193d11462df852680f300d41d28078883713640c543a187420e7c03e43a1800a315c7248ca503d62fbc1e68ca0800b07ac5f78005194601f41d483a119420ce61e58c9e833707540c5417380c2106a011c125183900162718df703d62fbc0288005183a05cc62780330336320c3358c3b193213640c581d517b202040118e2b186602fc6e1419b83d62fbc0028c1d1bee05cc627803309c614140288b0516063534653865f096a30ec3c18c9904f613640c5818d03a6072c12d82ed067219d4164417389c6014401484b902e6356c6a28c83037637bc3b9857d032e07b41a0823882e7138c68e87751bdd041e0bf8c4e800b00c40028e2b186500160188005193e018403b839b073e3a7a002c0311c2e315c2768ea700fa0dbc02b87510e221d34689807500260d0407a8359087610840f58bef009e00140cc849300fa0dbc018827b0592192422883f501f203ac0b387d2800b00c470b8c5709da3a9c03e836f00ae1d3c3bd87510e221d3437187490db20d0421081eb17de05cc0ba815719a2050c0a6858317b2001413d82c905861924290826d19463a1c65340058102013c083819b000a07b411c81bb012d3a9e0958c8299a300c470b8c5709da07ac5f7804f160a2c0c729807d00260dbc02b87510e2204ac6418341047a05d411f81ed066206bc187814d033608840f482ed04f63344134824e99f7016c73941eb80b63aa460e81eb194613a462b8cfb193200ac2008795001a00cc62784c500fa016c1b783a106963a9c64f4cfb806a0e9c03c41eb80b607ac67d8c9883d73aa460e81eb1d57199461d4ea980b6394a0f5c4db09c607ac62b4ea78c521cea752c01501dd3a8e1cf80769d4316346524e9f9942326403a802f1d3b0ef45ec4e919ca22f6261cc02d069605fc1fa8c389ae7138c6b94e73806601d26fec57d0c52310c00a8dfc8c5313b402c857d0c52065a6a1c2151a8514e61fa825101d9015e02b8e7283a3074429c8e909d370ca41a14e99875600d470b4e97836a12ba74ac4cf0cfd3a4e66e85128c5b108c3164e91810a06e2747ccdd0a113a3627784c70b5a1492745ccd10c8d3a26241868e9d0f12d42844e8589f20db26b9ce0b0b5235ca71cce0b0b5215f471c4e83829a03b2740c4b50cc2143a481c4c1069521ae435887301f2240a435c0fd01f621aa73fc2cf054939f601a8e189cf712ec34485f49cf313c433885289ce300d47384e6f805610f2736c4011c1939a602f80789cc7117c24d4e5b89e219b46c34e558496032a6f3cde706b5392602f8d689c731dcc289c513093a14426e1cdc30d821c2a38dc40f0e35) (ReplayFast.packedGroup 6 0x2c145818c83009e069467281a90426084464f8013001601a47708c33189e3aa4176825b049e129c0c6404f990600145c58583039613ec0238b0516060a241438285186606e40f68211033a0bb402780191dd6313c01c8041007a2f6464c8c1d01020e3405f80730d821b42775c019000a2e2c25c8ee1193e0da41b78eea809f320c0028b8b008e3aa464f836906de013c627801f09723bae03986d10da60a8c68e87210ef605fc116851304a20ccc32482ca809f00145c5804f04c62f640c3873d0376397a754c0051716011c7708c4f009e3aa45ec4ee189c20e0477041b9851230cc1428287039613ec0028b8b008e069c008800b00da327c1c084e10372313c770c01f039f12e462641b9960a2c0c0dc8ea917b2013c0e74ea989c200145c583810e7a36863678d1b9ac6015a0dcc1870316098c25281b905d932966198005024e2e2a3c7c1cb0b6a3682288c1cb041213ec5f781a700da327c1e5840b1941073625684a50c31072e68d8ea918661e3c0e68bd9000a2e2c3bd82a30e7a2fbc03181cb00963bbc62b41cb800a2e2c0e68bd90f1e1dec151873d17de1dcc65281cb194614446278dcd1dda319a6e6c4b909ba16446898e9e9a3732943c781cb1946144462784b909ba373239ec01b008e01ca288cea9186600145c58ca50a22315c025878f039a2f640e98bef1dc21b3c2be81cb1946378c0f68d1a8a233b847548c330396328c652800517162c1458180690a2216446338eeb1932010439e8eba8a233b84151877b0f1e32940e58ca309ba36fc2868511193212c425a866b0082329c03f8c829dc33aa4619800517163b84022804b008e315c5f78eef82be00145c5812f02663074641828919ed3b863c78005171607347704d3f8cca34fa776cea9186632940e58ca309ba15f43838d1b04f6081c0cc8c569dd71b44673878f000a2e2c0e68bd90036072c65184b71baa10f460e8ca71dd300f41388e9086ab01041aa4eb38092006c710c77b054601ca6c9c01b09ba163c626cd9f00e51e3e0e58ca3000a0e545c541cd8396328c0028b8b072a072c65181cd189e12e465284dd189a1e3c151877b1b9931360028b8b008a01240238c331c422fba3c7c78f000a01cc5c54261806e05346fa861707ea0944011834a839b00145c58eb3039a2fbc01c8d92839b00e43c78261039a319a130c0051716011c65281cb194613742c881f500e61b4c15187210ef608ac6df850d0376326425a8dad04e2329a0e6cb05160607540a681cd189a09bc1308eb105da30cc19e816102d93b560fd8de28f1f1e3c64f80051716007c0108c4f193213647228ee903aa3b52774cca50396328c650858f0b8a1faa0e7c1cf05d939161cb8e449dcf05340608ea184d203a23c7cca50396328c26e878f007600dc64c8c1d1cda072c7508ca28f1f32943c783cf17dd1e3e04180050f1e2e2a71bc7751b9936a60318e2e8f1f38dc75946b589960e8c72241cb800a2e2c6d48c9f06fe32946d48c9f09ca00145c5804d0396319c3c78c9909961ad462b81f30792065c650870f07460a8c7228ee180e6006c5ec46b58f1e32646528da9193e1ad40e58b05160601947728ee107923282772c0410fa53b8626583a31c8a2f646338c4f03ca06fc43e4ebd807e1c6a3c7cca51b52327c27280051716013435a81cb18ce2c04010807307921b443678ce71a3a15f46b18ddb06b6315c3c78c4f098a3a7c75cc34b08ea0fac1e2875308a51e3e032800517162c1458187d3007a307475c8065160a2c0c3c787d29b5300145c58da90092012c6198ebd18ad36a66d48ec89dbf00145c5801d098a37526d4c6b507ce3284033800517163b5c6d480211a4a32626d4c6b507ce32840338005171601cc36786d30afa1c8476f8da917b13b7e68a8399077a32626d4cca50396319c6ed8c570d6a019c2798da9034d376e2738dda9b5300dc0e58c67194a1ad41f38ca10b2e07b411581bb029a36a235ac1cb18ce32940028b8b17de3b7c2be86b51dc2315a771c14d006e0272770c3cd079e328464f806d1a2d3b7e76c8c831a3e00145c580470d9e01cc764836f000a2e2c7628ecd87163262762c4cb1c7b00fc1a94d1f800a2e2c00c801f003a313c60e88a1899a1d86134818c8d6b139c3b641d984aa0762295c127186511460358d1487cf13cc76241d389ce006c76641cb800a2e2c0e58ca10722074c3f141d9898605fa0e5c0051716072c3b084508397074c2df8005171622ec0e58c9907ce04bc0998c1d190600fc38d83410d1e22a435a88be839716fc0e58c4f000a2e2c0ec8bd90036131429587450d8e05f409981bb0f12320a295c1d30b7e14ac0028b8b03b22f6400d8ee083a722840e98ca0914307645ec8ca5077a228464c41d386de38f20e5c005171607645ec801b1a3e32942668edf039632640e984db09e613d464f8c57079e2fbc75a873b025e10f40998c1d194e320c01e826d03193b860028ee11715074e26681d3194216fc29381d319423b7c71ec39d1c7a327a770c43d0266329c3398c829d6b15f46b1819700ae07b468d8c329c7b329427285bf000a2e2c0ec8bd90036347c03986cf079e15f45f784e918ae1fac2b6819683a7072c64c81d91d39072e76f84cd194a072c0e98ca10fc622861cc83c9193d074e2df83a30a4d072e2668041031a3b7c71e81cb03a6)) (q (ReplayFast.packedGroup 6 0x159c0028b8b1602041c62b804b0406313c00f87090e36019c03986d10d9e34742be83fd0f1e359c5ec84931946138c25c8d451bc606640bf81c5037a0b36120831d03fa1c5c16644938396013c38d83fd00ce359c5ec83e5073a0e64249478f8e1200145c581cb009e041c62b804b0406313c00f80730da2347438d83e50f1e2f6474f826f098a328c1cc8c988f1f0ff4027871b00ce359a3b4c4e3097216a428643fd8e1200145c581cb009e041c62b804b0406313c00f80730d9e15f43688d1d19ce1c6c1f281ed041a378c0cb8c671946127474f839902fa2f6464c81bb01063aa47718c1c87d713b400f804b00e61b443678ce71a3a15f46b1834b02fa05fc621819706b60fac1fe82f704820c740d6872e8e37327c1018c4f0396013c0838c5709da1c240028b8b003e012c0398eb50d9d1c4e27785b3199e149a384c04f039600145c5836f07ca0dfc64f43e580ce37aa101c1cb000a2e2c10183e506de37ac64f838106f6328c65084ef099a3b5a1f2cec3183a3ba465380051716072c027810718ae0f9465184b509c600f432f850f0eea339c7088c9909b206341348eba87cb00f40028b8b11423aea11dc4051205080e0028b8b0396013c0838c570096002c0338063193e30cc1018ca30702048c7588c1d031a3ba42588ca70cb61c22101c04f00c630cc00584cd1d620632083c0651a85013e1f28203000a2e2c5f780470e363264010807305461dec367857d009e315c11d8e070332319c13d8713194612dc2878649020e0d04162410787ca080c0028b8b17de011c38d8c99004201cc3688d1d1d92094413481068e27013c62b800517162fbc02382030e36326401080730d9e15f411d819904f60f943688d1d19ce3b2461c8713189e0b1c262825102fd08ee1f28203000a2e2c5f780470e36326401080730da234746738ec9009e315c24e84e3194630e4627817f04a208ec1638713800a2e2c0108673087a329a11dc49d000a2e2c38d8c990042080c5f7804700e61b4468e83e51d92013c62b84e3194630e4627817d0376136c367857d039609ec0c981ed03e2319c2da823b0f1e0afc29243e5840600145c58bef008e1c6c64c802100e61b446738ec9009e315c3b483e5093a13b4271834b193e328c1fa806b1bea2f641de8eae87cb0f946418203000a2e2c5f780470e363264010807305461dec367857d009e315c0e58e07032e319c0f6871309c619ac6ac4769994a320a389cca30b6a08f21f2cc830e26080c0028b8b17de011c38d8c99004201cc36987211d92072c0a6816b17b20ef465083e50b6e38046334713840600145c58bef008e1c6c64c802100e61b4468e8ce71d921c4c01e8c4f098a14e61a5853902fd1c4e101800517162fbc023871b1932008403986d11a3a339c7648713024e30cc06080a7160a0fd4627834b04e213046534713840600145c58bef008e1c6c64c802100e61b3c2be86d119ce3b240278c5701da185c1fa8c330ed20d2a101c00517161c6c76641f98102064c05680ff0d8107de25c801f09c6011c36886cf1a3a15f46a2817f0ee2378c0cc824105ee07dc0fc82030e26072238dc71b17b2338c75f8ca299c700145c5839519c61c6c5ec8ec9007e00145c58bef008e01cc0948133003e30cc6418ee7189d338e0278c57000a2e2c5f780470d9e0a8c2be877b19c6328c27183951bde066468f8d2f19053afe5f7800517161ad465083cb193e0e6468a806b1d7d37be151877b009e315c0028b8b09c60e546f7471b9d9200fc0278c5717de00145c58ce31946138c760871b194e12d41ca865f0e7a37742874ec1809e315c0028b8b19c6328c2718bef06de1cf4367857d008e0664151877b1a5e3b046414d2f809e315c2718ec9007e09f43358c330a1e030425c84b5189e329c1388d2e9d83013c62b800517162fbc6718ca309c61cf4151877b1a3e37ba671cbef1d82327c76c83a319c53b667628ec89daf16cc2934ec19d92132c01f8dfe9d5300741c58dd49d3b00e40c5425384a605e2700c583009e315c5f781f11c01347e25884b9096a313c653804100fd0d5626c8354809f013c7608ca2987300f44504b05898a30e2288c5d5049d013e027851118ce169c3f5452b834e32e40d4431580760d4215ac5a70a2509be25c8e9e8427136402083568373021c29d404f8b062fbc2888c67039613ec0278ca30b6632840dc81a70ae609bc62782b51932084c5ec81e504cf06fc3ec42138396132c6be8b0516063b6464184fb037206a414281a70426084417681ed1a3e00145c5804700763b5c03986d30e4208ac11681bb0666054419c8c3f1aa6099c18a433989960d5a15ac00517162c145818ed91906072c27d81b903520a140d3821304220bb468f8047070e131403986d119ce34741a583bd02fe0fd45ec825102a20ad40768c1c856b00145c583871dbd09be5828b0319421f4c77280391d3a32620dcc06d0671013e2c180051716072c27d8047009e14ac0d381ed0372313c00f84b91dc2327c1b4836f00e61b4436982a31a3a1c843bd817f045a0ad428941b9800a2e2c0dc803d1db506e60e584fb034e084c0d482a7000a2e2c0dc82d1053e04b460e814f04de185a295c005171601a429541b9839613ec0028b8b160a2c0c109821105da049c6198069051e06a2027c0051716160c0e584fb008e) (ReplayFast.packedGroup 6 0x12fe25f859d09c20df42d1440385aa0b9c0f38eef1dd6033c0d581c308061b6c6f5894b07823c244a384bf007e30d468e87750e86254c2ce84e106fa14323a1c45d08d6352444384148db73bbc77580cf0356100c1e0836f1e12251c25f83a3072e254c4a5859d09c2168e6898c3488070efc4a741ab803224a401a8033006225fc776897112d605dc4c58ef312d625fc22e846b075216cc68b8983082616841b88401122105de6a287050e8634c2067ceeb1dde006406781ab130613e42d1898b0b3a12cc36d8eed12e2100c0bb8d1d06d21dd41b783970a2625fc22786c28db700f4097896a8b47033c0d58983027e050468b84031a523bca201c0cf130e168c7778019027604f47768971097e05dc38087211c1208ba0d5c0cf1dde0dfc00c804d00e61b446738d1d035625c425f8176835704fc0a08d29007a25fc4b584bd1d5105de776817d12e1033e7758eef003205dc20181ab019e1b6c3d8ccdb137d1b6e026859d09660e042708c4c819f01340e1801901021ec41e08aab008200fc51989e9186a1bf438080090db6033c04b47b18b3a12cc1c084e11b3e1cf20d5c7b103862b0c2ce887b0e161c7c11581ed109a00fc4f08ef7136e382c5238123025a13ec0d58a0b05122a2a43dc46f027e119422e846b0282347461a8a2d1a5221361e08aa28f6313e41b4836f072e1ec466d884c8f63070c1e087b1155607b42ce822b0e7a0a8c391484d878226ca3d8c04707822aac3d881f11bc635ec39e47b1834e290a201c17703863bbc16a82e703ce0efc7798ad70082167403d826f0dfa1c04390822b03da3bdc4dd80470f6105de0e18eeb1dde006416a82e703ce04ec171887b02ee12fc74f86fd110a100c473804d09260dd41bd8aa715c600fc13c89e504ae213404980cf0011239e25f8e9f0dfa070c16a82e703ce353c1b788e70f63006409d87b1077e3bcc049803f0012033c4f248e7808e0efc4734d4f897e3a7c38282a30e7a0efc77989bb157e0e641f2440390f612fc74f870505463bac7778019028204f468b840309261cf4026804b11c726dc7858a46880722141bf82d503860b9c0f38acf02ee0b5422e82e308d60e2c551803f04f2278420a82570806238a477c37f07222afa442c4bf00320b5417381e7077e221401f88ef06de0e8c1cc8493009a2afa477c3bf0386221c09789e491cf26ec1f28abe910f352427782d505ba16cc6d886731a9e0d0c2d088ef0d46239a442c3c1099212fc27781c305aa0b7477985b3110a148c3398343150e168419a88e6910b0dbc1ce8493009a2a8a43dc1c31dd60b5417381e710f6168444285b3077e01ea43dc1c31dd60b5417381e7027e11740a08d29099a21ec7878ee50d2e221c77985450b662212787c3c1150d21ee0e182d505ba0a9c1a1833510f53c360a0813d1e17085405e4f099e12010401a89389e13251c0198a289dd70b9c16e8eeb1e0f336c10e4f05851236ea781c13f027a04b40918a2713f63c0614481169dfb02cc4964eeb85aa0b9c0f38eeb1df93bfe0fa822a9dfb3bb43ec4efb817a2712775c13f028234a47758ab307822652775c141027e34a4777803d00660b5417381e70b163bf44bf892912d612f477d8973034e136c27a8eeb13153bf60e187d89adf07cc273804b045635bc0cb4efb83e6139c02581970e16339c7544eed9df63bb44c84efb837e070c51a4ef99df207d40f88a569df311bc232845d08d6269c0f989c49def050409e80bc9dcf0f2c7734ef59af601ca779cef3077e0eec4bf4ef3930e0f045534ef199b6085a777c13f0282005a776c1c112e13bae0a0813f1a5225fc019803d125225ac1c68e0d080a266426b812d1dca25ea773ccdb12cd1846243830d0c213b9613581889dc702540a4473789a2133c20847298626122c7608ce90bee3b62088c7290e6d042e0858111002d3b7e1f68412831f09c40c74edb8366087276cc5530a9a12ba307c5ff0c1e12ba76bc4ab09461862766c3b5075a13cc1b64ec988ce118421c4e138b5e384a761c4890c063b0618986929c5b122c716421f895a186a0c7c4d7031d086e10f82db04353afe2418ce89d770fcc0654eb5860e33a2758c45708711b36269818a83fb07f436683d29d5f0a240348cf69d1717641fe47158e2a07f238cc4d303111c5637c871882973a2c3d0814a8d971c54365814a9d17152423d868a9c5b0c4c6744e018c0a1a4a6f7c19d1b49153e2aa854f095d32661888c989a87091413b4d2f8622347e24186928deb1ca437a4c9989063262683c4d506a5338e032821c994f02ac0ae4ca583c2328e269818c99430fb421b4c9f80ca005a64cc55719d1320e68183d28eb713dc74546fb89fa0d92212c0ab0ae20f4c3ab875b0d921aec37d87a902ba109434d47598eb20f42633c0d3028d1e7e3cf825898af0fb42084c4f85b6078a3acc7590d3530ce195821c983b2c140a54bef999e2f6627785268d9b1b343ad4b8b878a2c163a986ea9603135c0c44903877211c2450c4150822219e01f8d94908b219c04a88448f1f01ac1b3471b898a3a7a38bc4cb1c59054e01b80f10276054c238470989da065a249c6ff1d3d0ff6061824e859b018c683420381fa310a0e5c4b9003e1b443678d1d0afa35140bf8de305ee06b402741c5803e1bfc137404f89c6012c6f182cd0331001602780a90396)))) (q (q (q (ReplayFast.packedGroup 6 0x7841338a32856b09bc0bb82b51e1e262c57789531e0e3c743828a4f0096376c3858d1d1dde00fc01e8aab0e3628ca382c13f0282140400b803f007a2aac519871b0e0a0a8c3d88e0f0e793c761378f0f12a63c6609789e89e0f09bc78782b505ce0b745618f071e313c6e7828a129e3309bc78782b515de050409e83cf017a26fa78bca57148e3c561e789a69e27086477b4f11803600844bf4f0f856a336c0bb82e705ba08743ed8d411df13c2e2ca88f49de708740d34cd98afe065a15ac0cf0a6a16bc77082b498ab0dfc1c58aa290ab007c00d8970856b033c42a8e2f04de05dc4c589531556006c15a8a330e36131438282a318aa124c39e804b137e3c345274c5586de0dd46f58ac2856b254c2d784d3056a336426d84f909f6315452780730d9e336c7794cd98a6a16bc2698cd90ab9063e01e818e9de715f43b689be99b30b5422e81890c1f183c3494855819e09bc17382d503c22154779898b0a6a16bc26982b5003633642d7853515ea35c47548ac29ae301346b885cc9e0316bc2bc4ef391fe033a770c4ef0aed23fe27785af19fd21560bb826f019e16bc16a82e703c2134c0a0813f1a520b7422e846b128e254c2778d17002e00f40c089310826149420088550ce20d0c4a18335115521564a5813b08ca11ac4b18435083e23fc06988548e03046414f42b5828204fc694836f1bd60ad45ec8952856b0dbc15a837517b22b0a15ac36f17b22aaa137c0cf05ce04fc16a8141056a09bc3808d091a5207847174d0986de37ac1ca894b06e6251a380c2b5072a0e3c4a7426f856a0e5477082b506de05dc494895b127216440df826f0e021c8477f892d1a123bae1be894a9dc30ad409f81411a520e54757c389128d342617382dd028204f405e8d091b653aa627c85769c7725fc717c4d11c2538265518a27145137361e58cdb1365353e2568562989b25c44c18a27809a3b824d7c05918910ad60bb813f028226bc15a8929128e34a449c826f1b9a34744ad87750cca050409f8d29127212e42898daf0b52252c626894e856b05dc3328a2712fe0ad400d877b054601cc0998129009a012c5438a07154639ac5214a2782ee033c173813f05aa04ec0a08d2903c2289c4b884b9003e353c3ba8d1d02fe0944094812f12de25ac30bc03f0c2d353e0a0813f1a5225c425c85131a8e36bc2d489951306261c626c3971bd5289e513826f1a3a353a513c141027e34a42688a2705461dec2898d470b5228dc709807a944f006c09f813d00e604cc094804b144e27ec7808a22935f05dc33289ae943b01341ad49af935e0a8c3bd82b4935f382462689af19ce353a4d7c021096e0504398834b087a0fd450e897b0e7a04a44d78e2f140528760398a1d009604ec52d8e3b13a1287609d813d00e604a40268ea91d5e03b41368a1c9d53278473589ca9d3f04fc09d803d01d5382662689291286382426f84e312c6387449d4e09804e12dc09f813b0a1e30ec3ba893119ce34741a5843d0e360fd44af893904da00f40784c4d989a353e3ba82b4989b04fc0a08ce71a3a1cc4099892912621c6c49c803d002d2b8e29a8d7c82ef05dc16a813b05ba04f41a1816c82ef05dc539813f027a313408b827b05120a3451e8a831dde353c53f86550f0634c40258775127e339c5714db19c060652626cc4d1ddd367e6ca8a669a9f0e541c4893f006a299a626c9ff189a00c409289d4989b31344ff4d3189be19542874c4d825224fa571c0350062299c39889d494ff12dc25c8a67008228920bbc13f028205dc00b48858c061a4a43dc2bf02d921361c586d10d9e339c6b18e110b9a29fc3368a828b4712a42b14177819e131c17382d502ee16b429a85a3127e00cc3a1c1e10abd168e0bb84ef019e131c29a84af0e86299c4bb838b109a345c53585a3025e22144ea45a3809a0e2c36886cf19ce358c7088df114fe174454141778e86299c4bb81770e86299c43d893f071629ec00c80cf098e25dc17382d50b72168c01e81e1144a131444286d119ce3474708834b02fe29fc1fa82510abe12b430c866d11cf1a645414885827e1194235813d0e7a26ac099812907ce298c4ff879119ee0a3421a45a38b4621ee3a18a67019e131c22e846b00622754209840110f616e41d48885110f13d4293488594f60b9c16e8a3d04323bdc4d581fb101521ee3a1884d94ce25dc0bbc3bd14dd033e77780cf02ee299c3a1c035127e00fc20145a3927e100e09789d4847f04b45314177819e25dc1e08a76819f3bbc00c82d505ce079c067899108062abc2d18957006600c47768a3513da08fc3a183bd15b60ea40bb8aea8e872b1c1b887f8847f033c7778403155e168c4ab8991047e37ac1cf83bd15b508fe0678eef0b46255c0198a351dda100c557899115f21c6c3808721047e2bac2c88eff19b6270211fc0cf1dde168c4ab8033146a100c55780191dda00c44f68e5d047d168e0678eef08062abc00c89910b4628d436dc03d0355168e38d870505461b6c57585a3158e01341ba80728db71c6c38282a3071a1cf40398dcd1382012c57c8ef7042a294a2d1c71b0e0a0a8c72e873d077a27041f38ada897f06ac4ab4403806a255c01f81ab825e27b2067ceef1dd6033c0d58403006a168c1e08f091de60ea41cf8aab097e2a8a2d1c1ab078200d47848ef31bd62a8c25f87131555) (ReplayFast.packedGroup 6 0x114232846b1b92256c2d68437084220ea6e4c1f31b92376a5fdc4ef1c452b9e0bb860f125a24a457381ed17b12b9e496893f12a6019449d804500ce252c27681970e1a1c84573895700161e742d3c5a704552f6609e80b88c1f24a449f817700160b9c16e80a90c1e252c036893b042e07c45fd89531c161c343908ae712ae1e745ec822a97f724fc0bb860f129601b403582dd01520b9c10b893b03e2380c49a892900160b545fd879d10f237340f04e03926a24ec16e82e312860a6c13e88889b9b30e4092893097f724fc0bb860f129601b449d81f105ba02a4173821712520b540f38957038621e25ecc5830b22256c27c857895cf070c2ce822a90cb02ac42c479d83762b9a307c60f0796253a307c1770f3a24ec0348935084211942358359086e24a449f82e705aa04f430781ed03ea256c40681e712ae070c0558864901b13ec78047fd8a6a13ec16e82e3098e383c7468d7d0c620a7a307c1770f3a24ec034893508ca11ac1ac8437101a183c3fe48eb898e149a3fec421125224fc17382d503ce255c0e187fc8c1f0b9c05482dd043a05dc0348929127e002c30788eb15cf06fc366893891d738bc4a38371126a1084232846b06b210dc475874b0761183e17380a905ba08742d7853502ee068400582d508ba0784269818d0c1e156a406c17700d224d4210846508d60d6421b880c8f3b0d640548177032201bc16e82e7042e24fc0f884ed12520114703870f0afa0f2c1e7874f0ee6253c4ad8bd906b637c420e896309ee2b9c4a9877f12be2fec4a186670f392b9e27b85b315ce15e447a85a112ad2f661be89530b6602ea573c3a30b66251c2bc83c112ad2a9e094896e92ff04fc09d801d10aa3a844b547058b662f62133c1ed017105e609489fe82ef033c0bc870102ee134401a83a506a505de16a82e702f225fc01981e10e0a05dc553803115ce099c4b54ae788d611740188413097200cc00c813b15ce094c39884010e8a212c36380d302fd2b9e09d887f01aa211a553c031006601c422e846b1e12273c20984010fc925fe03a81788e0b25fc4c5817902ee0b9c09f82d50282005c019870492ff1c040bc8177019e0b9c16a82dd098e16e41d4852709de13d4777821900663bdc0f08ef9111e21e42b48995037e28da440c4b91a251c8e4c581bf1465094e129897e8e3f11bc232845d08d6260c0df8a2c8e3704fc0a08035002d1c06232813b08ba04f424d816e86f71eec04a87f8856b1ebc04a87d884df0b9c16e8f1284a706fc514417985ce0b740a0813d056a1c6c0bc8abf0e3e2b7c1298219017a0f3c4dd4253856a05e44a7871b1e3205dc4c3826f06f60b9c16a870103c201ec0df8abf027e11942358141002e094c36a8e1d087e283c57384271101094e03d8abf009a2a3c47781bf00e6124c36884c51a3a2a9c1298f1e8e0305dc15a826f0e360dec0bc894f157e3c6427a871f15be1394026813f028234a455381a906ea01cc3678d63143a107439187010efa015c5074701827e0b74171813d0e011c8e36a8e1d141e372c573471f819e05dc13782b50e360dec0bc82e705aa1d2c0f084ef1c1e050409f8017129e00f478341798e3605e438f83bd1dce260a38fcdcd154505e677d8f1907b60f5c0bb82b504de1c6c1bd80cf08de0b9c09f82d508ca117423581411a5207843a58ecd1cbe28b456581bf1c061c7c39186d91a3a0a8c0bc8073000e025c00b80d3007e278272fc46f08ca11742358141027a01341e483cb146e27140df80bd00e607b472f4ecd9d9a260a78cc13f028221546948f109df705dc13782b50e360dec06782e7027e0b540a0892912960ef44a38d2903c21d2c1e4895a9c07050409e85971dfe08ac70189b69d9b0f244ca4e5d8a6a13bc2d685769a4b11bc173846505ba11742358141027a086477d4bbd99b6271256bca37153630e44f8437b9316254c56b8ac3009a0dec00d813f028204f41de8aab1a5228cc0df80730da61c841e583db177a26fa38dc26f0e36254c6928141027e005c01f8f189a4b09bc15a871b1556262c1de8ad69a4317dc2ed471b8e360ad4232846b1a4a39747358e1d08723b346904f2187160e445534e5d856a0b5416e834308ba119424d813b027a05c246fc133150d1ec609989d88e871c8419a822e8e371ec472e82b50e36253c494813f02821d0c6948f208e87033c3d888df0b5a14d426382e705aa1d0a46fc71b12760ad449487b102ee0b9c09f82d505ba050410c895b03e63c94694839903c224e40df88de9e4b253c4948f21877a251a707c4c705c611ac29a8e8d095e19cc33885da8e3705dc3d884f3019e131c38d897300963c847078f1112fe01cc36886cf19ce15f46ed89950a6a16b42ad843d095e26642fb8e8c9c1f3c8438d8973009605dc09f81411a52383c42a89951e4701cc6bd8dda9e431c6c15a8391130d1c6e3d88e5d0e35383e3d884f31c1e033a78fc03f13c93c1e4f2812d151d1c6e0bb82b50f6213cc06784c705aa1174783871b0a6a16b42ad84af1d1a3c762fb86928e37006c38d804b00e61b3c2be8ddb15be0ef4559471b8e36050409f8017007a3c3e09789d08e371c6c52583bd14851c6e00d804b00e61b443678d1d0afa376c51b871b15653c1e69287b09c1f16b438b47b1856a09bc0bb82e7027e0b540a0898b15ae0ef45558d290e0b)) (q (ReplayFast.packedGroup 6 0x19c173806d042e024c29a84f90af61e4e2d787008a7300e429c471785ce0b743af8ce31c39082610488e714f5082627a8e0e834b13d46b4820900d21ff40d246ff808202ca36dc0bd12591696549812d13d115fe2dd84f511d514e626981df03150fae2dd84c70abd06062dd84c71db903c616a845d0ac2157c2678692819f13dc2bd40b383ae1b32049c0b301262b6c0678957073e2b1c1d48aeb09c2060455780f1146a13141b7813f027a0fac39d8ce71ac61dd402b8d311b5e285c581866b00ba2a5c146811687d702cc067895703022abc0788a35098a00b41b7813f02760d2c6ea83f513da00c407540cf9b6e02cc0678181158e2abc0788a35098a00b41b7813507d635c4529877d160509860318cda819f060455780f1146a131401680b306de04ec09e812f13da04a40998a17152e05b403582610682033a25fcce71a3a14e2078c0f100661b6c4ab40f18166024c56d857f15d60ea44ab84bf187203c225fc0b30afe2bac0498adb075212fa2bfc18108ba11ac2d284111d3e024c56d80b30afe255c0c08aaf073e2b1c27084b706de04fc0a089ed0056375439d8d6300ae285c02e80168b4b15fc4ab8d4d152e169409889ec8b4b04fc09d827101d115fe09f81410afe2b1c00b806b1b6d15fe05980710a0a06041ac83b0874307b41d041ab809a008403986d10d9e339c6b18eb9143906062d2809315b602cc1d289570356060451a804101262b6c05983a512ae04fc09d813301d209a454b4181830227b401f809315b602cc1d28957003606044f683a315d612e41cb8ac706de04ec2bf8afd0efe1dd47598d1d142e1e4c0bf457f830227b409f813b081e03aa0c0c09315b602cc1d2812f12ad02ce3f180b30302285c02e806b0afd060609481808b4b0b344c8457f958e0dfc4ab43a18afa065a07fc0ff0d9d060603e895681e304cc54b40d184a203c2059c0b315d615fc5578389074226440598aeb0afe2abc7778cdb1382020425b802705ce0b5409d85a512ae0dec3dd81e9007a06044f6881701b203441a580471c3d1696777857f155e11741d0899105ce0b5409d846b006200cc20989ed03d21004429809511d115fe2bf895700ee00d44ab857f85ce0e8416a8141027e34a40f4899101662bac09d839506f513ae04a87f289d315fc0be43a18276050404f802f006e12fa166c03b1b21040e17382d50276050404f80a30072078a059c09315b6345c5638cdb13820f3c3898af8812702cc4e084eb059a024c4c8803b02060184777410392ae0e441668093132200ec274839914a6255c1d080b31382011c0818a35003e04d40398ecf03ee2be457584f90b6a1c5a274c0b309d627021d0c14101262644166803b02760b9c08182d503c602921ccc13f028201b400b42cd955e02cc4e08103146a024c4c881931b2206ec0178957070e011c0e5c4c5005a1bfc0be40b3820628d40498991028204f40e58a77032606ec1cc8067059a02cc55781ed041a081c01684c51b222be4529802f09ce255c0258cd902f90e660e58a77027a0e6410680b887332b1c1e48af8859b024c4c8803b027e050403380168397040c049899105ce0b5411181e3032704ec05141038126264401c8d90812702440c989c10732024c1d08a528127072c2d289570326270409f8141012634a476640938036012c03986cf1ac615f4368813b027a019c0318ac7142e13b4621835b020a040c42180930d81072e2d289570036064c09a8a35059a2bac1c984b909d2294c0258d9300e607140e544e98326270404883a1828204f403280cf040e02ca05ec20701790b360c989c101220b3452984e900ca05da166c3bd155e0e64173809105aa07a416643998b4a0e444ab42cd8b4a255c025801b0326270409d80730d9e15f46b1837b027a0e6456384ed18860e841ad819704f6285c20e81ed05991c6e02580728b4b064c72f89c08327064c4ab83cb158e3b34030871a832702440c985a502ee01b42754db78252285a2d2c1930b4a0f3457c4d7b9cd601b42808e1d08720db22d2c209186a13ae1e58ac683270e4439e8d7b0102011c52983cd15f2064c50b801b0e7a1b3c07f83cb03e22b1c53b84f90b4a36dc2758aea8b4b006c13e8a971dce2bac1de8aaf1dee28d42d28eac9def1174235804109b2084c03fc07f031a09a420a4ee789f213ae2da87171d99064e529804707221cf436783cb158e13ac2be819904f6064a275c4e309d62bac581876b07323b361de8aae832704fc09e83cb158e01ac08b40ff8dba15f40c980ad01fe0022756c39309c6073a750c0671ded3a36259850c817b050409e80650179397e02d8cda9c5f29bc56f8ddb1495388e0948a1a9c0704143158a209b9b20ec1e68c4d87962b2a61ac06d1d592b9e3f786a30fc120ee237846508ba11ac4dd89c5079226da3cec13d0f8611bc173846505ba1174235821d0fb602ac4d589bb138a3be41e4806d136d05be09d813d02dd1bf6626898a8c1f05dc005893f0c1e24b40328ae705aa0b9c3ce81e712ae24a40e18067129624ec0318935027a21646e18939186a1bf42be80f918851e7649f879d107616544ad483b95ce05dc307892d1b9a018c49a806512760b741718943053609f43ef479d82ee24a449f800b0f3a20ea6e6c4ef1c1d20ee57381770c1e24b4031893500ca24ec033894b127e) (ReplayFast.packedGroup 6 0xd5c05281bb03be273c511840f1472197c71c8e8703a607b475041938a7228a2037c009012601bc29a81ab032600646c841938276050404f8193007200ec005809108de119422e846b0376089c6738d1d1a8a28b40e78a28844f089c3688072844f050409e804d0096011c47141cf826a013427080730d9e0a8c6b1877b06f20d6a0d5c09302760504535804d09c2040403986d1054634743bd81ab014a29fc286858301e106ae04981bb03be3514512410182760504080406f801204fc09d813d00de06ac1338227159613742c881cf1cca12dc3ba877b19ce0a8c1a5807307ea01140248a0b022e0a24545812d1be627820e7c093027e0504551803b002e094c02281ce844f024c09d8141009a138403986d10d9e0a8c6738d1d1ac61dec1ad83a10af6089c6a281bb01490de627083788af71384048813500762acc1bcc4b706f23ae21d0c5911cca364401d80391c11099e049813f0282006400f822704a60f3c64f81d284a711bc09d846508ba11ac0a080cf1459089e09d8141019e28da0e9c13b0282033c4d241ab80de06ac3914101803204020d5c06519b501be17382dd043201bc5358a7b079e2f644d54101803e2894067c1df014901be037804b0012024409a80cf1b22002c00c803900e628dc0fb8d24819f012c09d81410b22376c6e4870f03760a8c0398019014901be0048093147a291c52b8591144e14e4511400982ee01140e9800900ca018c0378253019e04044b98a4713fa006c2708da100e504060bb800900ca01bc0e98253019e018c0d58f11003600744bb898312de04044ca896b135e049c25a897b1b8a26620d5c17700c6011403986cf0afa378c0d581f302f106ae0bb80631c45033e0bb804514e6262c5278aef00363c8a037c1d304a6002403780930a6a05dc031806503a601140d582271306291c505801b00e61b3c2be8de31ba207b40678ad2844f05dc02281d30012019403180930a6a01bc0d58aa7027a006c03986cf0afa358c38f89fd04ce378a0d5cac31316293c509801b09da1d8c0398af50d9e0e84067406f812614d40bb800900c601940e980450b0616bc0d5822700de0dfc3f181d300e20eca113c58303a601c4049813b095e13442698555075e094c1bd86fc8357024c2d7858309ee06ac5618983148e282c55f8ad300360e4c77a8dd08357040400d81ab06fe293c509876315e906ae1c080730d9e0a8c6b1877b0a2606ac4fe8a0f19da28820d5c4db00ad04064c5896f12e626741c0876280df2b0c4c18a4714162afc00d839300e61b3c151857d0ef637442898ad30cb61744567400983a600240378ac3136e29ac4c1809303561cf4367857d1c16291c369872109a605dc00581010a6a13ec2bd87008203260c4db8acb020206ae1b7838d1a462a8a080c59103ea024c269873d0da61c840d5822a80df00240e98177008a002c080838109c201bc0348227003601cc36786d31ac61c842d380571345169e0bb80690126134c00583cb079e1c7c4ff8a0f143614d427d857b8b5e15ec0f6818b0376169a38fc4e100ad089e270838112ce25bc6d0896f0f760716093897a80df13841c08177008a024c17382dd042e01bc00d897712ce25cc3b883cf07961c3c4ca89870e9e14d42d7835b019e107c4ce406f80e205dc03784e10702011409e80730d9e15f46b1835b083a071411389a6838b0e042708177008a01cc3678d6306b610742be82dd05ce085c038806f027a071451e82279a7a310a0e2c3cb0126382c78b8a4b0b5e02ea080c177008a29cc4c589bf00360dfc03986cf0afa04045098069149e13b43b64101812629cc4df898b02ee0f3c577800903a601c407a806f09f604040f687930af10406049800b06fe0f3c57784fb008a134c08081ab8376062a080c0930a6a006c16a845d00e61b3c3698d630e42372c1158af50b0603cc2ad400983a605dc02282e705ba04f46bf885504a601cc36886cf1a3a358c38f822703da085c10e8069001229cc519898b137e284c24981bf01021b0424e885902020d6a004c177008a215403986cf0dba358c6bf84e106b606ac4d2897113f602040568101001106ae0bb804500e61b3c6b184e106b61b7436881ab135625dc4ff80810d82040405641ab8972289c2708093026a07142d481ab1c76261a38fcac314d61c7c6a28a2a84a70dfc1ca8ac2844f35fc0e9813d04a61c8c113837f0e3e26dc4328878844f074c129846f08ca117423587db044e2644516422782ee011442a80730da2347439189c10ada089c6a28aee938335fc0bb8045027a1bf40e281bf10ca26fa4c8c9a5079e28da391ca6b13560f3c53d42538e0235fc04985350b5e15ec2518e1283a71c040bb806d03a60b7403382e7042e0114005809310861ff41298a4f144628f44b9872314851ff61cb8d9484a705dc022825314f62bbc51b899515661c8e1c681c484a721546bf8177008a25fc38782a300e61ff40fd88791322094c1c68722932329cc1c68a6692ff139c6ed819703f626aa4abca4f14ae399452148e7872e348a421c53509f216bc2bd47fd937e0e344d940ff9376283c4c38a4b0f76006c04081f101fd1eee039873d12fd074e3fe8a7312ee05dc03389ab00da28f4022884303a61eec53d484386de0e346918a668ffb05dc16e806705ce01b410b87bb1df21f6a3ddc2dd02ee))) (q (q (ReplayFast.packedGroup 6 0x3fc10185b9017e05e46c88177008a01cc367857d010201945238ddb1b1e2b2a040c0bf0126000c02780ff1b22260c0bc820302ee011403986d10d9e1b742be89b71cba0204565897f03ea291c0568069141603dc36040ff83be03fa0e2c4f31c6103fe0e2804f02f202fc0bb80ff008a024c0018983003601cc367857d041201945238ddb1cba2b2a104ce5d1b9907160278179017e05dc07f80930006131c279806b00ce37fc1138209038a25ba104c209024e0ef4503422782ee024c707879c84130ef454340ff808a2afc1cc806b00ce283c07f8127151d02fe00180bf003600740ef885512d630e4099897a819f04ec0a080ce8407007c010813b0282074c78880cf1451072e0328d88817f077c04980031cba013403986cf0afa1b440bb8179000611bc232845d08d6080c0e58069041212742728995138a286c24980810d8202fc0938ad68413013403986cf1ac60d6c1048421143508261e784211345080e02680730d9e358c2be817700ca018c104835b0406376c21089fc8407013403986cf1ac605dc032820906b6018c2be8a570406286a104c4e509da295a0e5c3591e2e3be43844179839629bc049817914d6000c1e48e5d14f5077e0278d908397024c027817914d6072c00184c70b72074c533802114d601340398d71109a396454141d3874636520e5c36f06ea367a0bcc1cb00d605e20e5ceef009f002c0bb803b009e299c1c5800b02ee00dc02789d50006024c0e981cb047d074e02781d314d6002c0bb80190006024c51e81df14f63b3c0e789aa83bf13cc6cd41d3801605dc01b804f13aa024c001812d14c6072c72e8a7b04de0f3c4d541cb9c3a0822027c00b00060b9c16e804f09ea072c779800b039e05da0e5c003009e13d40c8cd9b0125013e0c8804f0126000c72e800b148e295c1378f148323013c00581770076000c0498191009631540e588ff04de3be40e986cf0afa376c0cb84ed1595074e00c80728397002c0bb803b009e31540498003098e01c40e583ad17f5072e0c88019001609bc41d804b032201cc367857d1bb63134717404f801605dc0018093009e00240258039006e00ec00c80931e42074c09789cf00e6072c36781bb0afa376c3a589f0809f04bc027419381ae03c606a87b480f711ac00584f30126119403d404f8006002c0bb804f012600dc279846508d604cc4ec807b8daa383c38b843919dd013e0058177006e3c3a004c4f30b720e74475400380060e54001800901260dbc3a3838b1555000e00481010006002409f8141009e28cc037c039002d013e004804f0006293c02582cd1556008403986d11a3a339c2628d91069605fc01b80d713d1013e0018009027a013c1cc803713d204b40378a9300923c6a037c00300120b34555804f073200e4519813b039606ec051404f812604ec0a08ac3009e28cc0ef80390139013e1668aab1b2200dc4f484c5009a008403986d119ce3752001c00900e2024c09d814100de013c03d80190042007c0c980a5045a077c001407b809e01bc004809301e2040403d8227073200ec01b81d3825e277203dc00900de03c403d8399007600dc01c8a6715661644129407b801201bc02780f10202024c09f814103a634a4116807b15be29bc52584b90355074e5218cdb0096074c039422d89a239120e9ca671df2074a078c00901e204060058d9081e303c4027806f01260404113c1f71496012c113822d19b626ec77a8770845b024c0fbc2e705ba07da113c09305ce0b7453781f79de2210a080c0f1096e0d1400481011b2200dc201410199b63be4080804700e6074e36782a30afa1dec6f189568203269c08081ab80963122078c00900de0e6401c803700da12dc027809303a604bc4ea89cf13ca39944f885351e1a16bc4d08047039606ec078410188de119422e846b1779013e00481010356002c01d80370072013c0fb85a9044e3c3412984b703a639946df8513146e27c426f8649025a2c2454d828b1b2e07b4398873f0e8a1c84363822d1a3205fa0e9c00b027a1dd43bd8ce71a3a0a8c1a580730092074c4e58f050f61074e0e98f0284a704f451489dd09722acc26e850d0eea34746ad8123150e3c1450342278b5200ec01c80370126094c51489dd136612e402380730da20a8c68e877b02fe143412b84df09ba2adc55d82271565094e2d48039006e094c09e874519ce1b5c3ba80731b7e011c02484df1346272414c8dba84a712dc2d4834b04a61dd4227851284a712dc1a58d1d04a61dec1518073008e26940e989a084a7347425b834b07ea024c6df851309be192412989cf13f205fc12885e913ea133c32242539b7e137c7328d1d096e0d2c049823b03a628dc51d8a39044f14d42e884cf1af907de00481010356002c01d8039006e28945338a7f13aa073c4d5804700e61b446738d1d0696074e06b817e839f04f46c4404f801206ac01b8101009e01cc0258f0e809f00240d58039006e00ec080806f01220a8c3bd81cf03a6012c02741d385461dec3688ce7012628f4521895713a216a429a84f9047636fc52d84df099e297c2e884ae809f12e43688d1d02fe351417b82a30ef61b3c2be81350ed23ab46f1858f035a07dc02741cf9452289451184b70b52138c28641ab9b220022080c06f0012024c09d81410032008400f801d02020e642d4819309a2) (ReplayFast.packedGroup 6 0x24c00180190b62256c26e813f028204f402a8051126a24b4219812104f636c200cc00912a6008c4a58eeb003201ec6d780250ee901ee00489530126000c022c4b70972251c37f89388033008c00489531dd6006425184db008a12e425a85071272257c07b8ee50cce250a022c0230012254c03d8eeb12960064012804509b61c2c3a4877506b61434068895b079e15b4496819700ca24ea03dc023129600244a9837d0012254c00c8eef026a000c011894b014a136c012870b0e921dd41ad850f01a2336c03d4135896e12e478440d189f613dc49d89630c4e310a012c0190952128c0128092814b016402986db1275008e00c80a509f2256c16e84fd12c6140449d82e705c6019c035892d044224d415281fb0502008a052c01909f2256c280893b0952128c26d809319b624b40fd8051032e1c2c012cd1d004a157a011c56911e1006600489530032008c757408180160da2011c01906de024c2688353001600244a9837d06d2252a00cc00912a602044ad84dd014a253c2c780d112be12d428687751a3a00644a380231272033c0d28eee81ff00244a984dd028204f40cb81ed03f63bf2067c58f09ba14343b9857d001601141e4894b0732019c49d8e051259008e00186ff0125006600489530b1e137425a850d0eea339c0498023077a24e44948019019d03de00489530006024c0eb8025110224e2068c093099e256c0048953129e163c09d846508ba126c33284951a7e245449088570eea0ed468e802511da1584301809506ae00ec49440a58012254c040895b09ba000c04980d103ae009449c8d1d097238da00cc019007a0292068c0930102256c07b800912a603fc673855f0a5e15843438d8b1a3a1374175846f027e04d409d846508d604f40bc87731ac603442c68665030212dc61d8931031e24e4016804f0ede0d2c0bf82f7048611d41fa83f704a2054c49481bd108a0c9c39741818012254c049808112b603fc67385611a3a362c07b868702f21dcc6b180d10cca163426e89470322002c784803f1262356c4a1818112960e5c1a78603122d06066b1800912a613740a08057079e24d44968c210c5224ea068c00912a6257c32f800912a6257c25a809309ba03444a381810322069600c803f02fe095c49841919dde1ff44a58057079e24d4031892c81a3257c25a813f02761174235834507fe30ec21e84110bea24c400c80d08303251c49c8f091b5a084c12883f50be905e60048d3f12a503fe00489530eea34fa07bc00912a6137404984b109a2134c26789471272257c0118775017f16346df4023805a008c498813b097d029611d8930804b00244a98003012606ec0ed81d7125224e40128d44810333fc0494009801213bc0c8400992b602040048093000616ec05280f701fe19c413089431276252c23282dd05c611ac49a829b086e09f421080be81ff13c40498765000503de052895b010224ec004894b0126000c2dd846505ba0b8c2358141027a258c05a8063126a0a9421f8281084e02fe2b48904814b256c004894b079e24b2040c0091296024c00180bd034a01ee49683cf12b50026001809300120e740c0400989e6024c00185bb129e02b449683cd19fe256a001c09305ce0b7400180bf01ee24b4004894f010202944a584f300f6085c1e68e3112b501ee00180bf0012253c040860f012602944a58e1b128e0e0c1cc8539006e24e4498871100f6250a052c0bf000600244a780f7079624b2040c0bf000600244a780f7125a02041e5894a8103000c05f8009129e254c49f85a901ee24b4307813b028202041cc893b03e2382c3868721014a06ec1154081929e254c1c7893f0c1e002c01d8947076a35cc67e893a801303dc00180bf0c1e024c173813b05ba03fc0048217043a05e44a9808112960e641168019006e00e44a38d09126224e4051840103761b0a040c003017e05e44a9893f0c1e0df42708d91007602020bcc09301ee0b9c16e8009043a03fc00180bf0c1e04fc0a085390d6a345c3a58939128e252c0dd802d06e21b0c2008931006e005a004c0ff001235040048003017e03dc496893f0c1e024c4a9817912b6164426e83cf12960e641168037128e24c41c48e6c82f300244068092801303fc00180bf01ee24b449f8093127607c4028800912961c24387874f02f2254c1be83cf1be2256c4b185af1b7905e600180bf012603fc07b892d12760144004894b0b720f3c4ad84ef0af1002649d860f127e08b40fb894712b604040048952820312dc1c48c4881ff02fc00181010c1d03de00180bf0c1e040400180bf039e183a05fc0bf01ee36440bb40f788ca11ac030805f00b6017421b82dd05ce085c09e87db0f861f9c07d89ff13fa07c44d140bf801600bc0bb40818102251a011c23b04ae008a040c4b7027636440518039037624e40278d1d0eea311a027c02d098a05f2001c093009e020405f800318aa074c47740bf809e000c04982e705ba0e640ef817700ce085c0e2879d0006020402781df02ee01ac04981d3098e13cc1b785b90a46119423580bf0ce210e41b240bf8716237a056c06719b502060bc804f0126000c173813f05ba050407f85b9040602041cc839d07ce085c4218ef911ea005c022806b1b223be403986d10d9e15f436e859508de119422e846b132a295c4e281f9143502060498003009e)) (q (ReplayFast.packedGroup 6 0xd92507c5190755282e0558c82940f0be40a340d1809a03424bfc31112fd0b9e17380030a820b540f349ff80b234b24fec0631bf91096193842493f7016467649f98c6e10d24fac4fd0c8d27c626a835693db0c6409a49e980d2368a4f2c011001602724f0c7ed0d3a1fba4eec501095d275622587e493a31df421a41b7836e14fa4e7c2d9059e09d24e4c04b18b9271600a800f0141031606280ea9383122c34b429586160a52273c1f309cd26fe269856293771324266827489cf139c72749b781d61c8a4d9c4a71a9d26ae2a98356934f1f140d287ac934b134c75345a38946168a138cd23082609c420849a38e6e158a23ac30908e910ce26884329343040c0bb426380c21b8a12dc26304b526762668e788cef018c0328676909b21343f04999855a1f7a426c84d0fb50bd65a8812f17f90bc617882f51005109e0088426909b08943ec45f98bf2213246fc48711bd26562438d530d2526461768285042d185626b8614930f135c30d4793802a003c3c940c78526031a088c31702211de602d87789307003400580b492ff15643008690818f031c2ec824e92f70904082c31f020925de267861a831f1224187809b031d25ce0348cf8821f0c8408749719ca600c400980ee92df0c1c476c32911d9259e183888492c700f40f0479f8f3e1a2a4afc2e908e1255e31783f10869253e31786330a9d252e27e8d6a8d170bec3454259855609624a1c00d1d4924fe04d8154927718dc33c493986223c7249ac31105d9044615481109263134c2ad408b81160ee2496ce1504590a0e155828292531b9c116492199be08b248bc24d053924561978cd6920b19f4518867e91ff005404f48f58bba1a2a478c5e30edd23be31b867c91db0afc1a14885890e22121f7c3ef0c8d23ae183869291c713cc25748df8c061a3a370c6e117450cde18c83369103067410b4879851e085a432c24d0bf230fa39cc679099219f2088c1110e712166264861a88ff11fc116411182220cda303c6070cfd036617c847901b2051a3a6c61f08710bde18f82f68deb01043a64105820a0a0c37a815890af08d46824855801e004c03a484d8c0e12ba333c47f0602199c07b484580723a42053c03d014d17d601c803704e517c66ab8e150349127e2fa849f0be1210e00580ea907709dc01e82748e5f0534397480d8022002c05047bb864e05620adc32702b5131627b84c5002d1ec64b0868912b11e761ae83b28f2702840aa479180d2086a3b8c51b0cfd1db610c81b301691da662d8c37038e2f1a0e5c21d03960862391c2730e46062a3b3c05b1b111576269855c821f18ac34d4109821e042400b476586063412249c68309251d7610e82170e9713ec0d44747861a38022efc5df0d791cfe7298e5102a91cf61f984708e3f122438f472f8e463a74139472384e6135c13b471f81ca32c238bc27509a614ba38ac7ab0d351c46290867c8e1f0ab419b470d80c6045a385c5210cfd199e37786668e1311a422d84128dbb11e436e47019c5a05d237ec47905e61b7606a81468db7016c02f82168d8f313c1a146c3865608c41a146c189ea14921d0c4f1074218fa35ac30119691a1e28a867c8cef091414d46678f461a2a322cdbb1c550e862538524823b017408e427d8aaa09f214ac4890741068e3ae8295034601a421d460f9b0617ca2f4c5570241176e27b86468b4f376421d457b8d0a06c417645798612060c304827482bb057419b4247827e091c65b40b1816215e20d3c069034d038606d80e1002d0576657815c8af302bc00b42498492176a297c27504ee00f40c545078c1219da272cd5506461c520a4c05f0291106e20d800b006a0db41d9449d8432127410e44c58366088225fce9705d9127603281a8892b14842e4449384920bb223ac2ed036212ba22eccaf066d10ce01d8356884f005408e441b876a0eac030836c880706bc1848003197a078212dc25b05d90e86072815487330fbc2084379836214fa0cdc03903350bde082815885bb06bc65642cd895e0a040cf829c847b07940f481af04790a063188635095d09f61848233030606bc0f1426f8ae615d425740d186e60342052c3950149099e1d48e6884a7138c746424386fe35c211fc3851ae508ee26a834e82a712240a9404589ba011200cc4b5003108b617c8c66844f018c3c8420980963b52015c02b1ba9080e0288e06834b0bf40d24121861a048207bc30101ed01ee030807a83f3016438441f789ae3b920fac38b1c21077e266818c80ab135402a41d38082106a0e7c3071d7d07162458ec0837b0e9c73e41a588fa3b8a0c8cd230e8e07820c7c0e302a9060623b80d50602051a0bcc4fd08520daa0a9c0e50c1610520a4c05b043504d607d81588243181434840ff843208740418c9e81ef11fc0a440d189c2008425b80d11b5e113c2238de70695034601087750ee6339c6b1834b019f110450e40bd8096378a052c4b71c22197c747407b873e392a02ac03f145d01162598766804b01746954023827e0504037401989be193428740098006024c0048953003216f44a7838f0012254c332800912a6024c00180450032000c04985b112b6008c34c89628047008c49d8003012600642de894f0b62256c05e83cd1259008e00489530032160c28987730afa024c00185b112b616f44a783c91296033c07f800912a6) (ReplayFast.packedGroup 6 0x9ec05e81ed0d0a11b4175846308b61e645008dd101fa2a1450e894b14d9239e2868ddd0e35238e36782a31ac61dec1ee8513083a1924320484f89c61a0c34086cf0546358c3bd83dd0176160c289850d0c92189c25a8b0d0ffb09ac30a47878d0a0ba416f84f907ca085c2c0472b82f613e457881bb009629d46e488e70b2e2b62370c6830c7a18fc20e827b0dc11c7669d82268dc336d41ee46298d0a1a0c471455d807207546cc44b18b7a12c2205c68508da0bac231845b157a252c5524381803600744b6435b80c627fa096c12d13c5065e1c0804b0ee615f46b1819706b607b420e840b153a0f3c4fe89b089631a1434084b08a171a1475444b183ae1572213c42712920dfc552442786e20e2c4a643c38caa19ac550421584561c74390857d0eee07e428584b514b905f6342817c83e3293402c8ac082fb13e42c0417b8d0a1a0c26c84ae82c7144c6a385a915f61ff457040b78d0a02dc5208a8909c639946df8a9d0b063aa205bc68508da1a0c175846308b602dc4a584af09b613e40b18ab5157a195c6a34163896e399428786571615057e57d8e65156102de26984d7016e138c52a8a5d0b3a367205bcc451d022bfa03bc4e109c62922029c053137226a44d789c680a715f47058a59079e2922027c4b7096a2ae2016c5b30146109c0168a25163500b621380a30b5e0f7c2c18a2b005a013c0298b0f07ca01da029cb1d0966014c03bc37d1631014e6ec8b1503e219940b1404f884e028c2d7802d163a12cc51583df0b06013c58c83e51bb22c3c0288b14809f109c05185af005a2c742598a2b0b0613840278b0f00a2014c58a80770cca14243b98d6306b6015c6f8841d16262c7c14c811a80ef00b4213815e809f109c05185af005a2c74259858300ee01e458a8215009d01e602c871480ef109c01681ed009f057c05c402d8146109c51585af07be160c723802d009e016c3958079016e2f545e28bd109c212dc28680770ee502de25980a300f2016c39580b709c614343ba877319ce01dc5e6802b0dc101de02d8629001a01da05bc3d5178605ec27080b680f3016c39583c2809f00b41ef8e470146109c51585af0b06013c03c83c3006a0d4c26a817d09622f5c5ea8bc50cb613846e78e0a87870df41c48bcc82fb12cc723837d1786138c705857d0ee61994285407986fa2e5a027c0a307be0f542c18079097205ec27180510a1a2e643ba81c11a3a013a0bdc4b9178a2f0c0e084e11a26013a03cc3df0b0601e45e28b99177e014469184b717a101e62c184b302f62f0c5cb805180a201e20bdc4b307be160c270817b172a00cc28687731ac6357c02b8b9282f7138425983df0b06014c03c80b7976a00cc6f68d5f00ae2eba03cc1f10e2900b61ef8e470146109c51585af0b0602dc3718079145a13840168b95177e014c25986650a121dcc0bd8d631772015c01a8d5f175905ee3ba877319ce358c1ad841d00ae37c40158bad17821e1c5ce402d89c2028c1ea84b90a1a1dd43b98ce71a3a358c02781c1131e2e64029835b02f600b475c417b80be1cac5e8404f909e05ec0be804f08fa0be40148c1d078528b63718bd51776070443e407980be0df41c4807917991b8e02f86e2945716dc58b8a2587be01f205bc05f042a02da213c3df084e175e1bf87e2884f028c2d983df084e175c27c8deb06ca0044005848d0a760e544c6898b07162f3c1a88353081a273e26a8a208baf0e545e9442787be1f8a101c3950fc5057e05185b30b5e16dc1ef8583091e2c5c58d8b1d096605a424c8665109a07b40b1815f1629058e271850b0ee615f410181f9161e0f9458c415f8cca24ac09e8dd909f62c64270837d1bc21dcc6b180571626057c587805306b637c420e8b1f02c60a642b98647084e0ee42eb483f8a8e152441f4373896e0dcc6d748d389c6143a45cc2690c391c562718d76864b0c946aa85710df21c5243cc2e110f1211618684831c011c0e01084bd06951ae613588448b43165c6e4442f885e1bea276c27b0afa310a224c1d503a50f762768d8484ab07b40fc41d98a3e01f435c84490996131c28d84cd094a12c4338866d09e2192434f88b911a60f7412a85a103b215dc4e745a18b0e15dc5a542558b0e15dc5c641d9805a0ffc12a8a2503b10f76278866d0ce212c425284cd0a36132c1ee84490d72131c34f86491172234c5ac8b4516de16842cf825516a62d9c51587030f16113424f4a2b82f606ec76348d3871604cc2c3857718dd22e645c838b026631b245ccb5f17122d245b583ff04aa00b424f8d8302fd1ae61ee851f1152234c22484c70a3e19b445f868f09061ae445c48d38d3e1126336851f0a36131c1ee844914561a8c457444991be1a3c24188bb118a11244694a2b8a36236a4e7cb5f0b0e2d8246bc48d194123462408e630821233618189cf06850f7626584c70a36147c33683dd11a1210e00988428d8f0c1436343dd87ba1a7c35088d287bb0f7434f88ba87bb113446b88cd0a8a0f741f18c9291af0e2c1c188d70a8a23364628445090210441f688cc91af01f41f18b8091a319b426386910996146c28f88bf11ae1a44226844511922344514c48118ad235e34888db0d56235a512cd83093d1a461838690944712140aa4a21890232c239bc7370ab61a1472041598d6a38540ac4a17845a385409a4a1389e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bfc29c899a86930344774802b06b2109c340834915ca198c4a8804d004213044c485e115b20ebc45a88bf0bca0dca2f0c03d18721784360c3c115b91786059875089833ba40158ae50982109c34282e90d060b7c340853915ba1b0453885e1099a1a2425784f509de293410c8ae103e6224242ac6810d1222fa2f0c3590d022b641d784e10b3a22d445f850d0bc2150c65546c180560d6421386810336075426683af117e152443e46638692198c068411f83aa047a331c03d0d8200ac42a8add1dd22b941ac84270d022a441ff8663116a232446383ab0a8a14844624855807a134c059858b0ea30b5c23182df08b61a041a1849b0c410d2606886850d020eec1de8349099a194429c855b0b5a1d261e489968ca313343428683095e13bc287c3c915f50d261de83bb1dd2109c2878651116a0d2403e874912fa266c4c6892b0cc201341b9ce2106e51d2629c8a9912b2049c6fa8a188ca300f40158359075e194442a80ea8ca30ef401e807500b605341e589688a1f3ba40158359084e1a042c5826909a62bfc37086d7075d034601589e707760ef4067c9ef0a7225b2027ca0f095d00ae213874909c200ac77488ad0c92013c0688d5918761dcc4998d63006613844e6404f80563ba44ef804f024a2822027c02b1dd2277c3a8812f129100ae3a484e100560d64213804f123626bc28787731ac6015c50486510ea2033c4a4465188d2116c20884270ca222d248dc46908b610443a484e100560d6421380d11236247445a83b100661b5c48f877f0cbe1dcc61d8d63139b015c71589cc923f138475589f6923b0ffc20089610dae27da48dc74901a21384213891b07fe2a7c4b0866b0ea2356450f8d1b0ee5246e3a4846908b610440158359084e22d41d8875106b2118c234843711821084502866b0cfe231a3a4c02b06b2109c231845b08d22ab43a4841115e60ffc45a83b10ea210dc50a842111811d260158aad06b2109c341868109ae3ba438489eb0c36100413588b50e920ec2456c4d714791d8613587090c351d3e1ff868912251d263a4875114291d260958a948d5f2374350869f11aa0f7c46c46218d5e18823a2c57d0d0a1a0c25784ff09ee291455a857103f11d0634184ff051618fa370c8bf116a17ac44b46d780661b06134885501dd19463a883b08c970d0c19a88a88c4322b435088b28bdb0a746b045cd94a2187c16f82e5152a0a7413f88a48b1700f43b044a18ca2192c579402b923200ac2f68a3708c60d64234861f086a107c2e6874919ce162c25081f5025e2a2461c89de894317b4015846306b22464234861f086a28dc2668a3d083e162c2e6874919ce109c55c8a9f094230e420089f68b17196446744a18e0628ac3a0402b9232133434286830f1617b42668427147a1284010802b0b16001458685b903ea1b043a28a610dae1c6a2c5c6850d062892250c3590d06118c2348abd09e232a43708a448057133425086850d0628942a0891908d2116c2668a3d082217b45428b0d07fe177c27784bb0b1600aa2efc6850d0612ba25dc517118912862f684cd08b61a0423484b10b7e28e46b2852509b613c40158a3d08221d042988a430976128455e8b0d07fe07d448d891d0bbe1cea25dc4bd09762ae2250c53108c60d6423484f1086a136c20f85cd123e1d3c31084a08e8311a422d841108c60d6421a8aff15621d040024a43899a17b425885bf1aca14942788587005528f634186811dd21c24309402b884e2ad457d8b0b004212f42e6874919ce10f40158a3b960e3ba44f94a39923228de26686850d061e2a51ac9ef1dd22bfa519c8bf095e1a7428a88bc9233109c3f145ed923217b42dc86851dc213343428683146917b648c85ed12b124661d4807c8bdb13341ac846308b611a44a484bd146e28e44b085ed0a4a13c4208843512ca1d061ff864f083e24622f6c4cd0d0a1a0c51989611292109c2e785ed126630e43a0478b8a3212ba3a0c61f0cf117b632489611cde10143a0878b0f6217b251cc4cd0d061a0477489330e12184c3398131128928de26686850d0616cc51ac95d0d3228ce4b28a2589e212ba213c36f144a37dc691842694571a1434085b90ab528961b78a2504c628aa518c2e905ae061c0c684d303cd223e0f9888e944b289450e836f072a348c556472b943a13644ee8a510e56074a517c6490cae193454487fd157128b613f88a6945728941b78d23129128961c48a249113257449e82e905be08644448940944b28741c5895506de098a50ec4cd0c5122260f988888f0f1a1427c8787140316dc2bb49ff9bea278a218ca651502198428984310ee927f634285830b0a15dc53e49dd8d0a1a0c4ee49ad8b52163c53e4987871a1a1423682eb08c6116c4c38a611296134c26b8a5514ba16740fa865f1d25261e1c684b700421a0c34084df0caa34c461d877513a6339c13489ad087a0fd44c38a5c8ffb1a0c34087fc93af1a1434085830b3a156c4ac49b18cbe35624d7c65f157126b625b838d1bc9263e568864d15a9234e271804b14d2008425b86151502234c32f850e91a700847104615896e1a0c340826b09ae186c30a83f50c920d2c66e88d2881f263c5368e6115021364341868104d6186c207812f13ad263e0bd87731ac6263c53e84f909ee29b42e68a84931f08244d687731ac61364271804b0332) (ReplayFast.packedGroup 6 0x14e2138a8d024e28340298ad11cde27fa029cee9025901260158aa5000e12cc213804900a61cc477489e280a72a945688e6f1ca6278a024c05b00be014a013c02b154a109c22d84691a9a2b4473789e308221b5a003c02b00f62a945648539130a009c0c58ac5096229b40248acd0b22001c4a689a5037600cc2138e650eee1c8477f80978f2a26e2003c539130a009c0c58ac5096229b421380071cca2b34024c5af03ad001e25b8539130a009c21387750ef6339c36c82a309760d2c03981bb07ea001c0248097141a050c06a80a713c5062e2588a6d09a6109c34286830b72062c4a68195149213d425741958d0a012c38d86cf0afa376c7708acc831729b421382e905be00cc1d482670e0a2924566821903e63c2a03dc4270d0a1a0c50e807b155a2bb429c84d3096226344ee84af14ea009c52884db09f22bc40f9815f030b02dc4aa415f80963b2a03dc6850d06116c340846900f613e4257857709a6135c5588aff017e0f7c07fc41107fe232435088c2817f37643c3407b80f612c45588afb09ba02dc4ac80211562109c05f8aff1dd222b44f78649187502fe21e8cdd136102de1cf826280f702fc05b807b097629e203dc07b09762bea03dc42709ba1644732877519ce12ec07f8021004e256403d899281ff12ec21380ff0316135c21e8afe81ff00cc0c240bf8056109c17482df15622ad453484d313ba102c5228219145e07cc3d3888b00960e7c4a440b7884e1a1423682eb08c6116c07f80bf02be399429c84d3132e27744a5802714b202dc585861500322c1a05fc42714fa137405f40ff8d0a11b4175846308b603fc53e8a7909a6252c34c8a8481ff1dd4673842701fe2bec29c8997004e1cc421e8a3a81ff1dd4673842709ba164407f88bb073e075c0c2c9590e62029451a40ff8b22137434282e908da1a0c17582d708c6116c07f84fd1296153c26b81e715fe01ec052895881ff16443bb872103760ba416f868101fe086434c8a6103e62244351822881ff0ba434182d708c60b7c2348c350a02339403689dd0a9e06141b681e701fe043421c41838056109c34282e908da1a0c175846305be116c3408ac11552287456c840103062b74269855b009e153c4ee894b14e2136c27c8a4d04322ba457081f31cca222c3b9835d0afa22343158194830710040dd8aa900562b0450e8ad9096e109c342846d05d6118c22d854109c22b9432f84c115c214c42c284dd008a1dd43b987810a960f044c481d50b8a1af42e785e315d2226c0c1894a898300ac5608a1d15b2100455484fb0b3a29c40ea84c089f71004341868500562b0427c84af0306287456c84fb15221384572865f1552109c289877519ce39bc4f3854309c6137c5268ae900da1df450881271ca625422a1cae515522b6425b845b0d0211a420883ff119222642a188f089f700ac5608a1d15b21384572865f155212dc21384fb149a33940368e6b04f60a2c5088ae90b9e137c2f08ae11ad229c42ce85090ee61e3431645e189be173c25b85311956011227dc02b158213845728401155213ec50e8ad9096e109c1e0898903aa29c42ce80511ba626f227dc4fb143a2b64271865f096e109c4f38e6f19ce1dd428480450b06333c57044fb943a2b6427184b7084e1a14236868305d6118c22d894b0b1612bc57489e709f2173c73786ed15c113860158ac1143a2b64554868508da1a0c175846308b61a0426b8ee9129612bc4f384db0ec22ba4548865718751006554840113121b0425dc6850d0226fa200c0390316135c29c8add15ca2aa422d868108d210441ff887f0a9223221a4c68505d20b7c2bb80bb09f6085a0ebc6850d0224c2027c6850d02134c0eb8562805700ac0278aa90802277c1a489810796374c4da4349809e10044ef803d00562aa41a48a6901660efc558434981220d24027840113be3ba401e802b084e088c5188269097606ec0e186cd156112ee5448ab915522ab427085a91d0210163a187768803013c21386850d02101455884d30ac6156c0dd81d714d2100455685830d021fbc20cc6a30d3a35e41174405819a00ac0278aa9084e1a1434186810a820d2455684e10966166c2868773097622fc45d8549077e21f44c081d50b8a10643a28d7d157a10145224419884e116c340846909ae060c20c86e1157112ee1a4802b06b20eaa202cd630afa310c31583dc8693013c01584cd15521a1434184af09de0f2455a40d186921e2c46c404f809e0eec2f084cd009e0344066802b084e101438486830d02184c33981311521101606686850d06116c340846908322b9442a84051192151425d84ae8bc3013c06880cd0056109c22d868108d2178426b84190ca213841dd8ae5080a23242a28e0c8bc3013c0158651009e0eec027802b0bc2198c027802b06b2109c538859d075622ea3a8c3430c41198e02785410056172c2f0c19b0bc119461dd8ad88bc30eec260c3c11311013e068802b084e1a14340804f15ba134c2ad858308022b642708e6c88031a14341868114660d2628b84ae809f0344066802b06b2109c34286830e120d2426b88ad0802013c45a434981a20334384802b06b2109c1a485050756100445a434981a20334384802b06b2109c1de8373080a22d41d586510d0a1a0c340853909a6263425785170ab5034622d846901a23ba4208834886e7)) (q (ReplayFast.packedGroup 6 0x2f43b981ed0afa0efc4c0819b0aba128c4da82090b022ad2015c0330043011450e8001000e109c342868300562ac45768021077a12dc4c98039009e2bec27c84af09ae2bfc0238a5509c6012c0528a7903aa061c03986d10546339c3bd8e6f1d0227bc1348a98814b138c2d488e6808f00ac3418685008a013c57d84f9095e135c57f80011562008421381071386011c03986d119ce07d2027c02b1562011450e8aed0002001c2c784dd009e29544ee84d7014a2bfa027c02b000e2ac41de8993008a287457684b700020084213804b1d9e31244e1855d14f100ae0228a1d0002001c21386830a72134c02781d70976153c4ee84f900560ef44c6899712f225d425b81aa8057011426989dd009e2874000802b084e2ab405b840b14d22914517804b0f4d01260f9815e808b001c0158aa500920114564404980562a94019c3bb000d0006003802b00022874552803300562874024403387762b22000c02b0002253401980a7130900ce08f8032814f001c01583bd154900ce003802b154a2b140198a6d1ce6292411f809680ef172c1a44049954a001c022c539077a2612000c007008a01dc0008959129214e4024400180c2000405b80cf014e000405b83bd000d033e00386850d0614e426984af09f20ef44cb40b78d0a1a0c5588ab509a601ee27c84ae8003001c01584270b1e000455884d3009e12ec4ee840b14d206ec5228a2f03e63a1a000c4dd000e163c21384b700f614243ba8ce7077a1cc400083731dd2033a000c42709ba001c2c784b700f614243ba8ce7077a018421e8001014e14e4269804f13ba25e40808974814f39444c9407b8d061924456865f0caa2bfc58681d7097613f42a74077808a001c5768aad0a720ef44c64049877a24aa022c007004e0eec4a44027806639da003c02b0306009c0038045030a2b12022c4cd143a25341d4870500a62b32003c0270306001c01584270d0a1a0c0228aa5158a12f42668049187206544f18ad11cde1cec25784db09de13c45668ad50a62173c35e404980560b7c1728a8d009201dc27884f50a322b54524829d0cb228b203bc4cd0bbd012626684270d0a1a0c2578a8d05be0b9427884f515aa17b45244045804e28740c18007008a06545798aad08b61a04234841107fe1a244644045943a04cc54a40278306001c01584270d0a0b5c16f8681096601140138aa5156a142c05b84f9025a160c4a480bf0b020f7c0f68621017a0d0c03d8a44804f01140c18049000e1664015842708b611a40138077159a2a3433585130eea339c39889e31dd22b4420883ff118a22d416b82df0d0216dc05340778d0a1a0c05b895d09f212bc05f857709ae01da013c685032a009c05b895d09f202fc2bb807787be258422d868108d203fa013c195000e12cc0158427129a2b440138ce70eea197c28484df00ee37e456a4049808a14140c180070056109c0388049045208ac0ca8ad108b61a0423483b108221d3a115c02b159a01c4282842705ae0b7c54683b1117616dc3258a6c845316640034049808a060c00384b3009206541148b070b3208ac52c84e3014908ae672828b1616137c05242298d0a13e42c08577025a07b42c1807b084e02f44c38a3e817b012c38a4049808a060c0038049025a166421386850d0602f426b8ee9095e27cc26d8e6c825b1a1427c8a00817b2a7458381f50cd63a4a024c183000e109c3428683017a136c25784d7025a16741148ce7009108a621387750a26062e32f866b153d04b601089fd086102f628280070966109c0248ce70eea14346f0859d13fa13f462c40a787be1d42024c1f5045101160c18049008a029c05e89410266299205ec1830092029c02284dd000e161405e812d19ce062c114c13315122a7c3988ee913b5062e0c180070092029c2c284dd008a02f40968ce7031607d4544418b8bba141434086610d1219fc46e412d89ba1614259842719a102f600384b3084e25146688949000e15046c583c1125607540cd861d09ae09444b0866b07fe1ec424f40a7814e011426e80070b0a109c09687750ee6339c2be818b032a01ec05e894912c20f04737892b045224ca05ec19519ce001c21380bd0412291452e83c11cde25d44e9822983aa22e205ec0070ace08a41158571017908ae52289a90782019c6b3897484530ba416f81ed044202f452283c10aba25d20cac6830d02135c77487608317109c4a0807b11a628fa096c0070966109c28486490ffa001c213812d0cb62c34129874114b904b632487fd0a0a1282053c4dd000e1614259802b084e2a9453680a7025a339c3ba82530a12292432487410ffa263a096c427078226140ea86b90c3a2b441348e6f13c5029e16b82e5078226140ea80a30e5e1872022c0070056109c05b8aa514da029c546866b008a1dd46738d8b07821cc44c289e303aa3ba430e8ad104a20ffc73d40a7800e00ac2138d4d004e2b44673865f0eea0112029c0330ace109c17482df0dc6330c52489b9044207ec40440498306012405b81830092137400385850966109c02989490a1a1dcc2be80a7148a01ec0998a88814f07cc05e407b88c611a46bd4053884e39943bb87210306001c2c286810fde15242b8822a8093001c2b3802b084e2a941e089851cca1dd43b98ce70092253438183f500a60fd421386b915a239bc4f182691d05) (ReplayFast.packedGroup 6 0x2a443ba87731b16358c2f985cf15d213f427f8ac1149a07c4095878307ba284413d841d004a0112010c007003200040bd86f5004e2a441358ae50cbe193c01040278cb219ac010cae909e22b6200cc0010dea0064109860b1a46009c00086f500323ba41358d23074a19a400ec9db025e251200cc001003213642c5845b08d2008200cc00100320d541d283a3003a000400c83550746062c33f80278d021aba00cc00102f6136c37a8251084e0fd448c83a507460e5c00c8945152a2a7c546865f096a01340138aa109ee13fc54e8a410efe1e9c3b98a651ac6065c02b8a048033000448c839707460e9416b86f505ca09dc06f817b084e00ac27b84ff0032062c0998961129a257449e84b502560f3c49b835b125d00ae000891907460e9437a86811a6a00641e186ae803b2a5400cc13312a9001e000817b003213dc27e801d0a0a001c1ea802b0dfe17240eb402b8a1e2b2200cc01d00320f0c01980010dea141469a83d508c6116c24d83d911a9006601980190002136422d84691a9a00aa019c2130001009e2e78df11b1a17ca00ec0190002136422d8469003a35342c58021882a084a00ec019000200741d38027158a05ec26c84270d0a1a0c54a802114a235f402340218dbe0f2457b84f715e1007603e80198032006e00e800080330064000817b09b21a1423682eb08c60b7c22d82e50072006c4a6894513ba252c27c893d053a259413f8888803700e400c800103a606ec0bd84d9084e1a14341801b09ea14046be84ff158a29b45468acd135a2b5432b84051a8d006e01c80190002074c0dd817b00361cac5628a6d149213bc02585a11599006e01c8019000e00040bd84db084e00cc29c8021130a29b45468a49003616a40af804b18ba07cc56a84f7159900862828007000205ec26d81d30376136402084270d0a11b4175846305be116c172894b09f20a744d68021009e299454e80491481013e0278a3f14c2195c0b187770e422664117404f809631745428dc9161500e600380010dfe2564019c1331531006600383d5000205ec1ac80191a461bfc28784ef07650076019821280330f5434280010d06136400c8d7d02f613d42e4801d0072011e1e48af0807300040e981bb084e1a044d6841911b50066000817b09b2006401c894113ae165c4aa84ef12b900e600c8583000e00040bd80390b52165c0238af115f613c429c87491616006c1214047800205ec26d842709de2bb45288539131a006c6e0815e8073013400c8583000e00040bd842714f228fc29c8979003600e453a89ad00e61b3c2be8255017500e6277859314f900761e48a7c803300040bd801900720d641ea801d09de01161d98d22803b0074003800102f61364342868307922bec578853909e21d24585801b13f60344691403992aa13bc01c4019803200e42828359000205ec2818007084e013400e804500e6006c3a485390a1d011636784ed11c500761e48a5880331414003800102f613dc00c801d14aa298429c802104850076000804d02f613dc1ac8007084e00740228a8518ba299477a840e808b109c022871a803b141400084d9084e00740108539000a27bc62e858b15310116000817b09ee074c0dd84270d9e1b4c151857d1ac61c843bd8c4303f20f74117851303da0abc313884f1541008600084d9084e006c1c0858b00890066000817b09ee159c00384db0dea09440e981bb09b2109c4938941127a259402c8c5d128a09ac2c589611266173c3268019096a08543ba81ef1b161dbc2f785f308ee0fec2998452800f0f54000817b09b21504010800700e2014c4aa859b009e011c4a6404f92820ba416f89dd09f224f42e2895d0432223a023c00103a6150417482d7000e079c21384d902f60084038805312aa166c259804f01060d64028893d008e01e427b81ed12ca1d8c6fd893680a30084029800109b21a143418d7d0071013e4a089550d0a1a0c4978051127a14046be804f1299014e0298541000e01c41ea8cfb00ed014e0298cfb009d014e0138acd0002014c1cd8041079a025a029c26300a501c6000802102f6287427781bd008d013e1e583c9138d011e4a6803987922572003c0210002348c2248007074e00e2003c3d508c6116c24d80010dea084c01980070c1619fa003c0470b3e001a023c001008e0f5469180410766385c1ea80010a8205ec02784f70b81013e00082130066011c2248427077e26144ba899f0dbe25f2023c0010892348c010839b00730efc49540218a820f54000817b09b2109c342846d05d6118c22d80710042160c01c8d230892145c10983b3006627744a583bf008b26344ba899f139225f201cc00102f6109c01c85170fc500e61ea85ca804301c41ea800102f6348c10980330072162402283b309f20082022c4ef02662a7201cc00107aa084c0198d23007205ec26c846308b6011428c849b000d0116038868508da0bac231845b076627744a585cd15ed00e62cd87ea8067000426c804108b611a403f402b8b161052010c59b0b122bc2003c681000e24943538922800f0f6434a4001808a008450e800100e2001c1ea83b51bb100860108045143a00040038427006600e42cd84b3005629a4522804b017a31240f6817d156900ce0108045143a001c019803987762ab2019c0210002001c21386850b3612cc0158a4504a6))) (q (q (ReplayFast.packedGroup 6 0x329402942f585ea04cc0988b268bcf04fc6804581813e392a26bc5c907761602027cdab009d06c626b84bc811f06c400b83b7011d179625e867c89a7079c26981e08bc7357442c408f802e026c04742598482034c12c45e1872a0e245b345cd8b92171c28a854e8b8b18243b845a989fa13c41d945a187da10d40358dd68b3f3aec212459d8622115c1f886930a8a33a22ccc61b0ce9164e2f38593106d154641680d9102d12de09f873c883b0c4430084b686730ecc19c83ac839b15440e6835a856f166420e82b71201166620e8598822b045408680168b330ae415988f8856f0adc47b42b18562227a2cbc24f095606a22bdc30f02760bb42bd81af0b01115622b84548b2721042f5881a883b0ac420e4591848a0a922c5c07d008516164a7857d8cea09b433e451f8a32147c2574425866210922bbc3f1087115be37a8e91082115b66ec83e519ad157601880788ab703bc00b809900f1152e00a83f31205026e04c809a8a8b156430c454384960a1a29cc0611d4512b61dc84ad095218fa29bc1af0466078205bc54f016d14ce013850b04de0862298c013001603ba292c2810cf90a0e0cf82828a27332c0cf84be8137026c00b41978ab2065a287c8a30c4a233a286c09f1b11142e3418d368a1300f40c644cd860a133223bc4770bd61a2a27dc3df00b113b618f80f901aa0562058c24b0161137611884dc8927124c31e44e9846e0292272c5bd1c59138606f89e901e101be2a7806e83f315b40558d551a0607e226fc2cb05411376160876489b31c4429085cb1b56172427b854e83a7061c58081d2899b08dc47640738c1601ca262c24d1a410f1e1e386ea8983237c1d285530a9a12f6319862f095d12ee07984710a6e33a225bc5590d2d12d627884b38a4a12c626484c706b505f6189848b02fa01e401f805506ae13441ad41fd835a07f2250c5e5020d127e2468dd688bb17dc137445b86ca0d9c251800b06a5114e1a98a288897120424d845f0c06237c46888670829112627e8db2887b0d441a7800b1c9110ce25283b8822303f408843818702126a1e3c753078d10c6241849a884f05344b180ee884b02c40b24423848a3a7413c406f835e0b4412581e300de0dca20ec2ab055a23ea075c4830d2d00de01b88ff01d510662dc8cd4882f0b044b380ec881f108c20f8c24881706cc04741df807a077a12bc2d919910756612841f1859035e0ea80d301ae214a0eac85101aa23f20d5c1d5035505fe12b860f02fd10162678537095d10062b7869287ff15c404143fb9d8603ba1eec125025e2ce21ecc5bb1c59090e240824283a7074c1e1c03d082d0f0600182ec877b33944e843bb8b9214d42e543a784963aea1d2c4870c06237c2a9854d0d2619d41688515187e12ba1cfc1d90c0d0e06247816c86e708cc663435b86262702142c289050a032a1aac6b1115d04b623c812c820f11f4083404186fe01021a5c2d910f10d260008eb685df00043e940478902011a175c3050d8503c619480f0817b0b5c05e42cd84ca053c07642bb865e2642157c4ff09890aa619782cc854704e4212411185de044212dc00104b50a1e340893485070cbc152427f8b5e16f410d426b9d62126a134c30b1445099e5fc8b9f038e300a03cc48b00f1098e61e8c5b037e2f22082c62b020909561ef849484a72fcc0978b3a842b18ac10a42478902126a121c3df093508fe07a87ba845f0714003816c8457276409589ca845303e45014225859e0a6a10ac24105050826154897a83f30f6c1e941f5907e1ffc2a2880283e7087457182168067011401981f180822d9204fc0110016027a0f7c2451bdd047608e800f1abd07b620a86170821075e18686928333282c6aa401f803e012c274819883ab1a7c35688b2835722bc35188da83370c4449c897f19d2065e2a884ae832b13dc674853501e5062e033836680f714d403d41858a4219d20c1c48d17bd05f601d843306ae135434b417b8a6e021e04383b882ef0da425483b882e30af46994163806a0d420afc6850d02131c2ad414b8d0613c431e4135894618f2096c0d50289047e19781af048a32e4123814105ce17d400b86771101041e18080950295008601082b7056622c2010c8950572227200dc0210035040608088c308862302080c44b0882232a011c02302ed03fe0078db881bf0ca406f40f1857634ca06fc2bb1da103461938134817b0ba405e40cf88ba27b203bc30300ed02f600081e2816f000417482d70462078a052c3030149029e1228722814b0b041a14097844a020e0d680ab09c901fe1ed83c480f30c4c0aa407785763a6a039c303048a0aec13b4071848a0aec194829a80b314842e54057839e05b2029c23119c101462468434809f186c33f404d891a10da024c483008f123424d404586fe0e541c58c8680830dc41be8b6880730e245ba403387060dc45b9402b84663892013c2871ae9009625184a90abd008606b80d31095006e0788898803333a4716848302e1001e24188ea8003000400383f50425001e00c800700362a44000817b08c60b7c172846900422b6450e84f109ea10d414e812b0262284409989e7004a2542010c019000e006c54880211dd204c44f340218032001c00d8a91000205ec26d842715ca3a040038019084e00040bd86f504a2008457284b505ae006c17282770a0a) (ReplayFast.packedGroup 6 0x307c0948b42871f04ac0998b3682ff1a4c674817f0a89031e0c180c719410dfe187893e86871c642c543238e6e07a2171cc7905c632042cd8c7e85c731e4171858f18f90bf608d886b02050b8e2c48c7885ab309c0948b5a8577118424d42b185620e441c7837716e90ac634b839506fe326a130c26105610ae62c884de84cf103c63a426185720ab445340eb89aa03aa129c0ab19060c8a106c4831d6a123415f863712de1024218820d0d8908ae1f683f301dd08a61978512841b19f41ce857e83af120c0eb41f5807638620f7c42d095a11c20e4c0d50941061e42283fa82df0c9c50b41418a82090209fc2fd0d960722093c1311791041e06a81068207094c0998131164903a60fa81cf0d6e151c22140ad81f603f4436400980120b5419583430012040c00480030a8204fc09d80ad19b6002c4f2818701d21ebc3ec87dd01a63bb413340ad85820024001854102de073c4f04009846208d43c48cdb040e08c4004832b015a049c16a813b05c6018c15d81ef0d4e1904305852e824f34cc09e813f0e1a04f43e187df1c061f9a056c26108ca11ac0568436801308d4118820705c6050409e832b00121e24660829a801308d41188789046a08c4106813f027604f466d89830e0e016c0748127045216340044229827a226c4528861055608a2093ca1b12b6049c54d40098276161c04980090ac216942948967003608aa139c2e5000209ca120c2ab048217ac3cf45cb899613442e54443888620f235bc44311051ace22187e88227110c41741098ac2024a02ec06b00ba0eba057c0af02261c72057c0af0211044e089816c86ab042466042a5854a0d52358c4371cea10e232dc26f1d2e0872179c2f3197e1bf2131c7af0fb21ac43ed419b8906066a0f5c2cf03d5070611182630382070c5db423f8de208fa2f4cdb30bd1109601c88a886ab0d54351869f12190d5649286ad121d0cc634e86a911650a9615286b306a90a9646d86b7116502c61988109033e332c05882a48197196c08480cb0849008e0d7832f0a1609bc11981af065e142c2ac819f0046153c0f146c3861e026c663465b8496196a12fc1af0462097a360c0ab0f651af605588128d73017408c46b1834a1b943788d548ab308cc66b41b18ae606c224ec2d309390c5618a855889170c3c245454b860e215a2a1c13f0a8514ce1978532884f109c076448b8276122a200c13f0a9505fe3418400805300a40bf46218c420d3a127c24f097d1abe04a87f48d5713f4733464f8ae215a440744939d2e14fa157c0630f2109e60a0864e83e30abc0d98492808b203403c4041865e06742c8403983e2011402080388427084c01f8278802f005c3ae46a7894e128c32346a18ace0bda311c2bd11dd0ac615888b089d3188c3158824865b0cb427446318c622192067c319019d0c8e1918ca68cd70b4473f45e18d42178433546a187060e3c1c88b688d2f2dfc1be8b728ac701ac08c421f899e087c2b146958d2a04c40998b328d2b30240978b6087bb0f745f88129164d19de27b84ae8cc7002c074460d925a355a2accd270ced0d6e2ac860d06b519863318368844b0b441124529804a38a2258c4b11ac90aee009800b136d01ee21d845500f633a205bc4a50a5101be11b8103035e0cac18282e700de14340e582bb0aea02da1e8c541039d043e19083d1021e1a6c1ac87e70c3e10d220ac48108290bde33082f68493146c2aa85ca818b18c412285fb0492350c41d80c48d1715045c546858bfe3b620c5c18b06c917b66938d490b9504161208104841318ac104425f9aa2072c2f6407f88fa151c04a81a5160a01fa0f9c007039e133c18384830d020cac11881af05d6040c143840102d205ac12f81f30a1a17b64c185ec8cef084c0f4466b99220e2c5bf418b8316198a334cd3b0ab5150e0d7832f0a8507c602281f08cc713e42f4cdd90435130e31b87bb01ea127a0bfc4c302fd0c362f4830c802f06cc00b415581c20552302c0fd01f621a2260c29d04960462186c30d0c0a048415e82450e2d110e26084430fcd198637c87ab021d196e08484248cb31ef40d287fa8caf03f407d87ca8c9f06cc32746558bce03ba328c5b11c590e9646f83a50aa61534140462d8cfa0a7c14e8515034d189e04a8b8a8c43134426a869089831884316862709822752327c32f1b0119360cf82c68b3b1eb404a87c489a715d42ce40238002008a173c1af0a6e0b9c26980010a65192e15f867c8c4b18dc15f87108a7b14f41dc459d8a2e172229ec53d05d915761f6859c834718940d1425985f2096220cc4c7083108561908214851f0a3c4b944c58c6213121cdc39b1ce10c261188764842b03f410a411f8612047a1e1cd23078506de1db81b6805f00bc2ae4023835e008a081c00302060b9a31fc5710fb518b635387ec8c4f1a843f74625986a1d7c144843a8c431aac3f5461d8136053475d46178c72245a0c8cd230322078a291c4b10a45122e3408e2d091610040cb44d789f2135a037c3290a15008e0ce806f00460bb2309c19f0c25040e2a0810280df09340cf806e8c2b129c66946138c760a821d3c05d00c23282086c09b029a04341d345f59b76027c2fa460f9c2a281a304c5ef0871181e2f9867e8beb23fc08b45f3875617cc1d941b18cfa06c433f45f3806a27c22f7c451086917b611881af060a)) (q (ReplayFast.packedGroup 6 0xfe22b8e62805b123413540178d6600b401f8097002e0d0412a401780ae1acc241803f012e001c0e785f71db2010c64c80a30cde19cc2a68541082e259c1838169108a00b4340862100fa0d0c057848d08020cec28880450682005c1e040458a0601141b18116802f068c10781a1002d02be03e811b0089025e01f80570d662114161404581da011400d813f165e0e245954045814603b41bd840e808700fc02b86b3108a05ac161403f80ae1acc422803f07be032c0218e2d0e52059c0be85b902d619f431984fd0fce01f401c8096808700fc06580450162010c02b86b3090600b42dc85150b7e33a4167849c808700fc06580450162015c359884501da326405183df090600b433f867d0c020d3c0808ce905a201f45808043092e05b405784bd036e042c2cf40af80fa03b437d80390036109441082ad015d040601f80cb0d660f7c33f8601069e19f402280b1108a03b464c854d0b7a12f40c5807d00360bd42128335015d011601f80cb00ae1acc1ef8c99108a073c0b480070c42154c2a685b90bee01f4257867d0c661bec01c80448197180c46f85b90cfd02c6359803f07be326442280ed019601f405840cb81961acc64c802d0cfa36ac3198ed90472170a065c03f0d660f7c03e803f00ae1acc42280ed19320f7c01680b10cfa1a9c37d834f00720484081879902c902c62df884d05e9025e41088a9112e082442e404581da028c08d886b01ae0dec5cd403f80ae1acc02488450906126c247811b007e0eac225807d008a05ac0768096808b015c35980490906126c247803f075601f464c8845005a1f9c0b68729008a14541b385c90cfa1784111861f104210940888896807f015c35980490906126c247811b08be02c404b8055007e3a2438588a1135502c60de839b00fa19fc3018606812f040c32b87e680af025c35980570aa615341408557061a00b434080b1027605ac18981c50e5217dc28a8045020201e44e2867d1b1204f4065852904ae0464114413d833e074401341018d660e9418680570aa6153405887291286155c02281c50bee0c4c0b5813b012e0a040168681016a032c0cf852904ae368c11440cb812e015c2ab80b10d6605ac42687c30fb20ffc3ed40b180ae154c2a680b1012e0a0443d867c8163025c02b854d0aae0fac4b7816c812f1acc2418057091e025c2dc849a812f015c3598167061a0e9407681690aae00b4058884d04720954693807d0036028c6008b9f17fe025c59340b181961acc02b855702ce028c18683a501da154c2a68281005a040412a8d27068619d4080813d00ae154c2a68281005a1a042fb868d1db214cc0d980b08203015c359848f090616f424d40cb80ae154c2a68524815f028c5d08b29180e301404bc38d06f5015e02b8c99099a1c0202bc22f0196151430082810c9638b402b8ce9090605d202bc0cb012e151430084af050200b411785c11c5a028c02b88df061a0b4416782d3060e03b40ba810103ee08e40cf82210cd60f7c1a7807d008602ba080c2a90471032e016822f0b82032c24183e1019638b424188df02ea189408040cb9c5a3ad40ba802d19d23ad411785c100ae38b446f830d07be032a0b2c0ed01461a5401c80d706f62e441e78ba2819712941a782d30a7e118423381b7031208e40518165059a01f40b680430195059611c82d3059e0b4433e8165040e36a414d416584421df40b2422f812e015c716802d0a3616fc28a84af045e08e40ba8e9709060aec29f422f8a36145404b84af00ae00b475a8691046a0cf415f84590cda18b4170853e812f17dc26284570d1d015e716896f02ea00b42e185150a36120c7448ce90bee19cc33682d1059e0b4c257829f0c5a08740db8da8805b1acc1c08057005a120c0248c99108a159c2c184090896312c2a382b1045e117434681950cfa025c0b5841701ae1c641ca40978906126c24782b10f9e222c43e8097115108be241849b091e08ba2a3c07d08130e0401684830936123c11786030bee102476c43818906073c716802d0701015e01684830936123c28a85ad0e52015a1cac37b014601f45888ba5173a289c5d14121904203f43f3402d8b5e38b43598c9907be00b41bd848319d20b3c46f85470c020d3c0e781210b660e5462583e51bd61234035816582ca05b21cac0ed00360e522a3c5af0a8b38b43488e8902e91176300845c8a530cbc024816d09ca38b402287290b5e067c3b6821a8a270f8c0244491858619f203fc90b00fe23921b7c0f501f2083441040c9851201a406481a8823b0d4c4e7835081930dbc08e86d5051201a43ce850109fe0ac40648491086a115c24884df89361aca064c117019210d4246811286df01f473586d51d31047671a86b30daa0dbc1d9811d05121f9c08d848f0862091c0b4844112261a8c483436f85122d1a08ec6d505120dbc08e82b0897f03643d08476895b07ac10b4249849209bc2e6408d811a0bb2022c313110a14c402244a792420962250c23319e5114e6858368826b129c09a44438bbe12fa0e0c1c10ed10eae1ef8521075619f46d589f4881f103c09781251625103e5cd81291621102629083df09f213dc2f9818487f71a04152439d88a628a401f8a20872b0e54605838918290e561be8371181d06b635287ea827f04a41ca812f17ed049e23e81ad012a049c09f438f871e) (ReplayFast.packedGroup 6 0xf6c3f54165829a210a09cc1d50842099a093c5cb199d029e1ef804881071a743e04035806a049c04180a70ae202ac19381390d6611ec15882a307a6094c3f387570d9203d424686bb0f520fa43a6869a814f08d43ed4035846a1f6c093832702ae020c11b8235044600d44018165014d00d611a812702ae02e404186b3060e073c2d885bb0b7a02ac2b88bed17d609cc1148be9006a2c82093c7c3020f05a435940a78ae20ac40fe40838d66020c11b823502d6098c359848f0f85020e35983df086208d43598169068205ac12182370446041c3f787d9046a08dc0e480a30446020c1ff85710faa16745e5865d03ce029a041c2230ace16c404187ad0a92049a0e4c80b0f6620440e487f0820f1484385867d0bba187c05381eb0f66204c08387f083d7079c19287c483cf0ffc3eb81070f59029e3fd87d107fe202a052c11b01fe368c05340378d6613341608237014a0b642bc82db065a0c140b5825500fa079c36381eb006e1204305867f0cf214541ce83ef04e1079e03e827703ce182c774803703c1079e03e827710ce19fc2dc88d100fa00dc0f381e104ee3ba433c894f05f309643f3427784ee040c2fd82f9023500de2fa803702050be64a786870a9d095612a870b09f614d4168871085eb0c0417f884685cf02542a483c485ab08cc0f584a085a3174433b42cd8eb6086a11ec311032e08f20bac48d02ea3282021c38b00850aee1c6804285670e2402142b187ae010a154c387008509ce1c2804284d70e440214259888a010a128c37d008509261bb804284730dd4021422f86e2010a114c3930085031615e80c4841f08cc12442098b6a02ea074c54101d106f611981bc818f1234063410b890e042a0fbc2d704e5075e0eb86b283a3211435941bd865e0b9a0dbc5df08e9069e15982ad1125068e7138a1301e50606009866282eb120424f83ed144213f420983690016341a0b2c6bd0fad056e1c1804281d703ac16a41559376141a0a3c44d008504fe3178576827b14f423841338182045c31b8da280ab01541d84111985204a45ae410382060442090c48d096d040e0958102822713ac3da4035806a035a088c103024a04a4594410b8bfa0e62075c13301d504060808125025e2cfa080cbf502522cb2079c5e1076a010a078c47d078e0512075c12b167d035e6ca80eb06a503462e58356819b134c1b640b1866222c435188dc815f1a743f640978fc21aa43f6407f87660ac4021407b80d63a12019c3af0066010a01cc039008501c61a38042808b0c2c0aa40438202044c0b4811300f6035c057804512ce010a022c071008a035c4248551012e1f3a03dc07b00e2205a03dc04501ae212423f883480e301c403d811309061d1c45e844f0226120c3a388bd008a035c42481a511d23264352891080f701c402280d7109220d40c0882c80e3035c424804500e2033435a8611106901c6089861100fe120430582c100e632c403e82fc808b044c068811300f6120c0228747117a1b9437887bb0d4a03d4058811309061d1c45e80070bfe18440e7807101be13fc76c852c808b011444b407b917e03cc08986e50de2044403d811301a305a43e7407b8dca1bc43f3807b0163355c410407b857e18dc33e8679099201ec03b80f101be13d40d382350a4d01ee31b81130dca1bc43dd80f5093e02c2022c6e50de2042c02280d10fcd0116089816900f60114090407b80f6042c37286f1022605a44b3813d10e61104438413d81a222da085c1130216208402286e90e4a1b9437880d7109205a412c85dd000e355c090c8750d3e21da085c113008a01ec15f86370cfa19e4264832904a2221c31b867d0cf2132430b810b07c6011a085c0d7015e010c30d407b917a06b4022c113021601ec0228121091a0fb407982bf0c6e182433e41218fce044c37286f1022305a4068885c808b094406b80ed022601140858111099a0afc1bd80a3174201f40998b10822301ec079c69d117901ee03d80f3117d02c624682bf0c6e10e4764845508d602c2079c25101ae03b40898045039e001c1838c99002e120c2a68ed7117a03cc1bd80a30ca62eaa03dc113106a326400b816910fa01ec42e410b9042044c37286f102d2355c3e740d781ae040605788a881af05ac08940af8d4622fc05786a91179032e00b8598816319e42f1867c812f01fc089807b117a1fe464c81ac80ff22f434e883480f7044c45e869d106a06ec03d80a31092025404b86f3117a055c3dd80f501a2355c41088b70d02120424683ed093e011c31d863902da073c0038405083211c4332898a80f7025c379807b00fd025e08986e7034a21240b588bd0d5222a203fc16b1da501ee18986810f7603d4244813b01a2355c3f38821091a0fb424f863b0975010e04b8849108a035c0768043120e23f443882f908fa051c19386e5142e1bc403f40439092005c03d80430162242c43781f911e502c606c86e50de2110403fc7cf0fce0dbc3dd40438c92010a03dc845112e212423c848301b21b94378807f1a5e1074188819b127207cc2ee886f094e11040ad87bb1042242405480f50c6a067c03d8cca80ff212400b807f039e001c01286010bee0dec0518527095e2e9429a8ba70b1a22ea03fc01700fd025e0b48096815f1ab400b8830812f22a400b80578d5a1faa022c16b01ad010e40b88451065)))) (q (q (q (ReplayFast.packedGroup 6 0x18dc21d85a106be01841bd8067062a08cc11083e317de03ca0b7c233035505ae3f3830f027606bc197850b02d6083c155825882d7039c0d54039876200e20a1c6750c6a050a0b4c4c70c51042609d81af065e0c3c28580e702d204240d541698d66056607381671c6505560ef8ee90cfd050e686836b007104b60d78ca5198d044e1f1822882131564137855506e503e6359830f090a04ec246822b0ade0c8a073c16b0d65037e06f830d18bd037e186804316a9036674a85e481a7002c70c405985560162062c0671a2102ce4e28116815f0fcc02640ab8622347c67481970ba215da039c28b0b4d0126135824902b62d9201bc0af004b00944b380370fd611f4359804901560c9c34f8073103a034c5038a170dca1f9c37884c280e718c415f832902d20c0c305824500ee01cc15e80e709c219fc13a8635073e02cc6e181b705020bac237820906f102ae359896702d2064a024c02512ce02aa012c0250fbe0afc06280370fd61acc0a1801b02d201244b780de80930314359847d02d201243f380d9088205bc40c40d98882217a024c6b3006e1fac06282bf0286006c0b480df09063ad42a0822308fa18dc024820d0cfa0f5407a850501b21f2450386eb0f0a15a42d540d9818a050c00d847d01b2206430787ba81b31414359804907aa120c75a8541018a00dc3f581430d661eec37986f70dce1e1409680d90b56044c2b581f31009037e359847d0326037c22087e70d3e123431b881d0cf219f450384c90c361b9411f813e81bf1a7c41c40c5806e1fac0a1830303a203e406280df0fce1a7c074c4411071037e181824506520744160863702e2188c0aa80df09ea01a46a084dd088603a408440f983a202ae01b87eb004a1a7c4134037804a1acc01a8037015602ec03b8147104502ae055803701f1048604887c281f3051c3f240ab806e00d400b80250d66148427d854101560afc266821f0cfd02ae4118815097e209a01bc6b3006a005c012847d090205a401b80ab04860aac29084fb08be12341dd87e71346133440a816f0f9502ae3598169002e009405587d70f960ac4266825b0f8902ae3598091008e0be201bc035006d0096359847d020e02ac01a802501f2048401bc2c10c1600dc05d88cd0cfe0f0c6e141218d6612040a181370f9208b425386e50bba1c9c396821507d21f9c20a81ed091a06046eb8ca1048618cc1b440f98d6602ac012810708fa0c7c0488047007e1f9c6ab8a170de61b9c0d280f90fe618ac17b83250ace097c40240f9890200d4160860b017609c44664025804a041c05580170286217c41c831f01f2355c0ac86f300361b9c01b865881571acc055896709021fac08381210582182c33f819303f228a402383a304c507e63f3856905ed04860c9847d0d3e183440e40ab8fd6041c012847d10be1a7c41c8d5703a21bcc4948818804b1acc0b48143004a0744090803709ba1fac05581f903271a7c3eb412184f60ad43e140bb806a0b042e2825481571f1c2768812804b0e2c05d814307ea03b40c9827b0d6611f43408483002e3ad40038307099e17742fb80ab065607cc0518025080a0e344b58441049e04843f3438d894e13aa055c0170c9e02e45ed84a70f9202ac40240bb8d660e2c24180171d6a001c29a84cf0abe07cc05d438b871a11f41c584a6871b1f24276881c871717ac3f742db80e21f920c8c80102ae1aa43fb41578d6605a43e281570fce200435287eb0122011c22787fa82af111c400406f80de0baa048c2db02ae064404883d50fb21ebc23e81a50dd6096c3a987ef07a20f1215ac7df0fb217c43d7419182d60b6a0abc2db02d60b6c1c582b502ae143404f8199060a00d415581af186619840c885b300710ad6155816b0b01024604882b507170e2c0ccc3d503310e2e182815710ae0dcc2d7800883331f6c31f819887131abc3db42b585b605ac15a43878f82025440143858b6616e464b437b835e15b410b41b78af206da1abc68906f5084e2208447106d04f61098356811b023409e438393321f821c0c1670d650df61678c4e86f70dec5b7822f16f50dee2eb804319190dde2ca84e6865b0cb45b385d719090cb602183768577352419682bb02022d9c2288377845e2dca15dc24902b62d945958451024a2cf2154ce3d081a128c139c43300220da2114c2bb04520aa41398b5c857731a45ad82bb18ed08a65ac822918d50a766328e3505390dd642d86ad10c10dc637d8c4b0f1e332a1a3cc8b0bae2db2128c34704a2080c5bb436f891a33941de804c868f2e142eb8c9c86870d0c5b582b317090d0e021820319290236046847086830d045bb822f16d50d0602185d719110cf615682f2866313a4287432d825e010c101826b181a352460d41718c6e05c215ec2bd0c1624ea173c2ab0929096e23e81a5160a0b9a0e5c1af065e32e432a400984620cac0d783051aa2072c0048983198e078412d8ca2861b175c1178b5285ff0b3c72642fd87920f2c5f242db85560f8212fc32b04bd0aae1ef86b285470cbc0d786da84ef12344fc402384fa008a0a6c14d0205079e0f388aa84cf0f9c2d9821a84c719fc6588ec51451069e0d3889f05562252129c27f035e12b211bc6a310c5075e34281d6813b06cc0d7809c846b176431e41fd96fa08bc5b841eb807600ca0f3c6a31191075601f804c8393) (ReplayFast.packedGroup 6 0x8cc24582a4805f1acc01380e702ce00c41878019035e04ec0d484ab07fa07fc719804e804f1acc073801f02ce0c3c09d82e505be38cc02a401f8d66121418780310e7e003c00c80e7003e0b0c359830f035e04ec013819f02ce38cc2ef8001035e0c3c0de81e902be13442678142803f1acc0b3800f0062368c242830f0e7e006407381af027600f40d3832f0a16067c00f82910bce026c02d8207005e05540f4402f8d66066c01784af011e038c03a402f898e133c33d401f85ca00042ef829f03b2007c18784d1005e07a201ec6b302ce003c0188da3061e1f9c00c81af027638d409c84ff03520a445468421140900c6359803101ce00640ce81a70586068402f806900da004c00787e7061e059c09d802f0272016c3238e8b0d0607fa018c6b301ce00640ce82c300be01a41878167005e288a007c6b30032039c1878167090a003c511837f1c2e00c40ce8069058600ba018c6b3013604341f9836e801f1acc00c800f001601b4034822b0099003e359800f0032039c18781af02ce04ec04d805b04660814030803101de061c07c40318d6604ec0b3830f01ce0064007809b00b608cc102848d006201840d780e3007a07a404c81ff050e11a4341836f087210d44bb828902d219ea04cc1af03d200c411982e50b2e0934013819f047a01d64bb867880c31acc01880550b2e0934147819f093e03bc01e823d0549016e18781af025a038c2134055835e0a1c176800100c100c60d784ff03520a4431b80010a6e0fea007c01901ce0c3c09d800f00260fcc06180dd018201540d4805b0c6e00c2030c5370549016e359848d08710156359848d09fe140421f4031835e06a4197850b0396110c1fd8555046602f2017ce330205007e71a80388033006400f803080331acc00c8167061e039c00f802f00b60184242848d093606ac359823307be01d438389830206015405740758d660f7c11981af04fe086c0f187130361018635981670032039c02d802f003e0c3c08d81031c66040c0aa85370355016e00c80e70585015635984971c66094c0c58707089208ac21c404f83c200f4096403181ce02c2017c6b30032039c1878167090a00bc018804f04661cfc02d8061034e0b0c3f381390eb601d402a8c2480eb181435680ac80ab30ac1e78bdc809f1acc07380310fce0064017830f02ce1214161807d0e7e016c030821b009e0e0c09c875b09ee1484482404f856e02aa018c6b3003200bc242848d009e00c411584370a72126a027c01f01ce05bc359830f1446059c2428767091a0064017801f01ce06bc09d821b042e06e416c82df0c3a11c403083a707e210ec66682c300fa1acc0ea83a907be333c027402f8d66059c322401f8d6600640b38055003e0264359802f0c8a01d4030855d00990266359802f01ce0b1415b816700ea0184055401f8d66007c00c80e700aa0b1415b8167013202aa057c6b3091a02bc0818ca101dd02ae3f3811b0c8204e204cc6b31932123404c83a10aba10d204cc6b3091a1a04242813b007205f40c188d703de0044659401f8d6600640738055058a0adc1878c990d02059c0dd848502760264055817d04160d341cb801f091a0d7c1f6847101b233dc511817b03720b8c3f540d9839203aa00fc2c5056e1f9c08d86410662007c08884e318a102ae35980990032039c02a82c5056e059c0dd80ab09b6128c27984fd06ba1f9c08d801f82061424088838f09d212e46168b6318a203f400f40d789d2195c61640ab8d66026400c80e700aa0b143408167090a035c246835f01b20734200811701550366359848d0d02121409d835b07da042c76f8471095e0edc67a40d78d66326408d836d0206002c298835b02160634719823c81331acc00c80e700aa0b1415b8c990132035c291811281af1acc04c82c5056e3264279811281331acc187817d031e035a02ac01900aa1acc0cd84fd09e6039c24840558d66066c2548ec302fa121449c8c990032059c02a803909e2147c04c85130235026621d82f880ab1acc0cd84a91c5a3b0c64c801901ce0c3c0b38055058601f44b8851901b2288c33e81db059901560178ec300b619a200cc6b3035e059c197809900323b0c0cd817d00aa00bc4c1822109de13e401c40558d66006404c819b1d8605f47168543065e0c3c0d781870ab6288c0ed82191a160a8c277803880331acc04c8543065e04ec0d7828701ce0c3c0b380fb00aa288c04d80630696076c00c40558d660cbc09d81af01320a1c07d82930a863264187848500aa12cc25884f30442089c0c1817e80ab1acc07d809901ce150c09d81af065e0c3c28581670212063c1ad818d0d6637a464c8e33047a1acc08a83e31a3e01541ae8562822b1acc079807f01ae1e742b141098d660c3c242813b02fd03ee3598099065e0c3c0d78485027603ec1bf80e302fd03ee35980991932039c16582a1096a00841878681027606bc197850b04f6059c0dd810903960d6c0c68115047a136c27b861304421f9c3ca837501f6308c6148b3b183e12e400f41158d660564084c6b30132039c16582a1035e0cbc187848502121e540ca822082131acc187814d14450266359832f01ce0c3c0d784850212288c1bf8099022a0b2c0b58233042e1afc1aa814c82d7039c15281158d6604241878a23013212141bf832f035e05ac246810d022a)) (q (ReplayFast.packedGroup 6 0x1f2074c2370d52005c3ea40d981aa09643f38061005e137c6a482bb009e01244218d1481ab03cc096807e819312ac65d813e817718dc161409d8b4626cc31e40719a72043202cc3cd17c1007e1e483cf17c5007600e801f006a0afc02c870b099e03ea00fc01715cd007600b82ab003a007c086802f08e6013c03880bb0a82016404e80170256088c0178017019220ac41c831706790326111830101ee1b9c39a87e1062e1c3a05dc01f055600bc0868473009e01c400b809d017603540f340bb8556007c0868473003a005c027802f00e202740a286e5026e02ec41c872d07ee03c205dc2ab003e0434239801d002e013c0178071013a051437281370cce1a8c414872d07f203c204ec1090f7101c600b80350176009402c801b0f6a1f043db87bd0a820bec120401f8a420aac3f3801f01d2027406c812f020e01c4012856701910276155801f01d21f9c08286a7003a14842c1846308ca016c3f0811b0cae00d403880fb09ee176c6ef833b067e106c2ec814705da02741088bb3175e2ec40ee8b9281d3039c3f0401f8fce03a41558381002e00fc00f40e98666005c3f382ab02da016c06c80e8820b005c155810500b6041c06c87e701d204be220882881d31a8c0744105830a177400e82ab007e005c08283330fce007c0b641058fce04143f0410f9a72137a082c521002e0aac073803500e201642b385410192199c41382f70fad03263d682f70f6d007600e80e70556013c3f08017007e0e0408687e7003f1a8c41387d7055a1104082815310710076155803f002e00740a0805b020e036408787c11056209c41c831b055a110417987e70446016426c894f003e00b4097870702c203246b6410f803a0504351805b05560364083881f0f7220a418086dd0dca1bbc3d287550f46043c2b3857105ce08cc403410f86420aac26f8473007e1a6c087861f077e23d40c241418a42005c155816d006a01c401280bb009601642b387c10f6e1ed46ab82f70a821bcc3f3879b005e11dc3de401d802e052c00e801705561f9c1c3816d005e0e2423d82f5006a009405d80590f6a1ef400d8140803b041c00e83868297148400b82ab070e052c083801c829705b42ce80710d420e2200ec6a30039051e355879500fd04c601a82c2825f148415584d705cd04163518105103904ae40f86a3104d007600e87f6822709bc08884f50226086a094c04903ea01fa092c0610d61048e41585490fed042635187c081fb190427b863d0bb20a6a069c1d701f9014e6068b2d0472304a021c0530406010c555405392a60acc4a34001860a08c40d781e10002014c2a0832b08060c2205bc0d50fc9024e3df8037108101c601a85c880530b7c0a5814c800b00a41288029000a0d02025c7d7006e1eb2002cec5000a00a42eb812f182d0016025802904a20d042658b771a9239e400280af083e1f9a025cb5f005209441a081311d8a2cc2014c029068a0d0c014807100aa056c025407181a6376408483d50b6616fc13380710052284c214800500861a645c340718052048c03884f31a2a0044509806108a20d141ac8093087211c430f83b9016e19b431b84111046202c18e85710eb1048e02189588213043450940d3942601841f184de8097010c5c040298052042406980931bb2038c64a8c531a2a1144091804b04d6324a025c04b07c6160c2df838518c635bc1bb81bb066a20346368bd1187206fc6204123985e048c60840e388b6018409280eb001a002c1b4817709460d3c20380e282132bb455884cb0c51034e0148b6b01a62e12014c09304062dac4ac80291712135411d8353001a002c22d8177021100a64ac80930052001421784fd0df604941b4800b01d500a62e7865f12b2024c6918b49087a0fd40148b3108b60184092c2a91a9503060928159018104960aa8159025103060aa8b7102b62e0c509815507ce2c8c0a384f308a203045a0812502562cd45b18c39169a0f8c38983691bb216e42df8b8f02ca2d3c00281e504362c7c0fd81c711c104a6021812908a230c20acc0d302ab096403e81550bae07f46a480af0fcd05565be812f008630647628c8e829b0b2c2c882c8828704b470c807e8203210c0804115822a08bc1a3403d807a31840218b5681a7034c68a412d810200bc22d40819a920d3c0b183510946020403f411d80fa0126024832c822b0d1c0218b788227145401a8113008e02c2089c5150b7e137c02d803502da0f640584111895e09bc249410d80c2137a085c6c10f5904260308406817702ec35940fd99d61aca053c0a70d6503ee12a86b2809b013435940f984ee1aca077c1750d6500fe01f86b281d7047435940c7818e1aca071c39d0d6500b601686b281b3091c35940c388621aca060c49f0d6502f613486b2815f060c35940ad94521aca04dca210d65001e00386b28133288c359408f839e1aca03acc990d65018624686b280b7123c359405589321aca028c4970d65013e24286b2808f120c359403d84060acc5a940319cce38d410d402f808e1aca013c4f30bd1007e02886b2803b02543dc40198d0202c2007c6b3090a04ec0b381af061e039c00c800f00621cfc00f8a230136009c197850b033e092c22182ed08d23954142877d003a1ce401040278586046c0a6401f804e039c00f8031061e00640d7802f065e067c2f3809b00b6) (ReplayFast.packedGroup 6 0x2034005801300ca0e0438e86b9003a001403f83390b6a0a541658048807f004c032801d0702005c00284d3007e0224087846301221c7435c834b00ba01fc2bd85ad101a0162048c017011206742b982b9026a0b44039c1c501610176005808b003a001402e85ad00e5022e00280d081131f9c1c082c904c2021e08d864101ad00fe00b8149000a171c269800b00ca00741c0804f007e010c19c819d122a086416981b5132a268a032c38100c9021600282c904c2007a03ac04f008900b60168d49047619fa00bc01700b600140618075003a014203ac0b1020e005a033c01d0161005e033801d002e025a033c2f9002e01960308005021d005e00b806501ce00ac4f0406581ce00ac002802f006a02e403a808f014e17b42a082b102ae0194085847d0c4e0692032c2db17cd005e03287e7088e005c3f6406581ce1f9c2238259003a024a02cc2950596074c010805583820642026c099017a0b2c112402d80fa00b402683e301a900b602883e30ce20be401f80610bde00b2028c07d009b001406c40498042007e0248c71003e31ea024c2fd00b231ca01bc7b7006e209a021c261059202aa01ec21b065e086417081b319820a0a01cc3ad0091009607380250f5d006600e8005003100ae00e8005005e0204158802b007201f406a4039800a34540b98451020100ae00e8005023900660d1811c80233b1404c40058022005c002810715cd00460028107012d00160908011012e005c02a801901e20244155802b008600e40b6803d009e16dc2de8233000a048c17880e900a201342be86fb0c6e0212026c319009a0d9c1b480c9094613f4065867d00ca375c15380a901ea0572026c00b00ce14c40268363045602b43cb85f8809b37643f383710706033a021c2ab0e2616fc01380de8057088c0218055012201340b6800f01ca036c01581650d85013604b8055003203c404882ab0b7200e40b6818b0b0a003a021c097002e006407880910556010c00285b90b4600e46d98dd904fd010e1118011012e015400c80f101220aac2a082590fce01840268039008605b42e1804f1bd602fc00584710c8615f4115404d80c20aac38980270a3614544ab81108023025c02a801901e202441558467002200e438985bf04b21f9c72b804d055e04ca008c09702da01540a78e3308da11bc230845908ce005c07880910556376400880c504fe086c12b82d5000a088c046832f010b0e0c06e4011855637ac008853a80e738b4058406981a602c2032c16d1c66102c67a405580d2006407880910556015403280730b7e08cc01c80431bb21e3c035842b06d20184254816d009e02246cc8087014211c404282df0441022602780991a1e0b3c169808b044101ce04880f10032015403282ab055e01cc05a8d111a761c3438e8089065e018410c84530efa067c01c84350b720fc40b681111c5a031a039c055012203c400c8065055e01a4155821b0cc200e42dc89a1069205b404d82cf065e0df4059809880cb0aac2d98575197600e202ac01901e20244155805100aa05b409d807300ca02bc2d985af0aea00e41b483651bb202fc00882ff0a760264238880d07e2003c13e8110815f0194078807302da040c034801901220aac10d8dd9007213d404d82cf065e02640d480bb1019026e250821d1db60b4c050809880cb03c403983dd02da04ec081806900320244155809b018202bc6ec80650072362417785b909ea01e40f2840f000a371c0e18357100503060788019013601cc0b6810300d20b3c04c8d991b12019c05dc16d0122003c00c80f1055600e408a85b905ba267434c80c0815f08642ac82d31b32026204dc2ab07ca026a039c0f102da040c034801901220aac2df8233007237640398d990892026405e866b026101ce15580f1003216fc01c8dd9012208cc2db816d020602bc37d8073101a02641678cc4815f0aac07880190b7e00e46ec85bd000a05b42728091046616dc1118103054e038a034c01901e20244155898300d202bc081805502da0a9c1bf80bb044616fc2db85bd09ca00e40028dd901c7332c06ec12302560bc407483370e661bc46ab40bb81e201a44c1800b00320244155866100721c4c0608699022902be03489830016003400c80f101220aac07f8dbb00c20cbc02a816d027602ec33080af007210d40cf85b907e238b432d80c78a3602c205dc061055616fc2db80391bb205dc215895f044102be15586610436026e2d9803880d3260c00c80f101220aac034809b020636ec14c876b00721c4c2df821a8137260c005801901e20244039828d1b7501ce155812508ce05e41f880390e2616e42df86710226086c039861480d30aac17c401985560be4155801901d600ec155801901d600340b6804f00a204ec0788099017a01e416b80e300c60d3c25283b908e201a4216810301760b2a034c2ab1a9208ec33a80b080c70fb404d80ef015e36ec07c8da6803301440b6804f02760aac048814f1d7a352c71e871f07da037425180c708e20b7c17480191bae10dc6ec8449017e088200cc2e905be0244155801900c601a411085b7042d00661f68369022e03e400c40c7894611b421982731cae00440d98ca1018e0a5c17640918122066407980e70f9903ce0cc80e8812303cc048816c81e705b402587ad08fa0f5403a808f0b3a1a2c4d340f18556))) (q (q (ReplayFast.packedGroup 5 0x2004c01700160cac07380350146027c0d782eb020e01bc004874b1b12085a000c2eb00de0004163400f803a00ac0168018801b003c00640118106024a007c005005e007417c400d801a002c0028107006a005c2a5808f000e18442fe85530a9a354c163826f09a619342e48e79007900360058005005e039c3f384470125002e005816d00b60014061806700a1002e007800d00fa0e0400283130616002c06a8d15023a09640a180811d8a018c3f3400b801a01f4027800a801f003403e804f001e002e0058005028600e408681a2801f003403e800501aa345408e812900210036007800d003a004c1658017059201ac1b0835f0082361c039400f803a004c16482cb048a0c2c00b800f046600341c0804f00ca0db46788283009a158a009c00d003a0e04002801300e2005c1978e35002a1c7403d82570539005671a8017065e0ae46d284fd0469004e00e82610702019404387e6801f00340278017001e004c006801d002e01ac1b0806d06be00c4044832f01fa0ae2009c00d003a0b2c009836100d1004e0068017009e003e002810d0199003600e8381009e04ec00b8065007e004c0218015001e0b2c185873f001a3624014802100450036185800509a6013c0228295001a09e4045801f0bbd00a600e800f05960c2c00a801700ca00fc021804f00261cfc00283811b120084050803b0071008600284d31db609e42ef8127003f1474019400f802e001400a84d3003a019401f8013003e003c18980b0801f005c01f804307020124014800f0fce013c02c8021027100a61c0813b06163b446d180a503ee14aa00fc017000a0054269801d00ca010c09a8d87046a177c00f830b023e14ba00fc01d002e0194002801509a6361c0e282350c7a04d4021803f002604ec0078021031202742e3801f1b4a0844285815100a9007e1c0804f002e1c7408c8da30efa0bfc3c94015803a019401f8013000a00a400a82cb0042007c32889e08093130415c4015802e08cc021803f0702013c002830b0e7e00540248059823201366d187928093091400b828300d10056185813b026a005407080750846028472d81ea802b003400a81f0805300740328043007e004c1c0813b002e00143bc8201040e1c746c482b9009a04d402482cb04ba38fc132829504da04f401480328093007400b80051b4a16a411a40438702010a01fc017065e0222009c00b00ca00741c08017000a00fc119880d0026012414a8043059600840ce82b91bde03f400f82350a2e051a024c013007e007402480b100be0e043bc8017046620340e280790ca2390c12b8def0109012600580050671004e00b803f0466) (ReplayFast.packedGroup 2 0x1dc007832b0d02011c0478007060e154c2a08619000617542e9808d00c2084c3f340058002005c00580e7001a003c009854b0016001c00b80e7001a003c01a8005058e034c136857509a61724013807d0bda0ac402980b70f5d004e0c8804b006e355c37986e7034a0042000c009002e002c073800d001e)) (q (ReplayFast.packedGroup 1 0x1f8401287ed035a000600581070012002c073800d001e00d40008191000a01dc076801b000615942c98ba9012a0042001c00d002e002c0738035000a) (ReplayFast.packedGroup 0 0xc00080568007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28377 : (runProg 6 (evenMask 217) (s28377,get4 s28377 0) p28377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h44 h64 h72 h76 h80 h84 h102 h103 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u38 := (R (R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84) u102 102)
  have u39 := (R (R (R (R (R Z4791 u8 8) u20 20) u72 72) u84 84) u103 103)
  have u63 := (R (R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4810 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1177,Z6248,Z1177,Z1177⟩,⟨(R u44 Z2151 44),Z7232,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2983⟩,⟨⟨(R u1 Z195 1),(R (R Z5321 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,Z6484,Z1380,Z1380⟩,⟨(R u109 Z2356 109),Z7723,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z525,Z5660,Z525,Z525⟩,⟨(R u29 Z1510 29),Z6681,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2617 113),Z3491⟩,⟨⟨Z926,Z6064,Z926,Z926⟩,⟨Z1828,Z6858,Z1828,Z1828⟩,(R (R Z2839 u103 103) u127 127),Z3811⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4839 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,Z6286,Z1200,Z1200⟩,⟨(R u44 Z2198 44),Z7312,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u63 Z3000 63)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5353 u20 20) u84 84),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1410,Z6528,Z1410,Z1410⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7810,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z564,Z5863,Z564,Z564⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6744,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2671,Z3547⟩,⟨⟨Z981,Z6102,Z981,Z981⟩,⟨Z1854,Z6906,Z1854,Z1854⟩,(R u64 Z2855 64),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4901 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),Z6408,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z7526,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,(R Z3048 u127 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5397 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z6572,Z1452,Z1452⟩,(R u49 Z2530 49),Z3320⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5984,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1649 80),Z6777,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2734,Z3637⟩,⟨⟨Z1108,Z6150,Z1108,Z1108⟩,⟨(R u38 Z1943 38),Z6957,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R Z2887 u128 128),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5204 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,Z6444,Z1341,Z1341⟩,⟨(R u109 Z2319 109),Z7646,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3067⟩,⟨⟨Z502,Z5424,Z502,Z502⟩,⟨(R u93 Z1493 93),Z6616,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2578 49),Z3385⟩,⟨⟨(R u80 Z756 80),Z6020,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1801,Z6835,Z1801,Z1801⟩,(R Z2784 u102 102),Z3733⟩,⟨⟨Z1142,Z6198,Z1142,Z1142⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z7119,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z2952,(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4816 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1181,Z6256,Z1181,Z1181⟩,⟨Z2171,Z7244,Z2171,Z2171⟩,Z2987⟩,⟨⟨(R u65 Z232 65),(R (R Z5328 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z6496,Z1394,Z1394⟩,⟨(R u109 Z2362 109),Z7736,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z550,Z5711,Z550,Z550⟩,⟨(R u93 Z1531 93),Z6694,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2649,Z3498⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6072,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u44 Z1832 44),Z6875,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2843,Z3843⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4852 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1223 u20 20),Z6362,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2229,Z7347,Z2229,Z2229⟩,Z3015⟩,⟨⟨Z300,(R (R Z5363 u20 20) u84 84),Z300,Z300⟩,⟨Z1414,Z6540,Z1414,Z1414⟩,(R u113 Z2511 113),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5954,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1580 93),Z6753,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2678 u84 84),Z3575⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6120,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1863,Z6914,Z1863,Z1863⟩,Z2859,Z3884⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5078 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z6416,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2253 44),Z7542,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3052⟩,⟨⟨(R u65 Z447 65),(R (R Z5401 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6584,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R u113 Z2550 113),Z3335⟩,⟨⟨(R Z695 u16 16),Z5992,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u38 Z1730 38),Z6801,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u38 Z2754 38),Z3644⟩,⟨⟨Z1119,Z6162,Z1119,Z1119⟩,⟨(R u39 Z1983 39),Z6987,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2891 u128 128),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5247,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,Z6456,Z1347,Z1347⟩,⟨(R u109 Z2323 109),Z7689,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨(R Z506 u76 76),Z5466,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1497 93),Z6624,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2589 49),Z3454⟩,⟨⟨(R u80 Z813 80),Z6032,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6842,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u63 (R u39 Z2795 39) 63),Z3756⟩,⟨⟨Z1146,Z6210,Z1146,Z1146⟩,⟨Z2083,Z7133,Z2083,Z2083⟩,Z2962,(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4823 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z6264,Z1187,Z1187⟩,⟨(R Z2183 u108 108),Z7252,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2991⟩,⟨⟨Z247,(R (R Z5338 u20 20) u84 84),Z247,Z247⟩,⟨Z1401,Z6504,Z1401,Z1401⟩,⟨(R u109 Z2421 109),Z7742,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z556,Z5770,Z556,Z556⟩,⟨(R u93 Z1535 93),Z6714,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2653 u20 20),Z3506⟩,⟨⟨Z936,Z6082,Z936,Z936⟩,⟨(R u44 Z1836 44),Z6884,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2847,Z3856⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4864 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1229,Z6372,Z1229,Z1229⟩,⟨Z2234,Z7360,Z2234,Z2234⟩,Z3029⟩,⟨⟨Z343,(R (R Z5370 u20 20) u84 84),Z343,Z343⟩,⟨(R u12 Z1423 12),Z6552,(R u12 Z1423 12),(R u12 Z1423 12)⟩,Z2522,(R u64 Z3275 64)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z5962,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1593 93),Z6759,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2682 49),Z3613⟩,⟨⟨(R u93 Z1077 93),Z6128,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u108 108),Z6920,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2870,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5117,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z6428,Z1307,Z1307⟩,⟨(R u44 Z2263 44),Z7586,(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R u64 Z3057 64)⟩,⟨⟨Z465,(R (R Z5406 u20 20) u84 84),Z465,Z465⟩,⟨(R u93 Z1485 93),Z6592,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2554 113),Z3352⟩,⟨⟨(R u80 Z711 80),Z6000,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6818,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,Z2769,Z3651⟩,⟨⟨Z1131,Z6182,Z1131,Z1131⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),Z6996,(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,(R u113 Z2921 113),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5270,Z141,Z141⟩,⟨Z1353,Z6464,Z1353,Z1353⟩,⟨(R u109 Z2328 109),Z7697,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3087⟩,⟨⟨Z510,Z5528,Z510,Z510⟩,⟨(R u29 Z1502 29),Z6660,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2603 113),Z3460⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6046,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u44 Z1820 44),Z6846,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u63 (R u39 Z2807 39) 63),Z3773⟩,⟨⟨Z1154,Z6218,Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z7176,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2969,(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4831 u8 8) u72 72),Z35,Z35⟩,⟨Z1196,Z6276,Z1196,Z1196⟩,⟨Z2187,Z7263,Z2187,Z2187⟩,Z2996⟩,⟨⟨Z281,(R (R Z5345 u20 20) u84 84),Z281,Z281⟩,⟨Z1406,Z6516,Z1406,Z1406⟩,⟨(R u80 Z2476 80),Z7761,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R Z560 u76 76),Z5840,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1556 29),Z6722,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2662,Z3542⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6090,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1847,Z6896,Z1847,Z1847⟩,(R u64 Z2851 64),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4887 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6390,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2238 u108 108),Z7504,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3041⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5377 u20 20) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u12 Z1432 12),Z6560,(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u49 Z2526 49),(R u64 Z3284 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5974,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1637,Z6767,Z1637,Z1637⟩,(R u113 Z2714 113),Z3620⟩,⟨⟨(R Z1091 u81 81),Z6136,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z6949,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,Z2878,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5193 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z6436,Z1330,Z1330⟩,⟨(R u109 Z2315 109),Z7637,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u44 Z3062 44)⟩,⟨⟨Z478,(R (R Z5412 u20 20) u84 84),Z478,Z478⟩,⟨(R u93 Z1489 93),Z6608,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2558 113),Z3373⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6012,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1765,Z6829,Z1765,Z1765⟩,Z2778,Z3684⟩,⟨⟨Z1135,Z6190,Z1135,Z1135⟩,⟨(R u39 (R u38 Z2032 38) 39),Z7029,(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,(R u113 Z2934 113),(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5313 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1358,Z6476,Z1358,Z1358⟩,⟨(R u45 Z2336 45),Z7707,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u12 Z518 12),Z5595,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1506 29),Z6674,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2613 113),Z3465⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6056,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1824,Z6852,Z1824,Z1824⟩,(R Z2835 u127 127),Z3797⟩,⟨⟨Z1165,Z6226,Z1165,Z1165⟩,⟨Z2144,Z7203,Z2144,Z2144⟩,Z2975,(R (R Z4803 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4811 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1178,Z6250,Z1178,Z1178⟩,⟨(R u44 Z2152 44),Z7233,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2984⟩,⟨⟨(R u65 Z221 65),(R (R Z5322 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,Z6486,Z1383,Z1383⟩,⟨(R u109 Z2358 109),Z7725,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z528,Z5666,Z528,Z528⟩,⟨(R u93 Z1527 93),Z6682,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2626,Z3493⟩,⟨⟨Z927,Z6066,Z927,Z927⟩,⟨(R u44 Z1829 44),Z6861,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2840,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4842 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,Z6350,Z1201,Z1201⟩,⟨(R u44 Z2199 44),Z7321,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u63 Z3005 63)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5357 u20 20) u84 84),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1411,Z6534,Z1411,Z1411⟩,⟨(R u113 Z2506 113),Z7835,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u12 Z567 12),Z5864,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1567 29),Z6746,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2675,Z3550⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6106,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1856,Z6908,Z1856,Z1856⟩,Z2856,Z3879⟩⟩,⟨⟨⟨Z87,(R (R Z5057 u20 20) u84 84),Z87,Z87⟩,⟨(R u29 Z1261 29),Z6410,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z7531,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3049⟩,⟨⟨(R u65 Z440 65),(R (R Z5398 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6578,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u49 Z2531 49),Z3325⟩,⟨⟨Z671,Z5986,Z671,Z671⟩,⟨(R Z1654 u128 128),Z6795,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u38 Z2742 38),Z3639⟩,⟨⟨Z1111,Z6152,Z1111,Z1111⟩,⟨(R u38 (R Z1946 u37 37) 38),Z6962,(R u38 (R Z1946 u37 37) 38),(R u38 (R Z1946 u37 37) 38)⟩,(R Z2888 u128 128),(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5206 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1344,Z6450,Z1344,Z1344⟩,⟨(R u109 Z2320 109),Z7647,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u44 Z3068 44)⟩,⟨⟨Z503,Z5436,Z503,Z503⟩,⟨(R u93 Z1494 93),Z6618,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2579 49),Z3427⟩,⟨⟨(R u80 Z757 80),Z6022,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1811,Z6837,Z1811,Z1811⟩,(R Z2785 u102 102),Z3735⟩,⟨⟨Z1143,Z6200,Z1143,Z1143⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z7120,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z2953,(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4819 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1183,Z6258,Z1183,Z1183⟩,⟨Z2179,Z7248,Z2179,Z2179⟩,Z2988⟩,⟨⟨(R u65 Z233 65),(R (R Z5330 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,Z6498,Z1395,Z1395⟩,⟨(R u109 Z2365 109),Z7737,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z551,Z5713,Z551,Z551⟩,⟨(R u93 Z1532 93),Z6696,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2650 u20 20),Z3500⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6078,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u44 Z1833 44),Z6876,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2844,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4857 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6366,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2230,Z7349,Z2230,Z2230⟩,(R u63 Z3018 63)⟩,⟨⟨(R u39 Z320 39),(R (R Z5366 u20 20) u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u12 Z1416 12),Z6546,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2512 113),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z5956,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1581 93),Z6754,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2679 u84 84),Z3589⟩,⟨⟨(R Z988 u81 81),Z6122,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1865 u108 108),Z6915,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2863,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5081 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z6418,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7543,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,(R u64 Z3053 64)⟩,⟨⟨Z455,(R (R Z5403 u20 20) u84 84),Z455,Z455⟩,⟨(R (R Z1465 u76 76) u84 84),Z6586,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R u113 Z2551 113),Z3337⟩,⟨⟨Z696,Z5994,Z696,Z696⟩,⟨(R Z1736 u33 33),Z6802,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2756,Z3645⟩,⟨⟨Z1122,Z6170,Z1122,Z1122⟩,⟨(R u39 Z1984 39),Z6988,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2892 u128 128),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5248,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,Z6458,Z1348,Z1348⟩,⟨(R u109 Z2324 109),Z7691,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u44 Z3072 44)⟩,⟨⟨(R Z507 u76 76),Z5467,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1498 93),Z6654,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2590 49),Z3455⟩,⟨⟨(R u80 Z819 80),Z6034,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1815 u97 97),Z6843,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u63 Z2796 63),Z3763⟩,⟨⟨Z1147,Z6212,Z1147,Z1147⟩,⟨(R u45 Z2084 45),Z7148,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2965,(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4824 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,Z6270,Z1192,Z1192⟩,⟨(R Z2184 u108 108),Z7257,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2993⟩,⟨⟨(R u38 Z256 38),(R (R Z5340 u20 20) u84 84),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1402,Z6510,Z1402,Z1402⟩,⟨Z2435,Z7743,Z2435,Z2435⟩,(R Z3207 u128 128)⟩,⟨⟨Z557,Z5772,Z557,Z557⟩,⟨(R u93 Z1536 93),Z6715,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2654 u20 20),Z3527⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6084,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1837,Z6885,Z1837,Z1837⟩,(R u64 Z2848 64),Z3857⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4865 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1231,Z6378,Z1231,Z1231⟩,⟨Z2235,Z7390,Z2235,Z2235⟩,Z3033⟩,⟨⟨(R Z347 u72 72),(R (R Z5371 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u12 Z1425 12),Z6554,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u49 Z2523 49),(R u64 Z3277 64)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z5964,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1606,Z6760,Z1606,Z1606⟩,(R (R Z2705 u37 37) u61 61),Z3614⟩,⟨⟨(R u93 Z1082 93),Z6130,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u108 108),Z6926,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2872,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5150,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z6430,Z1321,Z1321⟩,⟨(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61),Z7592,(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61)⟩,(R u64 (R u44 Z3058 44) 64)⟩,⟨⟨(R u12 Z471 12),(R (R Z5408 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1486 93),Z6594,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2555 113),Z3353⟩,⟨⟨Z715,Z6006,Z715,Z715⟩,⟨(R (R Z1761 u97 97) u102 102),Z6819,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2771,Z3675⟩,⟨⟨Z1132,Z6184,Z1132,Z1132⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z7003,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,(R u113 Z2927 113),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5271,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1354,Z6470,Z1354,Z1354⟩,⟨Z2329,Z7701,Z2329,Z2329⟩,Z3093⟩,⟨⟨(R Z511 u76 76),Z5532,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1503 29),Z6664,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2604 113),Z3462⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6050,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1821,Z6848,Z1821,Z1821⟩,Z2817,Z3793⟩,⟨⟨Z1155,Z6220,Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z7177,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2970,(R (R Z4800 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4835 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1197,Z6278,Z1197,Z1197⟩,⟨(R Z2188 u108 108),Z7266,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2997⟩,⟨⟨Z290,(R (R Z5348 u20 20) u84 84),Z290,Z290⟩,⟨Z1407,Z6518,Z1407,Z1407⟩,⟨(R (R Z2482 u108 108) u128 128),Z7770,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R Z561 u76 76),Z5847,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6725,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2665,Z3543⟩,⟨⟨(R Z962 u17 17),Z6092,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1848,Z6901,Z1848,Z1848⟩,Z2852,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4890 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1249 u84 84),Z6394,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2239 u108 108),Z7514,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3045⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5378 u20 20) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1440,Z6562,Z1440,Z1440⟩,(R u49 Z2527 49),Z3317⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5978,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u80 Z1638 80),Z6768,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2719 113),Z3632⟩,⟨⟨Z1095,Z6138,Z1095,Z1095⟩,⟨(R u38 Z1936 38),Z6950,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z2879,(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5197 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1335,Z6438,Z1335,Z1335⟩,⟨(R u109 Z2316 109),Z7638,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3063 64)⟩,⟨⟨Z491,(R (R Z5413 u20 20) u84 84),Z491,Z491⟩,⟨(R u93 Z1490 93),Z6610,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2575,Z3375⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6014,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1789 u33 33),Z6831,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2781 u102 102),Z3688⟩,⟨⟨Z1137,Z6192,Z1137,Z1137⟩,⟨(R u39 (R u38 Z2033 38) 39),Z7049,(R u39 (R u38 Z2033 38) 39),(R u39 (R u38 Z2033 38) 39)⟩,Z2942,(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5316 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1360,Z6478,Z1360,Z1360⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7708,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u12 Z519 12),Z5605,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1507 29),Z6676,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2614 113),Z3467⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6058,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1825,Z6853,Z1825,Z1825⟩,(R Z2836 u103 103),Z3799⟩,⟨⟨Z1167,Z6238,Z1167,Z1167⟩,⟨Z2146,Z7207,Z2146,Z2146⟩,Z2976,(R (R Z4806 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4813 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1179,Z6252,Z1179,Z1179⟩,⟨Z2156,Z7238,Z2156,Z2156⟩,Z2985⟩,⟨⟨(R u65 Z226 65),(R (R Z5323 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1388,Z6488,Z1388,Z1388⟩,⟨(R u109 Z2359 109),Z7733,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z531,Z5694,Z531,Z531⟩,⟨(R u93 Z1528 93),Z6684,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2628,Z3495⟩,⟨⟨Z928,Z6068,Z928,Z928⟩,⟨Z1830,Z6869,Z1830,Z1830⟩,Z2841,Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4846 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z6354,Z1203,Z1203⟩,⟨Z2205,Z7344,Z2205,Z2205⟩,(R u63 Z3006 63)⟩,⟨⟨(R Z298 u102 102),(R (R Z5359 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1412,Z6536,Z1412,Z1412⟩,⟨(R u113 Z2507 113),Z7844,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5869,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6748,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2676 u84 84),Z3566⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6114,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1857,Z6911,Z1857,Z1857⟩,(R u64 Z2857 64),Z3880⟩⟩,⟨⟨⟨Z88,Z5069,Z88,Z88⟩,⟨(R u93 Z1281 93),Z6412,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7540,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5399 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1462 u76 76),Z6580,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u49 Z2532 49),Z3327⟩,⟨⟨(R Z693 u16 16),Z5988,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1712,Z6796,Z1712,Z1712⟩,(R u38 Z2748 38),Z3641⟩,⟨⟨Z1112,Z6154,Z1112,Z1112⟩,⟨(R u38 (R Z1948 u37 37) 38),Z6966,(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,Z2889,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5216,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1345,Z6452,Z1345,Z1345⟩,⟨(R u109 Z2321 109),Z7676,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨Z504,Z5454,Z504,Z504⟩,⟨(R u93 Z1495 93),Z6620,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2587 49),Z3451⟩,⟨⟨Z776,Z6024,Z776,Z776⟩,⟨(R (R Z1812 u97 97) u103 103),Z6839,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2786 u102 102),Z3738⟩,⟨⟨Z1144,Z6202,Z1144,Z1144⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z7124,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,Z2958,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4820 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,Z6260,Z1184,Z1184⟩,⟨Z2180,Z7249,Z2180,Z2180⟩,Z2989⟩,⟨⟨(R u65 Z239 65),(R (R Z5334 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1396,Z6500,Z1396,Z1396⟩,⟨(R u109 Z2409 109),Z7738,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3202⟩,⟨⟨Z554,Z5747,Z554,Z554⟩,⟨(R u93 Z1533 93),Z6704,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2651 u20 20),Z3501⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6080,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1834,Z6878,Z1834,Z1834⟩,(R u64 Z2845 64),Z3850⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4861 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6368,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2231,Z7351,Z2231,Z2231⟩,Z3023⟩,⟨⟨(R Z321 u8 8),(R (R Z5368 u20 20) u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u12 Z1419 12),Z6548,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2515 113),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u12 Z579 12),Z5958,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1582 93),Z6756,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2680 u84 84),Z3594⟩,⟨⟨(R u29 Z1044 29),Z6124,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z6918,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2867,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5089,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z6420,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7544,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3054⟩,⟨⟨Z459,(R (R Z5404 u20 20) u84 84),Z459,Z459⟩,⟨(R (R u29 Z1483 29) u61 61),Z6588,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2552 113),Z3339⟩,⟨⟨(R u80 Z708 80),Z5996,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1752,Z6804,Z1752,Z1752⟩,Z2762,Z3647⟩,⟨⟨Z1124,Z6172,Z1124,Z1124⟩,⟨(R u39 Z1987 39),Z6992,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2893,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5254,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,Z6460,Z1349,Z1349⟩,⟨(R u109 Z2325 109),Z7692,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3080⟩,⟨⟨(R Z508 u76 76),Z5499,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1499 93),Z6656,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2591 49),Z3456⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6036,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6844,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u39 Z2797 39),Z3765⟩,⟨⟨Z1148,Z6214,Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z7159,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2967,(R (R (R (R Z4796 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4826 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,Z6272,Z1193,Z1193⟩,⟨(R Z2185 u108 108),Z7259,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2994⟩,⟨⟨(R u38 Z267 38),(R (R Z5341 u20 20) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1404,Z6512,Z1404,Z1404⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7754,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,(R Z3208 u128 128)⟩,⟨⟨Z558,Z5779,Z558,Z558⟩,⟨Z1552,Z6718,Z1552,Z1552⟩,Z2659,Z3533⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6086,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u44 Z1838 44),Z6887,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u64 Z2849 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4866 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1236,Z6382,Z1236,Z1236⟩,⟨(R Z2236 u108 108),Z7493,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3034⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5375 u20 20) u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1426,Z6556,Z1426,Z1426⟩,(R u49 Z2524 49),(R u64 Z3279 64)⟩,⟨⟨Z618,Z5966,Z618,Z618⟩,⟨(R u64 Z1624 64),Z6762,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u113 Z2708 113),Z3615⟩,⟨⟨(R u93 Z1083 93),Z6132,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),Z6946,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2873,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5172,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z6432,Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z7599,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u12 Z472 12),(R (R Z5409 u20 20) u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1487 93),Z6596,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2556 113),Z3357⟩,⟨⟨Z722,Z6008,Z722,Z722⟩,⟨(R Z1762 u97 97),Z6820,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2773,Z3680⟩,⟨⟨Z1133,Z6186,Z1133,Z1133⟩,⟨Z2030,Z7004,Z2030,Z2030⟩,(R u113 Z2928 113),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5273,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1355,Z6472,Z1355,Z1355⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7703,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z512,Z5547,Z512,Z512⟩,⟨(R u29 Z1504 29),Z6666,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2605 113),Z3463⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6052,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1822,Z6850,Z1822,Z1822⟩,Z2820,Z3794⟩,⟨⟨Z1158,Z6222,Z1158,Z1158⟩,⟨Z2136,Z7180,Z2136,Z2136⟩,Z2972,(R (R Z4801 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4836 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1198,Z6282,Z1198,Z1198⟩,⟨Z2189,Z7285,Z2189,Z2189⟩,Z2998⟩,⟨⟨(R Z294 u72 72),(R (R Z5349 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1408,Z6520,Z1408,Z1408⟩,⟨(R u49 Z2490 49),Z7782,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z562 u76 76),Z5848,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1564 29),Z6726,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2666,Z3545⟩,⟨⟨Z979,Z6094,Z979,Z979⟩,⟨Z1850,Z6903,Z1850,Z1850⟩,Z2853,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4894 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6402,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2240 u108 108),Z7517,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3046 u127 127)⟩,⟨⟨(R Z352 u103 103),(R (R Z5379 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1443,Z6564,Z1443,Z1443⟩,(R u49 Z2528 49),Z3318⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5980,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1640 80),Z6769,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2726 113),Z3633⟩,⟨⟨Z1101,Z6140,Z1101,Z1101⟩,⟨(R u38 Z1937 38),Z6951,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2882,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5198 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1336,Z6440,Z1336,Z1336⟩,⟨(R u109 Z2317 109),Z7641,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3065 64)⟩,⟨⟨Z492,(R (R Z5415 u20 20) u84 84),Z492,Z492⟩,⟨(R u93 Z1491 93),Z6612,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2576 49),Z3382⟩,⟨⟨(R Z750 u47 47),Z6016,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1799,Z6833,Z1799,Z1799⟩,Z2782,Z3725⟩,⟨⟨Z1138,Z6194,Z1138,Z1138⟩,⟨(R u38 Z2042 38),Z7057,(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2946,(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5317 u20 20) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1368,Z6480,Z1368,Z1368⟩,⟨(R u45 (R u38 Z2338 38) 45),Z7718,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u12 Z522 12),Z5610,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1508 29),Z6678,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2615 113),Z3488⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6060,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u44 Z1826 44),Z6854,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z2837 u103 103) u127 127),Z3800⟩,⟨⟨Z1172,Z6242,Z1172,Z1172⟩,⟨(R u44 Z2147 44),Z7227,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z2978,(R (R Z4807 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4815 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1180,Z6254,Z1180,Z1180⟩,⟨Z2170,Z7242,Z2170,Z2170⟩,Z2986⟩,⟨⟨(R u65 Z227 65),(R (R Z5325 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1391,Z6494,Z1391,Z1391⟩,⟨(R u109 Z2361 109),Z7735,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3158⟩,⟨⟨Z538,Z5710,Z538,Z538⟩,⟨(R u93 Z1530 93),Z6692,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2639,Z3496⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6070,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1831,Z6874,Z1831,Z1831⟩,(R u64 Z2842 64),Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4847 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,Z6358,Z1205,Z1205⟩,⟨Z2209,Z7345,Z2209,Z2209⟩,Z3009⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5360 u20 20) u84 84),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1413,Z6538,Z1413,Z1413⟩,⟨(R u113 Z2508 113),Z7846,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u12 Z573 12),Z5874,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6752,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R Z2677 u84 84),Z3572⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6118,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1860,Z6913,Z1860,Z1860⟩,(R u64 Z2858 64),Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5073 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z6414,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7541,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5400 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6582,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,(R u113 Z2549 113),Z3328⟩,⟨⟨(R Z694 u16 16),Z5990,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u38 Z1723 38),Z6798,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u38 Z2750 38),Z3642⟩,⟨⟨Z1114,Z6156,Z1114,Z1114⟩,⟨(R u38 (R Z1949 u37 37) 38),Z6971,(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,(R Z2890 u128 128),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5218,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1346,Z6454,Z1346,Z1346⟩,⟨(R u109 Z2322 109),Z7680,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3070 64)⟩,⟨⟨Z505,Z5460,Z505,Z505⟩,⟨(R u93 Z1496 93),Z6622,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2588 49),Z3452⟩,⟨⟨(R u80 Z807 80),Z6030,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6840,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2787,Z3739⟩,⟨⟨Z1145,Z6204,Z1145,Z1145⟩,⟨(R (R Z2082 u72 72) u102 102),Z7129,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,Z2959,(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4822 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,Z6262,Z1186,Z1186⟩,⟨Z2182,Z7251,Z2182,Z2182⟩,Z2990⟩,⟨⟨Z244,(R (R Z5336 u20 20) u84 84),Z244,Z244⟩,⟨Z1400,Z6502,Z1400,Z1400⟩,⟨(R u109 Z2412 109),Z7739,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z555,Z5750,Z555,Z555⟩,⟨(R u93 Z1534 93),Z6713,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2652 u20 20),Z3505⟩,⟨⟨(R Z934 u81 81),Z6081,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u44 Z1835 44),Z6879,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2846,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4863 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6370,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2232,Z7357,Z2232,Z2232⟩,Z3028⟩,⟨⟨Z340,(R (R Z5369 u20 20) u84 84),Z340,Z340⟩,⟨Z1420,Z6550,Z1420,Z1420⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5960,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1590 93),Z6758,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2681,Z3595⟩,⟨⟨(R u93 Z1070 93),Z6126,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,Z6919,Z1867,Z1867⟩,Z2869,(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5092,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1304 u81 81),Z6426,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7559,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u12 Z460 12),(R (R Z5405 u20 20) u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1484 93),Z6590,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2553 113),Z3351⟩,⟨⟨(R u80 Z709 80),Z5998,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6816,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2764,Z3649⟩,⟨⟨Z1127,Z6178,Z1127,Z1127⟩,⟨(R u39 Z1996 39),Z6995,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u49 Z2895 49),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5258,Z139,Z139⟩,⟨Z1350,Z6462,Z1350,Z1350⟩,⟨(R u109 Z2326 109),Z7693,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3082⟩,⟨⟨(R Z509 u76 76),Z5504,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),Z6658,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2602 113),Z3458⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6038,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1818,Z6845,Z1818,Z1818⟩,(R u39 Z2803 39),Z3767⟩,⟨⟨Z1149,Z6216,Z1149,Z1149⟩,⟨(R u109 Z2115 109),Z7165,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2968,(R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4828 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1195,Z6274,Z1195,Z1195⟩,⟨(R Z2186 u108 108),Z7260,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2995⟩,⟨⟨(R Z268 u8 8),(R (R Z5342 u20 20) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1405,Z6514,Z1405,Z1405⟩,⟨(R u80 Z2470 80),Z7759,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3209⟩,⟨⟨(R Z559 u76 76),Z5783,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1554 29),Z6719,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2660,Z3540⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6088,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1845,Z6892,Z1845,Z1845⟩,Z2850,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4886 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1242,Z6386,Z1242,Z1242⟩,⟨(R Z2237 u108 108),Z7501,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3035⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5376 u20 20) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1429 12),Z6558,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u49 Z2525 49),(R u64 Z3282 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5968,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1627 u16 16),Z6765,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2713 113),Z3616⟩,⟨⟨(R u93 Z1088 93),Z6134,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),Z6948,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2876,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5183,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z6434,Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z7625,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3061⟩,⟨⟨(R u12 Z475 12),(R (R Z5410 u20 20) u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1488 93),Z6606,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2557 113),Z3359⟩,⟨⟨Z724,Z6010,Z724,Z724⟩,⟨(R (R Z1763 u97 97) u102 102),Z6823,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2775,Z3682⟩,⟨⟨Z1134,Z6188,Z1134,Z1134⟩,⟨(R u39 (R u38 Z2031 38) 39),Z7028,(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,(R u113 Z2933 113),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5275,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1356,Z6474,Z1356,Z1356⟩,⟨(R u45 Z2335 45),Z7706,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u12 Z513 12),Z5587,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1505 29),Z6668,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2612 113),Z3464⟩,⟨⟨Z883,Z6054,Z883,Z883⟩,⟨(R u44 Z1823 44),Z6851,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R Z2834 u103 103) u127 127),Z3795⟩,⟨⟨Z1160,Z6224,Z1160,Z1160⟩,⟨(R u44 Z2138 44),Z7182,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z2973,(R (R Z4802 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4838 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1199,Z6284,Z1199,Z1199⟩,⟨(R u44 Z2197 44),Z7309,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2999⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5352 u20 20) u84 84),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1409,Z6524,Z1409,Z1409⟩,⟨(R u49 Z2492 49),Z7789,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R Z563 u76 76),Z5857,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1565 29),Z6729,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2668,Z3546⟩,⟨⟨Z980,Z6096,Z980,Z980⟩,⟨Z1851,Z6905,Z1851,Z1851⟩,(R u64 Z2854 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4899 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6404,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2241,Z7523,Z2241,Z2241⟩,(R Z3047 u127 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5380 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1446,Z6570,Z1446,Z1446⟩,(R u49 Z2529 49),Z3319⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5982,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1644 80),Z6771,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2731,Z3635⟩,⟨⟨Z1107,Z6146,Z1107,Z1107⟩,⟨(R u38 Z1940 38),Z6954,(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z2885,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5201 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1337,Z6442,Z1337,Z1337⟩,⟨(R u109 Z2318 109),Z7643,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u44 Z3066 44)⟩,⟨⟨Z495,Z5421,Z495,Z495⟩,⟨(R u93 Z1492 93),Z6614,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2577 49),Z3384⟩,⟨⟨(R u80 Z755 80),Z6018,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1800,Z6834,Z1800,Z1800⟩,(R Z2783 u102 102),Z3729⟩,⟨⟨Z1140,Z6196,Z1140,Z1140⟩,⟨Z2073,Z7087,Z2073,Z2073⟩,Z2947,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5320 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1369,Z6482,Z1369,Z1369⟩,⟨(R u45 Z2339 45),Z7719,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z524,Z5632,Z524,Z524⟩,⟨(R u29 Z1509 29),Z6680,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2616 113),Z3489⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6062,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u44 Z1827 44),Z6857,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z2838 u103 103) u127 127),Z3806⟩,⟨⟨Z1175,Z6246,Z1175,Z1175⟩,⟨(R u44 Z2150 44),Z7228,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2979,(R (R Z4809 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28377 ok28377)
