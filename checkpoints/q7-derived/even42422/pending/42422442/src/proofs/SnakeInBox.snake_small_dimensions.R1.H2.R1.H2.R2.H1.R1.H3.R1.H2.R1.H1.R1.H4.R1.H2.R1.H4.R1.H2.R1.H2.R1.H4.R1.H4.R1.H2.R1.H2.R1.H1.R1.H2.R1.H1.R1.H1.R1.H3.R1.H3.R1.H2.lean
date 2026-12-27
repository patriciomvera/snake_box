import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38610 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 138004279394336) (lf 57349)) (node (lf 85837127663780156267462668) (lf 1135014320024813612) (lf 140747555078166) (lf 85837127663780156267462668)) (node (lf 31339638497305) (lf 7896026204447548293148) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353237) (lf 1135002771931267118) (lf 16980353237) (lf 16980353237))) (node (node (lf 1188963496369373188) (lf 3375437) (lf 17181138992) (lf 1188963496369373188)) (node (lf 96218610196615) (lf 116561319460940) (lf 828752495148138532) (lf 96218610196615)) (node (lf 16980123837) (lf 9297942726354516951070) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 105559559356480) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 3187075) (lf 1071984265065775208) (lf 96217938911371)) (node (lf 59926403915789) (lf 7895918115857467949080) (lf 1099008059235991600) (lf 59926403915789)) (node (lf 15637995717) (lf 810740297138339880) (lf 15637995717) (lf 15637995717)) (node (lf 62129856913457) (lf 698134917183275016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546404981246148614) (lf 13087506460) (lf 1153051256106614792) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 83570400690200) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 9297978762848117375020) (lf 1761367) (lf 1761367)) (node (lf 139104664527069) (lf 891797947900542990) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3506477) (lf 891802896575283236) (lf 1597579)) (node (lf 999903581552459926) (lf 11677319203) (lf 118758396182560) (lf 999903581552459926)) (node (lf 101716973658265) (lf 85769423781916) (lf 101716973658265) (lf 101716973658265)) (node (lf 193520556818464) (lf 9298023803242437673012) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 11342651529) (lf 3490133) (lf 891820488761327684) (lf 11342651529)) (node (lf 31339370061863) (lf 138546787237955) (lf 1153049058962374692) (lf 31339370061863)) (node (lf 12953575583) (lf 100066161770526) (lf 12953575583) (lf 12953575583)) (node (lf 7584161893) (lf 138551351017536) (lf 7584161893) (lf 7584161893))) (node (node (lf 7748434236364146507923) (lf 756694357796782104) (lf 1108016358472204398) (lf 7748434236364146507923)) (node (lf 26941189316623) (lf 7822194189957278826520) (lf 9003074058645175894072) (lf 26941189316623)) (node (lf 7181295691) (lf 864783494948585512) (lf 7181295691) (lf 7181295691)) (node (lf 68727329415221) (lf 1130512367248523272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145159) (lf 86867861594142) (lf 1107963581577822222) (lf 118209782145159)) (node (lf 134702591025301) (lf 711654510547943452) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 94564443078700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 85222083657748) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 1130511269750145062) (lf 11074084997)) (node (lf 352291) (lf 1135014320561684532) (lf 891820483057057824) (lf 352291)) (node (lf 417835) (lf 10469900316) (lf 417835) (lf 417835)) (node (lf 1925283) (lf 1135006070466281524) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888523) (lf 3490145) (lf 1107993268728021060) (lf 24740957888523)) (node (lf 101716168335525) (lf 138549404860512) (lf 8560181054193896308774) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 954849988058923038) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792478765) (lf 917580) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516339626131) (lf 89620399128600) (lf 972867688592605192) (lf 99516339626131)) (node (lf 1071952929991475342) (lf 7822230218754297856024) (lf 140753327816812) (lf 1071952929991475342)) (node (lf 52232104501263) (lf 116559507521576) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986798679) (lf 698139315498287116) (lf 7986798679) (lf 7986798679))) (node (node (lf 31338296188937) (lf 92369916264488) (lf 1107966880112705556) (lf 31338296188937)) (node (lf 30239992635415) (lf 6641602571436743295004) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007711) (lf 138550008840236) (lf 1007711) (lf 1007711)) (node (lf 3178765) (lf 82471626735638) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 107762541953072) (lf 4764852231)) (node (lf 125906229502117) (lf 13087719478) (lf 1099008059235991584) (lf 125906229502117)) (node (lf 2056363) (lf 7084324430306089467934) (lf 2056363) (lf 2056363)) (node (lf 16443580645) (lf 954863183003811894) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3162479) (lf 1130538759688732742) (lf 1171471)) (node (lf 3154485291) (lf 6346382606463792283672) (lf 1107986671322202160) (lf 3154485291)) (node (lf 11953940561512599404548) (lf 10604118046) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 138554371768492) (lf 117655261151318) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7822230220957683957892) (lf 864780749122306076) (lf 1062924286098276360) (lf 7822230220957683957892)) (node (lf 11216124835161333678120) (lf 83568118824984) (lf 1153056760509939822) (lf 11216124835161333678120)) (node (lf 64327135043605) (lf 7084360466799689891884) (lf 64327135043605) (lf 64327135043605)) (node (lf 206715971502136) (lf 1130534357749841932) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 972878684850667656) (lf 864785697394393132) (lf 1153029266679037972) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 7895990175650529263644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 105564793733166) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 1130534358420930582) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 135247849324571) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 13087637548) (lf 9076861016248450646038) (lf 990895282651873420)) (node (lf 4362543145) (lf 864776895462899740) (lf 4362543145) (lf 4362543145)) (node (lf 6510338135) (lf 138550143057966) (lf 6510338135) (lf 6510338135))) (node (node (lf 1188972293469052932) (lf 3490125) (lf 891813891691561016) (lf 1188972293469052932)) (node (lf 100617059360903) (lf 13087014988) (lf 1044925280483147812) (lf 100617059360903)) (node (lf 12684992669) (lf 810734799580200990) (lf 12684992669) (lf 12684992669)) (node (lf 16577798375) (lf 954868680561950784) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171597) (lf 3416479) (lf 1108013062084804712) (lf 1171597)) (node (lf 130303739125925) (lf 86871619387416) (lf 140753461166128) (lf 130303739125925)) (node (lf 15638143175) (lf 9297969753449839362088) (lf 15638143175) (lf 15638143175)) (node (lf 1657386792662138928) (lf 1130485978969063432) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 87421443301511) (lf 878296495940796446) (lf 9002749775282748817420) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 10201464856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 7896071249239915102252) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 1130531059349127182) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3457327) (lf 1130531060825522212) (lf 1089541)) (node (lf 35736342749213) (lf 819754091852234787) (lf 140748628738080) (lf 35736342749213)) (node (lf 833265998702641304) (lf 1134992876326469660) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 106994141370981130044981282) (lf 98962489573428) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3424599) (lf 118760410406980) (lf 1138699)) (node (lf 57728185999399) (lf 116554675683395) (lf 1153055656032239652) (lf 57728185999399)) (node (lf 864796144030826654) (lf 7896071241543333707806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241449) (lf 639052) (lf 15638241449) (lf 15638241449))) (node (node (lf 46731190509587) (lf 783715955561054232) (lf 140754334679156) (lf 46731190509587)) (node (lf 61026049810471) (lf 9297933715856727310360) (lf 1153055657374416952) (lf 61026049810471)) (node (lf 59928551710789) (lf 92365419806760) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852433461) (lf 1130531058946473992) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026202252887867526) (lf 10940039198) (lf 828740400520232974) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 6420223628153316507676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384981) (lf 954857686519414828) (lf 14564384981) (lf 14564384981)) (node (lf 3449251) (lf 882790749048438804) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 138003206160422) (lf 13221601413)) (node (lf 1400995) (lf 864791188308672547) (lf 118760543928352) (lf 1400995)) (node (lf 1548467) (lf 6715371534432717832222) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 864791190456238134) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3260771) (lf 118760544624710) (lf 42334217805837)) (node (lf 128105521160359) (lf 786499) (lf 1153049059096592422) (lf 128105521160359)) (node (lf 140750441906360) (lf 10603839518) (lf 140750441906360) (lf 140750441906360)) (node (lf 62129722466349) (lf 138546787385422) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 10201096216) (lf 9076536749378697986056) (lf 117108525703317)) (node (lf 35737416622125) (lf 98966247473176) (lf 140753864687732) (lf 35737416622125)) (node (lf 12322920488879339945998) (lf 11275075624) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 135805928259798) (lf 738675560435449868) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330428900450345582600) (lf 1135014319756378152) (lf 8560027921910960783380) (lf 10330428900450345582600)) (node (lf 93696104730989123407855654) (lf 774704903049543708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679963) (lf 98967723868206) (lf 679963) (lf 679963)) (node (lf 3293453) (lf 85222217875478) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 16846094384) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 963875879145439267) (lf 140753461166112) (lf 8412490009117514285188)) (node (lf 4362575917) (lf 7895981169550786134046) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 12214599734) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750407) (lf 3408241) (lf 129756868862060) (lf 25840603750407)) (node (lf 11611234443) (lf 7895909108658213191704) (lf 140750776483888) (lf 11611234443)) (node (lf 1026937276495052932) (lf 6715389554328785485864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856897071) (lf 138552827412566) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17044108140551) (lf 107212853313564) (lf 972878683709046792) (lf 17044108140551)) (node (lf 92487031301390908245950482) (lf 1134990677303197720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308434414017740820) (lf 7896017206044386557996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072827) (lf 1107970729880502284) (lf 2072827) (lf 2072827))) (node (node (lf 253979) (lf 94568939356204) (lf 9003056024455457079316) (lf 253979)) (node (lf 35737953558581) (lf 95667980976156) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 1135002771931103278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 16844718112) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 17180876832) (lf 1335429)) (node (lf 86440483642843358226989070) (lf 107214061273134) (lf 90163174998048) (lf 86440483642843358226989070)) (node (lf 106115288719541) (lf 864776896805077020) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054815) (lf 819754094670823476) (lf 6376054815) (lf 6376054815))) (node (node (lf 92919001325703) (lf 3457359) (lf 1130531062167699512) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 138546787221571) (lf 140748494602276) (lf 8486285992611741450374)) (node (lf 4362592311) (lf 810734801861902366) (lf 4362592311) (lf 4362592311)) (node (lf 16040911047) (lf 963875880890449984) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3539325) (lf 1071986464089030764) (lf 1204243)) (node (lf 846771849111306380) (lf 756688306724732952) (lf 1062968271664152632) (lf 846771849111306380)) (node (lf 15638143173) (lf 819747497601056808) (lf 15638143173) (lf 15638143173)) (node (lf 7852679251) (lf 1130494775062216712) (lf 7852679251) (lf 7852679251))) (node (node (lf 118207768879239) (lf 864780749256523806) (lf 8707691942095406694412) (lf 118207768879239)) (node (lf 101716973740197) (lf 6420178592157042720796) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 105564659515436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249042624) (lf 1130534357884059662) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 1107975678689460260) (lf 4630585349)) (node (lf 53330676293663) (lf 98961147322420) (lf 129749620228128) (lf 53330676293663)) (node (lf 499763) (lf 116558702215196) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 98962489589812) (lf 1876163) (lf 1876163))) (node (node (lf 80396297311661228071944203) (lf 3440987) (lf 1130531062973005892) (lf 80396297311661228071944203)) (node (lf 57727649128485) (lf 14228414548) (lf 1071947978161651750) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 105563719991326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726091) (lf 14227767372) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 878307490654584856) (lf 747672307484590088) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 7822203197156533583896) (lf 9076861042636729712710) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 954855485617061928) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 1130534357481406472) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143619768341) (lf 878296496611885096) (lf 1071975468100337678) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 756690504405811228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374647448) (lf 963864885774172204) (lf 119311374647448) (lf 119311374647448)) (node (lf 3383707) (lf 138003206012948) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 1071947981182058534) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 954863182198366262) (lf 127557845188640) (lf 29140078338053)) (node (lf 1564851) (lf 7822176178857304195102) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 954863182198439990) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537246859) (lf 3211625) (lf 1062958374113345606) (lf 10537246859)) (node (lf 128104447385737) (lf 1335408) (lf 1153052357631524902) (lf 128104447385737)) (node (lf 614467) (lf 9298113863140357341214) (lf 614467) (lf 614467)) (node (lf 110016382146554406048989228) (lf 9298122900026426048596) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 756694358065217564) (lf 972868788104249352) (lf 99516339626117)) (node (lf 62126769446959) (lf 9297978751853001097240) (lf 1153052362060709992) (lf 62126769446959)) (node (lf 102158438002440724053245970) (lf 7084333445201925619756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805122822326) (lf 882790748511567884) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715094462601) (lf 783720904101576748) (lf 118757188304916) (lf 101715094462601)) (node (lf 101717107957911) (lf 774704905331245084) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810643) (lf 9297978763947629002798) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 882790749182656534) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 129750627352624) (lf 11208351879)) (node (lf 30239724216359) (lf 1135012670153392192) (lf 747687701318516772) (lf 30239724216359)) (node (lf 4094074909) (lf 94568603549726) (lf 4094074909) (lf 4094074909)) (node (lf 15369543845) (lf 105558351380544) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105863866925062) (lf 3539313) (lf 134154915373172) (lf 9961593105863866925062)) (node (lf 8633859947400709554314) (lf 85772107743256) (lf 135254426697776) (lf 8633859947400709554314)) (node (lf 12027736550504854511682) (lf 774711502401011752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040935654) (lf 16912449648) (lf 16040935654) (lf 16040935654))) (node (node (lf 47832447000599) (lf 963859940924637212) (lf 7305793433487435923464) (lf 47832447000599)) (node (lf 12282388627) (lf 10201186328) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 98967589650476) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050675347548) (lf 738675560569667598) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 94568939520044) (lf 82466593570838) (lf 1269899)) (node (lf 35737953558569) (lf 7822230220953321111580) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389402717) (lf 11677581358) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 107760394469408) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 90170355744804) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 95665028186147) (lf 1098968476816801824) (lf 86441664369572064459407374)) (node (lf 106115288719513) (lf 85767142080540) (lf 106115288719513) (lf 106115288719513)) (node (lf 193520556818524) (lf 864790089736650804) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1122437) (lf 3375445) (lf 1130537659237564472) (lf 1122437)) (node (lf 26940786663461) (lf 1597516) (lf 1153029267752779812) (lf 26940786663461)) (node (lf 4228309023) (lf 819741998834958366) (lf 4228309023) (lf 4228309023)) (node (lf 15503777959) (lf 1135012667535917120) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 878287699444989976) (lf 1108015258960576620) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 140751985377336) (lf 8707709974640019669132)) (node (lf 15638143113) (lf 864783492532666408) (lf 15638143113) (lf 15638143113)) (node (lf 9224480056519836713138) (lf 1130504670667014152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 89620801503262) (lf 747675606019473422) (lf 118209782145171)) (node (lf 134702322573461) (lf 711654508266242076) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 94564443062316) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 1130485979774369812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 91267719888934) (lf 2483200005)) (node (lf 53330676293657) (lf 98966986031156) (lf 17180262432) (lf 53330676293657)) (node (lf 516147) (lf 85769423945756) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 116560312827956) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3375457) (lf 1130534361507938372) (lf 11476787339)) (node (lf 31339370061833) (lf 14362001475) (lf 972878685722312742) (lf 31339370061833)) (node (lf 11806208974138999439392) (lf 86867861667870) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1941613) (lf 7516979276) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 107212584894488) (lf 1107960283042938888) (lf 83418980840614172431630340)) (node (lf 131403384971431) (lf 95667712540696) (lf 1071984269159415912) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 7896161319033439420456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135041812513849524) (lf 1130538755527983112) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31337759301641) (lf 810740302842593320) (lf 81367081943060) (lf 31337759301641)) (node (lf 31339772796951) (lf 756690506821730332) (lf 31339772796951) (lf 31339772796951)) (node (lf 1007709) (lf 1135001672419639340) (lf 1007709) (lf 1007709)) (node (lf 3260681) (lf 1098963531162615828) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 140754334040102) (lf 2617319431)) (node (lf 99517413531813) (lf 1135007172595253302) (lf 17181638688) (lf 99517413531813)) (node (lf 1466539) (lf 92369580261406) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 954863182198456374) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988677) (lf 3195245) (lf 1098987171132375110) (lf 11610988677)) (node (lf 8560118005452542083208) (lf 16912449603) (lf 1044936275599491120) (lf 8560118005452542083208)) (node (lf 1663171) (lf 117658348077086) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 14227865684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6641530511650192507012) (lf 783715955829489692) (lf 1153012773199069192) (lf 6641530511650192507012)) (node (lf 62126769446953) (lf 864774697781821464) (lf 9076897092324469669996) (lf 62126769446953)) (node (lf 1744981) (lf 783720899605282860) (lf 1744981) (lf 1744981)) (node (lf 7986815033) (lf 138003205947404) (lf 7986815033) (lf 7986815033))) (node (node (lf 828746454143238280) (lf 810742495423397932) (lf 140747420860436) (lf 828746454143238280)) (node (lf 135802102669463) (lf 7084333436405832597532) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 7822284274044454305838) (lf 1827027) (lf 1827027)) (node (lf 3375385) (lf 1044920335768289302) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 138005084799024) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 12885450816) (lf 8707610890496253411364) (lf 88859811084653856798556166)) (node (lf 8389107741) (lf 7822203200455068467230) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 105560633081920) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3424633) (lf 138005219836022) (lf 11745222795)) (node (lf 59926672416811) (lf 6641539518842936737816) (lf 1099005860212703280) (lf 59926672416811)) (node (lf 14430036103) (lf 783718700582027304) (lf 14430036103) (lf 14430036103)) (node (lf 16040902830) (lf 91269867986982) (lf 16040902830) (lf 16040902830))) (node (node (lf 30238650327047) (lf 107212853608476) (lf 1071975467697684488) (lf 30238650327047)) (node (lf 64325255864371) (lf 116558433779736) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 7822239236948668891180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852565098911132447113276) (lf 828747553117241358) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129505521677) (lf 107213927350316) (lf 828744798566744086) (lf 51129505521677)) (node (lf 3825655833) (lf 9297969746852769595420) (lf 3825655833) (lf 3825655833)) (node (lf 6241820701) (lf 116559910174766) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 14495776795) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 129752774836256) (lf 90117)) (node (lf 846763051944411276) (lf 11543085091) (lf 1153022669743390742) (lf 846763051944411276)) (node (lf 3825639465) (lf 819740900531290140) (lf 3825639465) (lf 3825639465)) (node (lf 14832803997) (lf 11677728814) (lf 14832803997) (lf 14832803997))) (node (node (lf 1188972292462395396) (lf 3391821) (lf 17181925424) (lf 1188972292462395396)) (node (lf 100616656707719) (lf 117660831105100) (lf 882795691481890852) (lf 100616656707719)) (node (lf 12685058221) (lf 95668115193886) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 1135012667535769664) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 3219847) (lf 1130534363923857512) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 711652310450946072) (lf 1108015258624950320) (lf 90671650296583557193433100)) (node (lf 1777863) (lf 7822230227550390878248) (lf 1777863) (lf 1777863)) (node (lf 62129722695729) (lf 698136016694919176) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87421443301523) (lf 756694358199435294) (lf 1153052355618258952) (lf 87421443301523)) (node (lf 64324987297813) (lf 1134990677303361560) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 100067101294636) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345131196) (lf 1130512367651176462) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335443) (lf 3522861) (lf 1130512369127571492) (lf 1335443)) (node (lf 999903581552459918) (lf 11678277678) (lf 1044926379994693664) (lf 999903581552459918)) (node (lf 106115288604825) (lf 1134992876326453276) (lf 106115288604825) (lf 106115288604825)) (node (lf 193520556802080) (lf 105565196386356) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 1253513) (lf 3539285) (lf 891820486613844036) (lf 1253513)) (node (lf 26940786663433) (lf 1335374) (lf 9003074047650059616292) (lf 26940786663433)) (node (lf 12819292335) (lf 864777994974527518) (lf 12819292335) (lf 12819292335)) (node (lf 7584161833) (lf 6443089996) (lf 7584161833) (lf 7584161833))) (node (node (lf 1220629) (lf 878294296514854936) (lf 1130538762373087342) (lf 1220629)) (node (lf 61026184060967) (lf 7895981166252251250712) (lf 9076861034940148318264) (lf 61026184060967)) (node (lf 5302214667) (lf 9298023796645367906344) (lf 5302214667) (lf 5302214667)) (node (lf 8389566549) (lf 118757658787848) (lf 8389566549) (lf 8389566549))) (node (node (lf 6715326495144419672198) (lf 107212987695134) (lf 140747018076174) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 9297870667660967264284) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 11543363628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 137998641790996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 891803996086911014) (lf 13221568645)) (node (lf 417827) (lf 12080930868) (lf 1071964470836232224) (lf 417827)) (node (lf 1007667) (lf 138548935098396) (lf 1007667) (lf 1007667)) (node (lf 1990851) (lf 12080513076) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932939) (lf 3514795) (lf 1130538759554515012) (lf 42333143932939)) (node (lf 92919941079177) (lf 138546787385411) (lf 1071975469710950438) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 86867861684254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930564993069) (lf 16912449612) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108525670547) (lf 1134996726496591896) (lf 8560027915313891016712) (lf 117108525670547)) (node (lf 1071961176664260750) (lf 810731502253277208) (lf 1108016364713328750) (lf 1071961176664260750)) (node (lf 61028197523471) (lf 117659019165736) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986667575) (lf 1130484879725854732) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598996) (lf 107213658783784) (lf 140747420729364) (lf 10330428900450345598996)) (node (lf 65425170161703) (lf 6715389547731715719196) (lf 65425170161703) (lf 65425170161703)) (node (lf 778267) (lf 6715425586424339398702) (lf 778267) (lf 778267)) (node (lf 3195149) (lf 738675561106538518) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 108862053597232) (lf 2617434119)) (node (lf 125905692565637) (lf 105558217089088) (lf 1108015258624950304) (lf 125905692565637)) (node (lf 9224227824150015983770) (lf 774706002426953758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241477) (lf 116560447045686) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 3244399) (lf 140754334302278) (lf 25840603750411)) (node (lf 3154468875) (lf 6641530511643681980440) (lf 140749836845104) (lf 3154468875)) (node (lf 11953940565910645915652) (lf 138549069316126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 14362083414) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 864776894858919964) (lf 1098953083654111240) (lf 7822230220957885309060)) (node (lf 11216124835161333661736) (lf 954846689524023320) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12544308438262509879364) (lf 810742496027377708) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1024123) (lf 1098955282677194764) (lf 1024123) (lf 1024123))) (node (node (lf 972878684850651272) (lf 864785690951942188) (lf 1062968269248233492) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 783712103512260636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 954858784151928878) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 90170355646496) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 135248185573408) (lf 1106053)) (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 9076870023447705403414) (lf 8117414155484147122316)) (node (lf 4362543129) (lf 864776895597117468) (lf 4362543129) (lf 4362543129)) (node (lf 6510338127) (lf 7084369478396991160372) (lf 6510338127) (lf 6510338127))) (node (node (lf 10268778631) (lf 3539277) (lf 1130512370469748792) (lf 10268778631)) (node (lf 127005875364007) (lf 10939662412) (lf 1062939679261065252) (lf 127005875364007)) (node (lf 16980091053) (lf 7822230222052832739358) (lf 16980091053) (lf 16980091053)) (node (lf 15638257863) (lf 954868681635692608) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171593) (lf 3441021) (lf 1130538761970434152) (lf 1171593)) (node (lf 130303739125901) (lf 6641584554839210524696) (lf 140753863868464) (lf 130303739125901)) (node (lf 1777861) (lf 98967321215016) (lf 1777861) (lf 1777861)) (node (lf 1657386792527921200) (lf 85221278220296) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 100615985504407) (lf 783715955963707422) (lf 828739301008605196) (lf 100615985504407)) (node (lf 93091568007182266614972436) (lf 138548666662936) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248672326) (lf 864785692898099244) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105596) (lf 1062934733740933134) (lf 2105596) (lf 2105596)))) (node (node (node (lf 872488965) (lf 3506479) (lf 1062939682415673380) (lf 872488965)) (node (lf 53328528793629) (lf 819754099167117364) (lf 101158828245024) (lf 53328528793629)) (node (lf 864792845495894168) (lf 10469621788) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892581) (lf 98963563315252) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3490135) (lf 118760410144836) (lf 1006739467)) (node (lf 57727112241161) (lf 1135023665269669972) (lf 828753594659766310) (lf 57727112241161)) (node (lf 1581121) (lf 864777996316704798) (lf 1581121) (lf 1581121)) (node (lf 128108541542568) (lf 963886874261880908) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 29139004497941) (lf 810737553325326360) (lf 140754334695542) (lf 29139004497941)) (node (lf 34637770711055) (lf 94568200896536) (lf 1153056756886061112) (lf 34637770711055)) (node (lf 42336231399437) (lf 92366493548584) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329300533) (lf 1062934733338279944) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7896026205551489900678) (lf 10603749406) (lf 118756785651726) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 6641584557038233780252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764505) (lf 9298113870836938735660) (lf 119311441764505) (lf 119311441764505)) (node (lf 3482023) (lf 1130511268542185492) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 1044926383417786406) (lf 11074183301)) (node (lf 1466531) (lf 864791194952532022) (lf 1071965570347876384) (lf 1466531)) (node (lf 1548459) (lf 7084306415907579953182) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 864791191529979958) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652997285959254020) (lf 3309923) (lf 138003206422598) (lf 9887652997285959254020)) (node (lf 128104447402121) (lf 1597536) (lf 9076861025044543668262) (lf 128104447402121)) (node (lf 1597507) (lf 7896161313535881281566) (lf 1597507) (lf 1597507)) (node (lf 68726792429645) (lf 786510) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516071190661) (lf 13087473688) (lf 1153011673687425032) (lf 99516071190661)) (node (lf 62125695688749) (lf 7084369463003828371480) (lf 140753998905462) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 1134999473396514856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135805928259766) (lf 747682759690207244) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84122774184073) (lf 11275624488) (lf 1153011674492731412) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 7822194192156302082076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 614427) (lf 7896026214343152943150) (lf 614427) (lf 614427)) (node (lf 3162383) (lf 82471626866710) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 127553751547952) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 105564055797824) (lf 1108019656671526944) (lf 8412526037914533249156)) (node (lf 4362575901) (lf 774706003769131038) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 1135007169977909302) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794823) (lf 3457393) (lf 138004548747372) (lf 43432789794823)) (node (lf 15772000427) (lf 702645111196188696) (lf 127557845188656) (lf 15772000427)) (node (lf 1630279) (lf 7084324435803647606824) (lf 1630279) (lf 1630279)) (node (lf 62129856700463) (lf 138546787516512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 89620667285532) (lf 8560117987306438590472) (lf 30238650343447)) (node (lf 12282405043) (lf 10201169944) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509764628) (lf 810742497369554988) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056435) (lf 1130538755796418572) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 107213927055404) (lf 9076861015148939018260) (lf 1286299)) (node (lf 31339772813353) (lf 7084360458003596869660) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 11677564974) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 101165472088096) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 17181925408) (lf 1597573)) (node (lf 86441664234464075638292494) (lf 954870335063883822) (lf 118758261948448) (lf 86441664234464075638292494)) (node (lf 101717107974313) (lf 864776897878818844) (lf 101717107974313) (lf 101717107974313)) (node (lf 6375989279) (lf 9297978767246163886132) (lf 6375989279) (lf 6375989279))) (node (node (lf 10268778631) (lf 3490127) (lf 1071957876786708536) (lf 10268778631)) (node (lf 8486322021408760414342) (lf 138551552344140) (lf 8560118002699601379364) (lf 8486322021408760414342)) (node (lf 4362592303) (lf 9297969747952281223198) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 9298122889031309770816) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 3383707) (lf 1130534364192292972) (lf 1543675923)) (node (lf 1062952877763674276) (lf 756688307798474776) (lf 1071975470918910008) (lf 1062952877763674276)) (node (lf 1908953) (lf 819747498674798632) (lf 1908953) (lf 1908953)) (node (lf 16577896691) (lf 85221278351368) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 878307491057238046) (lf 1153022669072302092) (lf 118209782161559)) (node (lf 134702591025331) (lf 6641539521041959993372) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748119) (lf 94563235102764) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105536) (lf 1098963530759962638) (lf 2105536) (lf 2105536)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1107975676541976612) (lf 1409392645)) (node (lf 35736342732825) (lf 107214463926324) (lf 130849266073632) (lf 35736342732825)) (node (lf 499755) (lf 963856089681149980) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 12080234548) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3473755) (lf 1062957274601717828) (lf 9597722763)) (node (lf 31338833158153) (lf 14227767363) (lf 1098969576328527910) (lf 31338833158153)) (node (lf 11806208975238779568160) (lf 86866653708318) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726059) (lf 117655261069388) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 89620398833688) (lf 74770012176392) (lf 29139004465157)) (node (lf 91277957880799342247591950) (lf 7895990173451506008088) (lf 1153051260267364422) (lf 91277957880799342247591950)) (node (lf 12249124504285601153092) (lf 92365419823144) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104664330421) (lf 1098963530357309448) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 783718697226534947) (lf 1108004265119367182) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 756690504540028956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 9298122878036193493036) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 1044920335634071572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3391803) (lf 1098969578946330662) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 963870386754863158) (lf 129756868476960) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 756691605259616286) (lf 1564843) (lf 1564843)) (node (lf 7852630117) (lf 963870381587398710) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988683) (lf 3309929) (lf 1130533262130511942) (lf 11610988683)) (node (lf 828755251310133384) (lf 917571) (lf 1153055656166457382) (lf 828755251310133384)) (node (lf 680003) (lf 116558836432926) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 117661971955796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670533) (lf 878294296783290396) (lf 8560036922513145774088) (lf 117108525670533)) (node (lf 35737416605737) (lf 100065759117336) (lf 1153055660595642472) (lf 35737416605737)) (node (lf 14430150867) (lf 783720898397323308) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 891797947766325260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007063) (lf 878297596391964716) (lf 1044916484390125588) (lf 119309428007063)) (node (lf 105015777091751) (lf 9297933718055750565916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 100067235512366) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 882787998591647766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 130852286480432) (lf 13355835527)) (node (lf 56628540203047) (lf 1135012667535679552) (lf 6789149506826970382372) (lf 56628540203047)) (node (lf 8389107765) (lf 7084333437505344225310) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 954868679756578880) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598986) (lf 3252619) (lf 138005085618292) (lf 9961593105864873598986)) (node (lf 1417261) (lf 6198817661073102192664) (lf 17181638704) (lf 1417261)) (node (lf 12027736546106338197510) (lf 9297933724652820332584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407344877742) (lf 85221278965768) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650327059) (lf 89620667432988) (lf 9076680864566774104072) (lf 30238650327059)) (node (lf 16308953267) (lf 7896161310237346398232) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 7084369473998944649260) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 747682759824424974) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 94564442988588) (lf 118757322391574) (lf 1286173)) (node (lf 35737953558553) (lf 7896017197248293535772) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321693) (lf 7896161322331974303790) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 108856349032475) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 137999715532836) (lf 1597575)) (node (lf 105014031999119) (lf 95668451278894) (lf 140748494503968) (lf 105014031999119)) (node (lf 101717107875993) (lf 954848888547278876) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585320401457348640) (lf 7822284277342989189172) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 92919001325701) (lf 3391829) (lf 1107986671658254392) (lf 92919001325701)) (node (lf 31338833174565) (lf 117653516173379) (lf 140751985213476) (lf 31338833174565)) (node (lf 4228243487) (lf 7822239229252087496734) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266164902) (lf 12885688384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 734173610880778264) (lf 1099009161364930670) (lf 12013723795)) (node (lf 1062952877763625100) (lf 7084324427007554584600) (lf 8707908139066776682552) (lf 1062952877763625100)) (node (lf 1044953874094915720) (lf 864783492666884136) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2007157) (lf 882790748243132424) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 107212987547678) (lf 78068547059726) (lf 100615985488007)) (node (lf 103916265447589) (lf 7822131141761518780444) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 94565516804140) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 738675560972320788) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 137999849750566) (lf 4630683653)) (node (lf 10625612834976808796184) (lf 98962489499700) (lf 1044936275599491104) (lf 10625612834976808796184)) (node (lf 516139) (lf 1134992876326617116) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 117659824472116) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3408225) (lf 1098986071620747332) (lf 13624270987)) (node (lf 57728186064937) (lf 14362894422) (lf 8560118003799113007142) (lf 57728186064937)) (node (lf 141300197744825) (lf 86868935409694) (lf 141300197744825) (lf 141300197744825)) (node (lf 68727060930667) (lf 138546787385420) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321931657363) (lf 89620398997528) (lf 140746615422984) (lf 86321931657363)) (node (lf 131403384938639) (lf 6715425574329711493144) (lf 140753059381352) (lf 131403384938639)) (node (lf 61028197556295) (lf 954855486422417448) (lf 61028197556295) (lf 61028197556295)) (node (lf 1103514964915290292) (lf 140747891343368) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 18143619751945) (lf 819747502097350696) (lf 118757188173844) (lf 18143619751945)) (node (lf 31339772698647) (lf 9297915703657241051164) (lf 31339772698647) (lf 31339772698647)) (node (lf 761883) (lf 11543511084) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 1130538756333289492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 101165472088112) (lf 4764803079)) (node (lf 95119098552453) (lf 1135007169977540662) (lf 1071984262045827104) (lf 95119098552453)) (node (lf 1466523) (lf 6420241643651337650206) (lf 1466523) (lf 1466523)) (node (lf 7852564517) (lf 100062001217590) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611119757) (lf 3244397) (lf 1130537660177088582) (lf 11611119757)) (node (lf 1044936279962468488) (lf 16913031292) (lf 1062950674377408560) (lf 1044936279962468488)) (node (lf 1728707) (lf 1134993975838244894) (lf 1728707) (lf 1728707)) (node (lf 130307833233580) (lf 1135023662652325972) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822122132367603810436) (lf 878297595318222876) (lf 828737101985349640) (lf 7822122132367603810436)) (node (lf 11215908654132681343016) (lf 864774698855563288) (lf 1153055660864077932) (lf 11215908654132681343016)) (node (lf 64327135158341) (lf 9297942734051098345516) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852597305) (lf 1044920335097200652) (lf 7852597305) (lf 7852597305))) (node (node (lf 972861642219094152) (lf 819749693805658147) (lf 972878684514353172) (lf 972861642219094152)) (node (lf 100617327796375) (lf 783712102170083356) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 864786792409727022) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 1130531059885998102) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 135250333057072) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 13087801408) (lf 8781397866791225835556) (lf 88859811120682653817520134)) (node (lf 12953559221) (lf 7895990176750040891422) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 1135012667535753280) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 3449251) (lf 17181925592) (lf 10671480967)) (node (lf 26941055082509) (lf 7084261376612771282968) (lf 1108013059601662000) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 9297942731852075089960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407344877742) (lf 129752774959212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836371463) (lf 1134996726765027356) (lf 140751984984072) (lf 47830836371463)) (node (lf 64324987412501) (lf 963853890657894424) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 7896026213243641315372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719085) (lf 882790748645785614) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127537679366701088780) (lf 1135001672419213347) (lf 1044917583901753366) (lf 85837127537679366701088780)) (node (lf 35737953542185) (lf 98966515908636) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 9298122879135705120814) (lf 8389369933) (lf 8389369933)) (node (lf 3244321) (lf 14496784416) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 130852286480416) (lf 90119)) (node (lf 990878240020267148) (lf 11544059948) (lf 1044953870872936470) (lf 990878240020267148)) (node (lf 3825639449) (lf 9297978754052024352796) (lf 3825639449) (lf 3825639449)) (node (lf 16980353181) (lf 1135002771931398190) (lf 16980353181) (lf 16980353181))) (node (node (lf 9740061028098481635332) (lf 3440973) (lf 882806692436803640) (lf 9740061028098481635332)) (node (lf 127005875314855) (lf 10939531340) (lf 891802890870849572) (lf 127005875314855)) (node (lf 12685058205) (lf 7084360459103108497438) (lf 12685058205) (lf 12685058205)) (node (lf 6912794663) (lf 12885540928) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 3375485) (lf 1099005862830047336) (lf 783713206178758790)) (node (lf 90673421238059478307651620) (lf 711652311524687896) (lf 140753326932016) (lf 90673421238059478307651620)) (node (lf 1908935) (lf 810740298346299432) (lf 1908935) (lf 1908935)) (node (lf 1657386792662171752) (lf 698139315229851656) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615582834835) (lf 878294296917508126) (lf 140746883858444) (lf 100615582834835)) (node (lf 93089501971846011145191444) (lf 10201333784) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 864785691555921964) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345000124) (lf 118757658837006) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597587) (lf 3359023) (lf 118758262923300) (lf 1597587)) (node (lf 8191210140077751713934) (lf 11677491246) (lf 1071947978161569824) (lf 8191210140077751713934)) (node (lf 864792845495992488) (lf 10469605404) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 843877) (lf 98961281613876) (lf 843877) (lf 843877))) (node (node (lf 1384585) (lf 3359063) (lf 1130512371275055172) (lf 1384585)) (node (lf 57727649128487) (lf 639043) (lf 9076861023945032040484) (lf 57727649128487)) (node (lf 12819292319) (lf 864777995108745246) (lf 12819292319) (lf 12819292319)) (node (lf 13282160193960349040680) (lf 7516831820) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 15944596496403) (lf 774708756306296856) (lf 140754334629998) (lf 15944596496403)) (node (lf 61026184060943) (lf 774702705234247704) (lf 1153051259327840312) (lf 61026184060943)) (node (lf 15772246155) (lf 105564391079976) (lf 15772246155) (lf 15772246155)) (node (lf 8389566517) (lf 138003205914632) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 1134996726899245086) (lf 972868788506902542) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 86871887822876) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 7896161321232462676012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326211) (lf 828747553519894548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 1130512369261789222) (lf 10000375941)) (node (lf 1351843) (lf 12080144436) (lf 1107993268392067104) (lf 1351843)) (node (lf 94905178124558540946620442) (lf 6346436652957855711262) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990819) (lf 138550545711156) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888517) (lf 3539297) (lf 140750642962500) (lf 24740957888517)) (node (lf 128104447402149) (lf 786467) (lf 1108004266729979942) (lf 128104447402149)) (node (lf 140750441922748) (lf 86868935426078) (lf 140750441922748) (lf 140750441922748)) (node (lf 68727060930637) (lf 14227767374) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321931657349) (lf 10200834072) (lf 8707601867903835865096) (lf 86321931657349)) (node (lf 1071961176664227982) (lf 810731503327019032) (lf 140753462034542) (lf 1071961176664227982)) (node (lf 12322920488879339946054) (lf 92366493712424) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13798700558169410289718) (lf 698140415009931276) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330428896601853558792) (lf 92369916395560) (lf 6125057704176870785044) (lf 10330428896601853558792)) (node (lf 65424633159703) (lf 7084324429206577840156) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 810743596881182766) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 747682760361295894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 138001997414448) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 105558351282211) (lf 140753326932000) (lf 6641602578041397330052)) (node (lf 1548349) (lf 774706002561171486) (lf 1548349) (lf 1548349)) (node (lf 15638241445) (lf 117659958689846) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794827) (lf 3285391) (lf 127557845606504) (lf 43432789794827)) (node (lf 90068884478223274941366282) (lf 7084252369413516525592) (lf 140750642249776) (lf 90068884478223274941366282)) (node (lf 97926681115943859833552900) (lf 6420241649148895789096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129856929871) (lf 1135024762163953750) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1107960283043069960) (lf 1237015)) (node (lf 1466419) (lf 963853888912982040) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 810742496161595436) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007731) (lf 1098963530625744908) (lf 1007731) (lf 1007731))) (node (node (lf 1269787) (lf 878307491996762156) (lf 1071975468502990868) (lf 1269787)) (node (lf 9076653868811560468630) (lf 783712104586002460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 963865983540887598) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 10402267168) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 17180131355) (lf 1138821)) (node (lf 1302559) (lf 864786796906020910) (lf 1153052356557783062) (lf 1302559)) (node (lf 3825541145) (lf 7822284264148849655836) (lf 3825541145) (lf 3825541145)) (node (lf 6510338079) (lf 819754093462863924) (lf 6510338079) (lf 6510338079))) (node (node (lf 11342520455) (lf 3359055) (lf 138003206307896) (lf 11342520455)) (node (lf 6715398561535624495238) (lf 13087146060) (lf 1071946878650023972) (lf 6715398561535624495238)) (node (lf 16980091037) (lf 7896017198347805163550) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 9298113881832055013440) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155209) (lf 3473789) (lf 140753058881640) (lf 1155209)) (node (lf 130304812884133) (lf 7084306412609045069848) (lf 140753998102576) (lf 130304812884133)) (node (lf 1908933) (lf 7084369471799921393704) (lf 1908933) (lf 1908933)) (node (lf 1990771) (lf 738675560167014408) (lf 1990771) (lf 1990771))) (node (node (lf 118208171548823) (lf 810734798842003486) (lf 1044912086343614476) (lf 118208171548823)) (node (lf 93091568025196665124454420) (lf 6198817663272125448220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12617996332616565440534) (lf 864785693971841068) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249042624) (lf 1071941932995690510) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 1071946881670430756) (lf 1409359877)) (node (lf 35736342749209) (lf 864790088998453300) (lf 14495907872) (lf 35736342749209)) (node (lf 864792845361676440) (lf 954848890426392604) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1925349) (lf 1135006070465986612) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3359067) (lf 138003206406212) (lf 2885787659)) (node (lf 31339370061861) (lf 1135023662652096579) (lf 118758396264486) (lf 31339370061861)) (node (lf 35737953509409) (lf 864777997390446622) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449976939) (lf 116555749425228) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 864780748853870616) (lf 1152999579059339272) (lf 46731190542357)) (node (lf 61026049777679) (lf 6641611576436974796824) (lf 9076861041537218084932) (lf 61026049777679)) (node (lf 59928551710733) (lf 1134999473396219944) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 1130533257969762312) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551422750854) (lf 13087522846) (lf 140747018207246) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 6715371533333206204444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 116559775957036) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 891797948303196180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 1130531060959739942) (lf 13221666949)) (node (lf 1351717) (lf 100066497495094) (lf 1107994367903711264) (lf 1351717)) (node (lf 1548443) (lf 756691603917439006) (lf 1548443) (lf 1548443)) (node (lf 7852597349) (lf 9298023804341949300790) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797112474035109892) (lf 3342691) (lf 1044943975603830854) (lf 9887797112474035109892)) (node (lf 101716168319113) (lf 138549404860528) (lf 1153051258119880742) (lf 101716168319113)) (node (lf 565315) (lf 954849988864278558) (lf 565315) (lf 565315)) (node (lf 59930162339885) (lf 917582) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 117108257235077) (lf 734173611149213724) (lf 747672308155727880) (lf 117108257235077)) (node (lf 35737416622121) (lf 7896026202248525037592) (lf 9076861061328427384936) (lf 35737416622121)) (node (lf 1728595) (lf 11275206696) (lf 1728595) (lf 1728595)) (node (lf 135805928128694) (lf 85221546786828) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462613) (lf 13087604776) (lf 8707610881700160389140) (lf 101715094462613)) (node (lf 93696104703966975552176150) (lf 7895981168451274506268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608356753915930) (lf 819750796135940142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244303) (lf 137998776008726) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 138004279394352) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 105559559266368) (lf 140753863868448) (lf 8412526040113556504708)) (node (lf 8389140541) (lf 774706004842872862) (lf 8389140541) (lf 8389140541)) (node (lf 16443547845) (lf 12214730806) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3482023) (lf 130856380489838) (lf 43433863667727)) (node (lf 11745452171) (lf 702645112269930520) (lf 129756868476976) (lf 11745452171)) (node (lf 56630687948871) (lf 774711499985092648) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503521126143666995246) (lf 917600) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836387863) (lf 107212853329948) (lf 8707691939896383438856) (lf 47830836387863)) (node (lf 12148170899) (lf 963853888912998424) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 810742498443296812) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056427) (lf 140747891376140) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 107213927071788) (lf 9076870022348193775636) (lf 1302683)) (node (lf 31339772813337) (lf 810733699934355484) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 963865983540903982) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 107756703186971) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 747687708499165220) (lf 1138823)) (node (lf 86441664369572614550798358) (lf 95668451147822) (lf 1044925280483049504) (lf 86441664369572614550798358)) (node (lf 101717107974297) (lf 9298023790048298139676) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 100067638165556) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268778629) (lf 3539279) (lf 1130534360702631992) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 1335372) (lf 8707691955289546227748) (lf 8486322024707295297670)) (node (lf 4362592287) (lf 98966650126366) (lf 4362592287) (lf 4362592287)) (node (lf 16577781959) (lf 117660629778496) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 13086851107) (lf 1130537662727225452) (lf 10134659219)) (node (lf 1062944631225090188) (lf 9297915701458217795608) (lf 1098997068683182136) (lf 1062944631225090188)) (node (lf 1777801) (lf 9297978760649094119464) (lf 1777801) (lf 1777801)) (node (lf 16443662515) (lf 137997836484616) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 89620801486878) (lf 1153029266142167052) (lf 100615985488019)) (node (lf 99517816152213) (lf 7084261378811794538524) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 954857684640301100) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249042624) (lf 1107970730014720014) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 140748495478820) (lf 2483134469)) (node (lf 53328528777241) (lf 954862087988478004) (lf 134148203610144) (lf 53328528777241)) (node (lf 499739) (lf 9298122869240100470812) (lf 499739) (lf 499739)) (node (lf 1925351) (lf 954862083492184116) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3490139) (lf 1130533261996294212) (lf 11476770955)) (node (lf 57728185999397) (lf 14228676692) (lf 1107976775717486630) (lf 57728185999397)) (node (lf 11806208975238779502624) (lf 954849988058906654) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040943787) (lf 1135024762163740748) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509573) (lf 83567984533528) (lf 1044909887320227848) (lf 46731190509573)) (node (lf 91277957943850287122169870) (lf 783709904489005080) (lf 1153052359779008582) (lf 91277957943850287122169870)) (node (lf 12249052438445024641036) (lf 92366493564968) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135041812513980628) (lf 1130537656016338952) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759301653) (lf 783718705078321192) (lf 9076861011850404134926) (lf 31337759301653)) (node (lf 1499191) (lf 7822176177757792567324) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 117659287601196) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 1130531059751780372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1107976778201088038) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 100066497658934) (lf 130856380121120) (lf 88255274414891845003001860)) (node (lf 1564827) (lf 756691606333358110) (lf 1564827) (lf 1564827)) (node (lf 7315693637) (lf 100062001201206) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3342697) (lf 1071965573368102982) (lf 95118293049483)) (node (lf 1044936279962468516) (lf 1597552) (lf 882806686598234160) (lf 1044936279962468516)) (node (lf 1614019) (lf 963857189192777758) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 116555749523540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 774708756574732316) (lf 8707610875103090622472) (lf 117110136348821)) (node (lf 62125695672361) (lf 864774696573861912) (lf 9076870070726705397868) (lf 62125695672361)) (node (lf 14295916691) (lf 7822203208151649861676) (lf 14295916691) (lf 14295916691)) (node (lf 7986913385) (lf 1130512367516958732) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094446217) (lf 810742494416699427) (lf 1062930883168043028) (lf 101715094446217)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 864786791067549742) (lf 2056413) (lf 2056413)) (node (lf 3211543) (lf 1130511268676403222) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 130850138996784) (lf 11208417415)) (node (lf 56628003266567) (lf 12885426211) (lf 972868789983297572) (lf 56628003266567)) (node (lf 4094009373) (lf 783713201681711134) (lf 4094009373) (lf 4094009373)) (node (lf 7449944167) (lf 963875879145537600) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593105864873598982) (lf 3277175) (lf 135254427000950) (lf 9961593105864873598982)) (node (lf 26941055131685) (lf 6346391613663047041048) (lf 1062977062656868400) (lf 26941055131685)) (node (lf 12027736550504384708614) (lf 94569274638376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407344877742) (lf 85221547401228) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836371475) (lf 107212853477404) (lf 972886380290555912) (lf 47830836371475)) (node (lf 8929043885775664726162) (lf 954846691403137048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 819749695282135084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14020088513050675216444) (lf 1130494775464869902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18143888187405) (lf 94565516541987) (lf 140747554947094) (lf 18143888187405)) (node (lf 4362543159) (lf 810733701276532764) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 954858784957300782) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 108859906113568) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3440941) (lf 828752501791981604) (lf 1204363)) (node (lf 855771350710796430) (lf 107214061568046) (lf 91262686642208) (lf 855771350710796430)) (node (lf 106115288703145) (lf 963856087936237596) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348640) (lf 864790090944610356) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 10268778629) (lf 3424597) (lf 1130538758749208632) (lf 10268778629)) (node (lf 22542605918217) (lf 117660831105102) (lf 8781695104366632828964) (lf 22542605918217)) (node (lf 12953575607) (lf 819742000042917918) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 1135012667536048192) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 711652308504789016) (lf 1130537662861443182) (lf 14161207443)) (node (lf 1433647) (lf 774702703892070424) (lf 8781695115361749106744) (lf 1433647)) (node (lf 5302231115) (lf 7822284270745919422504) (lf 5302231115) (lf 5302231115)) (node (lf 8389566579) (lf 1130511267736879112) (lf 8389566579) (lf 8389566579))) (node (node (lf 118208171532423) (lf 954849988058832926) (lf 118756785520654) (lf 118208171532423)) (node (lf 101716973625493) (lf 7895918118056491204636) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1135001672419475500) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 747682760227078164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 1130504672680280102) (lf 4630814725)) (node (lf 303139) (lf 1135006073083625524) (lf 1107986671322202144) (lf 303139)) (node (lf 516123) (lf 10469769244) (lf 516123) (lf 516123)) (node (lf 1990891) (lf 1135006070466150452) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 1130537660042870852) (lf 7453250302387237781643)) (node (lf 57727649128457) (lf 10939662432) (lf 8707691956389057855526) (lf 57727649128457)) (node (lf 141300197728441) (lf 1134993975838081054) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129722712141) (lf 786508) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516071190675) (lf 107212585041944) (lf 6125057697579801018376) (lf 99516071190675)) (node (lf 855780147877691534) (lf 7084360455804573614104) (lf 1071986468182671468) (lf 855780147877691534)) (node (lf 43435743043599) (lf 954855487496159272) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041811574325428) (lf 140754333794312) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31338296188949) (lf 92369916100648) (lf 1062930883167911956) (lf 31338296188949)) (node (lf 65424767508519) (lf 92369446043676) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 1135001672419770412) (lf 778323) (lf 778323)) (node (lf 3326217) (lf 140754333892628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 101163324604464) (lf 1543626759)) (node (lf 99517145063557) (lf 12215148598) (lf 1108013059601661984) (lf 99517145063557)) (node (lf 2056371) (lf 6641602572536254922782) (lf 2056371) (lf 2056371)) (node (lf 6778560549) (lf 100063074959414) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3309933) (lf 1107994370387132486) (lf 95118293049477)) (node (lf 1044936279962452104) (lf 5829873772398985314328) (lf 1071957873766367280) (lf 1044936279962452104)) (node (lf 1613893) (lf 10603986974) (lf 1613893) (lf 1613893)) (node (lf 138554371817644) (lf 14227996756) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7822230220957885309074) (lf 810737553593761820) (lf 118756382998536) (lf 7822230220957885309074)) (node (lf 11216124826914795126824) (lf 9298023787849274884120) (lf 1153056760375722092) (lf 11216124826914795126824)) (node (lf 46734814781461) (lf 95669054717996) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105818168) (lf 1062934733606715404) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 972878684850667668) (lf 819749701120606252) (lf 8707691946493453205524) (lf 972878684850667668)) (node (lf 135801968320663) (lf 783712102304301084) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 864786793483468846) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 1062934734277804054) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3293511) (lf 138005219033136) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 13086867532) (lf 9002758795676143108132) (lf 88859811120685952352403462)) (node (lf 12953559213) (lf 783713203023888414) (lf 12953559213) (lf 12953559213)) (node (lf 7449927751) (lf 12885524544) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 3506553) (lf 1062977065811017832) (lf 11745222791)) (node (lf 59926672416805) (lf 711652309108768792) (lf 140753058463792) (lf 59926672416805)) (node (lf 1630405) (lf 95668786282536) (lf 1630405) (lf 1630405)) (node (lf 62129856946281) (lf 130852286586990) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 10940022812) (lf 1153049057083326472) (lf 47832447049751)) (node (lf 31339638464533) (lf 9298122867041077215256) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 819749696624312364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719037) (lf 882783600545136654) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736280084) (lf 1135001675037114412) (lf 1062931982679670806) (lf 85837127663781805736280084)) (node (lf 35737953542169) (lf 7084369465202851627036) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 117659421818926) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 14496522272) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548871) (lf 3326245) (lf 130850138996768) (lf 548871)) (node (lf 990895282651873428) (lf 11543273516) (lf 1108004265656238102) (lf 990895282651873428)) (node (lf 35737953443865) (lf 100066027552796) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 11677859886) (lf 1826911) (lf 1826911))) (node (node (lf 1188972293469052934) (lf 3457357) (lf 1130511270958104632) (lf 1188972293469052934)) (node (lf 127004935774343) (lf 6443073603) (lf 118758262046756) (lf 127004935774343)) (node (lf 16980091061) (lf 810734799445983262) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 7896161332227578953792) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722761) (lf 3391869) (lf 1130537662458789992) (lf 9597722761)) (node (lf 90673421238059478307651596) (lf 9297870665461944008728) (lf 1108016358136594480) (lf 90673421238059478307651596)) (node (lf 1630345) (lf 810740299420041256) (lf 1630345) (lf 1630345)) (node (lf 1657386792662171696) (lf 698140414741495816) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118207768879251) (lf 774708756708950046) (lf 6789140486433576091660) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 1134990677303492632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 7822284272944942678060) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513899808129212) (lf 1044920335231418382) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 1044925283906158628) (lf 7158066364012550996100)) (node (lf 18144022470681) (lf 13087653934) (lf 1107976775717404704) (lf 18144022470681)) (node (lf 864792845495992472) (lf 85769423798300) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 827459) (lf 954862082686812212) (lf 827459) (lf 827459))) (node (node (lf 11342651529) (lf 3408215) (lf 118760409694235) (lf 11342651529)) (node (lf 31338833174537) (lf 1597518) (lf 1153051257985663012) (lf 31338833174537)) (node (lf 12819226783) (lf 7822284265248361283614) (lf 12819226783) (lf 12819226783)) (node (lf 15638257833) (lf 138546787237964) (lf 15638257833) (lf 15638257833))) (node (node (lf 29139004465171) (lf 783709901133471768) (lf 1130538762775740532) (lf 29139004465171)) (node (lf 25841409253391) (lf 774702706307989528) (lf 1153052358839484472) (lf 25841409253391)) (node (lf 128656485138570) (lf 92364211847208) (lf 128656485138570) (lf 128656485138570)) (node (lf 7852564533) (lf 1044920334828765192) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551489900690) (lf 1134993975838007326) (lf 1153012773601722382) (lf 7896026205551489900690)) (node (lf 134702322458773) (lf 6346436651858344083484) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 954857685445673004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 1130504671472320532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 118758397141030) (lf 11074117765)) (node (lf 1368227) (lf 13087703092) (lf 140750642249760) (lf 1368227)) (node (lf 1564861) (lf 6420223629252828135454) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 864791189114060854) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932933) (lf 3162467) (lf 140754334285892) (lf 42333143932933)) (node (lf 101716168335497) (lf 1335392) (lf 140751985229862) (lf 101716168335497)) (node (lf 140750441922744) (lf 1134993975838097438) (lf 140750441922744) (lf 140750441922744)) (node (lf 68727060930605) (lf 14362001486) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339658901) (lf 10939990040) (lf 9002749773083725561864) (lf 99516339658901)) (node (lf 26941189365801) (lf 9297969744653746339864) (lf 1108019663248212084) (lf 26941189365801)) (node (lf 12322848423038629232654) (lf 1134999473396383784) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 135805189939383) (lf 85221546655756) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330428900450345598984) (lf 1134999476013858856) (lf 738671705970737172) (lf 10330428900450345598984)) (node (lf 93694038668630720082395158) (lf 774704902915325980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007699) (lf 9297969756748374245422) (lf 1007699) (lf 1007699)) (node (lf 3260685) (lf 1130494776001740822) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 14496784432) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 954868679756505152) (lf 1108016358136594464) (lf 8412526040113757855906)) (node (lf 4362575925) (lf 7822194193255813709854) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 1135007169977778230) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863536651) (lf 3375473) (lf 138004280311912) (lf 43433863536651)) (node (lf 11745468587) (lf 702645109854011416) (lf 1062958370958917680) (lf 11745468587)) (node (lf 14295801989) (lf 6641602578033813061672) (lf 14295801989) (lf 14295801989)) (node (lf 62129856897103) (lf 14362214486) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 17044108140563) (lf 89620667269148) (lf 140746615554056) (lf 17044108140563)) (node (lf 3691421747) (lf 83570400526360) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 7822230229749414133804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007723) (lf 1130537656284774412) (lf 1007723) (lf 1007723))) (node (node (lf 237595) (lf 94563100622883) (lf 140751985082388) (lf 237595)) (node (lf 1515577) (lf 9297942725255005323292) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 95663954690094) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 8254783520) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 17181138976) (lf 1204357)) (node (lf 18144022421519) (lf 95668450983982) (lf 747687700647411744) (lf 18144022421519)) (node (lf 94298575369917379513745432) (lf 7896071240443822080028) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6376054863) (lf 7896026217641687826484) (lf 6376054863) (lf 6376054863))) (node (node (lf 1122439) (lf 3408207) (lf 1044936279022436408) (lf 1122439)) (node (lf 8486322024707362447522) (lf 138549404860492) (lf 1098968476816900132) (lf 8486322024707362447522)) (node (lf 1564735) (lf 810734800788160542) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 116561118134336) (lf 16577847527) (lf 16577847527))) (node (node (lf 9530605704) (lf 3506557) (lf 140754334580840) (lf 9530605704)) (node (lf 130303739076749) (lf 7895963151853741735960) (lf 972886383511781432) (lf 130303739076749)) (node (lf 1613961) (lf 819747496393097256) (lf 1613961) (lf 1613961)) (node (lf 7986913395) (lf 747682759421771784) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834823) (lf 819744752982736926) (lf 1098955282677366796) (lf 100615582834823)) (node (lf 93091568025198314593222676) (lf 6346391615862070296604) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672278) (lf 9298023798844391161900) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249042624) (lf 1071934784895041550) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 1098968479434702884) (lf 2483101701)) (node (lf 53328528793625) (lf 98966985867316) (lf 127550328537120) (lf 53328528793625)) (node (lf 516157) (lf 9298113862040845713436) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 12080218164) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3391835) (lf 1044942876092203076) (lf 5033271307)) (node (lf 26940786647049) (lf 1135023667417153620) (lf 1044926379994775590) (lf 26940786647049)) (node (lf 96716463925156082222497824) (lf 9298023791147809767454) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040960235) (lf 1135023662652096588) (lf 16040960235) (lf 16040960235))) (node (node (lf 29138736029701) (lf 864774695835664408) (lf 972858892499451912) (lf 29138736029701)) (node (lf 91276186993368266130636814) (lf 6715398552731947221016) (lf 1153052359644790852) (lf 91276186993368266130636814)) (node (lf 51132458639373) (lf 11274911784) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104664576181) (lf 1071941932593037320) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 774711505823563816) (lf 1044953870336065550) (lf 1253401)) (node (lf 9002839869819446395028) (lf 7084306414808068325404) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368537) (lf 963864884700430380) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 118757658886164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 1062940781927301158) (lf 13221798021)) (node (lf 29140078370853) (lf 100060658950198) (lf 140750776483872) (lf 29140078370853)) (node (lf 2056381) (lf 756691604051656734) (lf 2056381) (lf 2056381)) (node (lf 7047258181) (lf 105565330604086) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 1130531063107223622) (lf 9887797121270128132100)) (node (lf 128105521160357) (lf 138551552344176) (lf 9076870032243798425638) (lf 128105521160357)) (node (lf 581699) (lf 954849989938020382) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 16912449614) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 878288799225069596) (lf 6789149491433807593480) (lf 117110136316053)) (node (lf 62125695688745) (lf 819738701508034584) (lf 1153051262549065832) (lf 62125695688745)) (node (lf 5839167571) (lf 138549740404776) (lf 5839167571) (lf 5839167571)) (node (lf 1112522164304265398) (lf 828747552983023628) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507029) (lf 783720896249823267) (lf 9002758786880050085908) (lf 119307280507029)) (node (lf 93696104730989123407757334) (lf 774704904257503260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 819750797209681966) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 1130504671606538262) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 129752774836272) (lf 10134610055)) (node (lf 1368103) (lf 105564055928896) (lf 140753998102560) (lf 1368103)) (node (lf 4094074925) (lf 9297933719155262193694) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 138550679928886) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 3506545) (lf 138004682965102) (lf 9961448981879698046982)) (node (lf 15772016811) (lf 9297861658262689251352) (lf 130856380121136) (lf 15772016811)) (node (lf 47834057990151) (lf 774711501327269928) (lf 47834057990151) (lf 47834057990151)) (node (lf 110620845065368920025317422) (lf 16912449632) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47830433718279) (lf 954870333855924252) (lf 1153022668803866632) (lf 47830433718279)) (node (lf 16308936883) (lf 1134990677303214104) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 9297969755648862617644) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 698139315632504846) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 954857684640227372) (lf 1153055654958497812) (lf 1269907)) (node (lf 3825655861) (lf 810733700068573212) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 1135002771931119662) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 107762541953056) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1130494776941264932) (lf 1204359)) (node (lf 86441664369572614550798350) (lf 95663954616366) (lf 1062939679260966944) (lf 86441664369572614550798350)) (node (lf 106115288719529) (lf 105563585773596) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967029918) (lf 864790089602433076) (lf 14967029918) (lf 14967029918))) (node (node (lf 11342520453) (lf 3293523) (lf 1098979472403497016) (lf 11342520453)) (node (lf 1384489) (lf 622659) (lf 8781478931584518651940) (lf 1384489)) (node (lf 4228309039) (lf 7084369466302363254814) (lf 4228309039) (lf 4228309039)) (node (lf 16577781927) (lf 105560633245760) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 734172511369134104) (lf 1108015258624950299) (lf 12013707411)) (node (lf 1062952877763674252) (lf 92369177608216) (lf 1108004267937939512) (lf 1062952877763674252)) (node (lf 1908873) (lf 100066832859176) (lf 1908873) (lf 1908873)) (node (lf 16309182643) (lf 828747552714588168) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 86866519416862) (lf 9076861010750892507148) (lf 118208171532435)) (node (lf 134702322573477) (lf 711654508132024348) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 963864884029259820) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 698140415546802196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 91269867372582) (lf 4630618117)) (node (lf 53330676293661) (lf 954870335466537012) (lf 135247849455648) (lf 53330676293661)) (node (lf 1007677) (lf 117658213859356) (lf 1007677) (lf 1007677)) (node (lf 1990887) (lf 954862084565925940) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3318163) (lf 1071964473856475204) (lf 13624254603)) (node (lf 57727112224777) (lf 14362632278) (lf 140748628820006) (lf 57727112224777)) (node (lf 11806208975238511067168) (lf 963857187447865374) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9224444023324234301610) (lf 14362001484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 107212584878104) (lf 1071931485487104008) (lf 46732801187861)) (node (lf 91277957943850287122137102) (lf 9297942723055982067736) (lf 1062977069904658536) (lf 91277957943850287122137102)) (node (lf 12249124504285601153036) (lf 11274928168) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135041812513980596) (lf 1107970729612066824) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 18143619768329) (lf 878297596123529256) (lf 1153052356020912142) (lf 18143619768329)) (node (lf 31339772796967) (lf 756690505747988508) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 94565516967980) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 1071941933398343700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3473723) (lf 1130538757541249062) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 100066497790006) (lf 135254426697760) (lf 88255274414894044026257412)) (node (lf 2056383) (lf 9297915704756752678942) (lf 2056383) (lf 2056383)) (node (lf 7315693605) (lf 12214435894) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537246853) (lf 3178861) (lf 1130534361642156102) (lf 10537246853)) (node (lf 1044928033423917192) (lf 16912769148) (lf 118759604289584) (lf 1044928033423917192)) (node (lf 1630403) (lf 9298122870339612098590) (lf 1630403) (lf 1630403)) (node (lf 138554371817700) (lf 1135023662652194900) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 117110136283269) (lf 878296495806578716) (lf 9002758780282980319240) (lf 117110136283269)) (node (lf 62126769446957) (lf 7896071238244798824472) (lf 1153052362329145452) (lf 62126769446957)) (node (lf 14430134419) (lf 7895990184446622285868) (lf 14430134419) (lf 14430134419)) (node (lf 7986913337) (lf 118757658820620) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007061) (lf 810742501865848876) (lf 1098959680723877908) (lf 119309428007061)) (node (lf 135802102669479) (lf 6715398554930970476572) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 864786791201767470) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 891797948437413910) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 134150821412912) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 12886237248) (lf 8560036937906308562980) (lf 88858040197222780681601030)) (node (lf 8389107757) (lf 783713201815928862) (lf 8389107757) (lf 8389107757)) (node (lf 7986815079) (lf 105559559340096) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 3375481) (lf 135254426738806) (lf 10671480971)) (node (lf 26941055131661) (lf 6420178589958019465240) (lf 1071984262045827120) (lf 26941055131661)) (node (lf 15503909063) (lf 7895990182247599030312) (lf 15503909063) (lf 15503909063)) (node (lf 16040935598) (lf 90170356359204) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832446984211) (lf 89620667564060) (lf 1062968268442927112) (lf 47832446984211)) (node (lf 1482805) (lf 9298113859841822457880) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 819749695416352812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050138345532) (lf 85221681004558) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 33537319477261) (lf 94568939651116) (lf 747680004737122326) (lf 33537319477261)) (node (lf 3825655849) (lf 810733702350274588) (lf 3825655849) (lf 3825655849)) (node (lf 8389369941) (lf 9298113871936450363438) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 138001997414432) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 882795697320525860) (lf 1335435)) (node (lf 999886538786652302) (lf 1135002774548742190) (lf 828753594659684384) (lf 999886538786652302)) (node (lf 106115288703129) (lf 85768350040092) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457348640) (lf 864790092018352180) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 11342520453) (lf 3473749) (lf 140754334187576) (lf 11342520453)) (node (lf 57727112241189) (lf 13087146062) (lf 9003056033251550101540) (lf 57727112241189)) (node (lf 12953575599) (lf 819742001116659742) (lf 12953575599) (lf 12953575599)) (node (lf 7047274537) (lf 12885819456) (lf 7047274537) (lf 7047274537))) (node (node (lf 14161436819) (lf 878288798956634136) (lf 1108016360619688046) (lf 14161436819)) (node (lf 26941189349415) (lf 774702704026288152) (lf 1153049060304551992) (lf 26941189349415)) (node (lf 5167996939) (lf 864783493874843688) (lf 5167996939) (lf 5167996939)) (node (lf 7852679221) (lf 891797947497889800) (lf 7852679221) (lf 7852679221))) (node (node (lf 118209782210711) (lf 89620801650718) (lf 1071934784021987342) (lf 118209782210711)) (node (lf 134702591025317) (lf 711654509474201628) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 11543347244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 1130494775867523092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 882796796832153638) (lf 10000343173)) (node (lf 319523) (lf 1135006070465912884) (lf 140749836845088) (lf 319523)) (node (lf 1007679) (lf 1134992876326748188) (lf 1007679) (lf 1007679)) (node (lf 1925315) (lf 12080382004) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3473761) (lf 1107993270875504708) (lf 1155085)) (node (lf 57728185999369) (lf 13087146080) (lf 1153022670817132582) (lf 57728185999369)) (node (lf 106115624304824) (lf 10603823134) (lf 106115624304824) (lf 106115624304824)) (node (lf 68726792478797) (lf 138546787516492) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108257235091) (lf 83570400190488) (lf 738665108900970504) (lf 117108257235091)) (node (lf 1071961176664260774) (lf 810731500911099928) (lf 1108015265201700972) (lf 1071961176664260774)) (node (lf 61029271330887) (lf 9298113868637915480104) (lf 61029271330887) (lf 61029271330887)) (node (lf 2023543) (lf 698136016963354636) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 107213658619944) (lf 1098959680723746836) (lf 31337759285257)) (node (lf 65424767508503) (lf 6420241642551826022428) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 11543642156) (lf 778315) (lf 778315)) (node (lf 3522827) (lf 85222217744406) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 138001057775664) (lf 2617368583)) (node (lf 99517413499013) (lf 12214362166) (lf 140753058463776) (lf 99517413499013)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 15906709733) (lf 12214452278) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907278172292) (lf 3342701) (lf 1107994368239648838) (lf 774704907278172292)) (node (lf 1400875) (lf 6198808653873847435288) (lf 1098979471933243440) (lf 1400875)) (node (lf 55531042086981) (lf 1134993975838375966) (lf 55531042086981) (lf 55531042086981)) (node (lf 1135037413930598572) (lf 138552693194836) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230218758660702340) (lf 819744752848519196) (lf 1044909887320358920) (lf 7822230218758660702340)) (node (lf 11216124835161333678124) (lf 105563317338136) (lf 1153055660998295662) (lf 11216124835161333678124)) (node (lf 64327135158293) (lf 6715425585324827770924) (lf 64327135158293) (lf 64327135158293)) (node (lf 206716105719864) (lf 1071941932861472780) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 7969822186296669536392) (lf 819749694678155308) (lf 1153022669609173012) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 7822203199355556839452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 9298023799943902789678) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 1071941933532561430) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 17180262427) (lf 9740061028098481635332)) (node (lf 100617059377319) (lf 116553870311491) (lf 1153012775078117412) (lf 100617059377319)) (node (lf 12953559197) (lf 783713204097630238) (lf 12953559197) (lf 12953559197)) (node (lf 7449927719) (lf 963875879145553984) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745353871) (lf 3539321) (lf 1130533264412213352) (lf 11745353871)) (node (lf 59926672416781) (lf 7822131139562495524888) (lf 1071986461069115440) (lf 59926672416781)) (node (lf 14564253893) (lf 7084360464600666636328) (lf 14564253893) (lf 14564253893)) (node (lf 62129856946225) (lf 135250333098102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84022336846697872777953286) (lf 10469531676) (lf 9076861008551869251592) (lf 84022336846697872777953286)) (node (lf 64325255864357) (lf 117657945423896) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 819749697698054188) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224653533) (lf 1130511268139532302) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 1135001672419401772) (lf 1107967979624464406) (lf 85837127663781805736280076)) (node (lf 4362543157) (lf 7822239228152575868956) (lf 4362543157) (lf 4362543157)) (node (lf 8389369885) (lf 95665028595758) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 127553751547936) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p38610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17642d254cd8aa61682a65c7130cda191aa64c3c50fad531e340858909e9531645b87ba807308f401c47d7847e1f5aa61c23f064209e4077880d0f9b23cc3e654c1801e002c0d154bf847e0a9c13c880fa8da02123ebc67b00c609ea1d9c181101e23943eb43af876611241d753e380f24f8a8ddc46d08ce11a46b741ab837e46ea0d3c1ab002e069aa5ed26d24360e0c8e154bb848a011c13254b9892a1834a17473d881a102459e4739822a0562370c73d0c5e1ce236ec6e10c5a1b72a5bc307296b243440fc8ed103d52ce39287291d19208e4358822a9630b8419a54af8ce209b2a56c6af0de552ae25183dea953191401354a7822a0692a52c62b0c5a1bca46ac85d11a9094e11e80350602094aa51c11502bd52860aa83aca93f1da43c747518e261cea3a6c74d0c6e1d4208ec1ed023a17a2a49c1432925527612382958d2e0a52a4dc49f27e95266229831290b71114435885a909323ec42454978e862d4aa4ac4d50cda13a430185730971524e30184b8a9231d2c3a483dd0b3d523e1ec859e841307ac104548d893e1bca978d2f125d5522e12482e9004d517e02d945ea9134dbc2118158a90f0ef413d5485893e12faa41c31d0de9520634284f2a8ff1a4c37a44f3899e13caa3ec6910de151ee267806709e951e61b58462a8ef074c0d2547583ae056aa39c2470d26191a960c05900b64b02a38c23f036e0f1403f946f84f651b69bf87b2a8d71ecc0415469863a1bdaa33c08310032004a32c9030f6920ce4798832a8c71a9413c9461a6fe233a417c901105d517e26784f328bb020ca2dc87712021ecaa2cc2e70679515e2b194559216227647d889ca6f31d8c9bc54538d0e1aaaa28c23d27aa095aa27c4930961513645d861ca89711ac25948f992161d743d4c7a911f151262f8877089c3133427044f1899e13c2a23c90110ed4856a23944924460a6490a544985620a949075447a42248bc14f921ca88b08f412947738ec61dcaa21c33d0de91dc63b18770a8830a0437a543fa87e3c1c0d88f04a87f06ec0db8f96a87b133432784e080730df4328803904a950ee3998784a87304540ad54378a3a17bc29a5381894a4e02a1ac1e9093205ac10a543383d2126c0768216a83b124ca0e543188ee1b3c3bb542f8c3e12d4a16c8c11186219a110c1ed044150ae2fd86c526f11e762c7816391521fc20aec15d001e058a264c245008219bc1cf82cd04d5131e2648447098d1e6e004879d0f3513ee03b84fa8fbb23ec3ee44fb89ae167434a84faa5e34b5c3ac92f0a853091c1ea82c90525509e3288252a84b15c42d8541387ba504aa11c6610d5550861b98462a83f0dac1f0541d88da12d2a0dc1150351213e472884ea8331354122804f004d505e173831091c324044704f919f223e342f44873916e21caa0ac9031001504e389874ea823045c231540f822a201e02583a702bd1e9e3d38806817b07c405e540d8d221a6419f47af8fee187c3d788c4a81717fc2f98db8a7f718343098da08fdb4fec3f654098f561fcaa03c66b0db5501635786f0a8074f9c4825401848e0a529ffc11503454ff62448206911b22349fdc91311714fe60a98143004d053609f814d004d4fde31e8736a7eb0b9c1a142078c06081a9f9c4d709f54fc69ee861ea7df135c34c84faa7db091c34c8294a7d711fc26253e990e21f1647987c4a7af07ac9eb53e7922622323e8c8e50fa1236e47988da90871ebc42147878ed21e1a9f2c90310dd4f8e34c8292800f001c00086550da2138446d88f310e14f8645c88a592262292448c7e311751eae3d58890a7bf22ec40dc90910354f7648388baa7b7229448989049157230c45548a98f5222a29ecc8ab1186212a9e7c1eb279d4f5e23f8208a7ab21cc45b8804a7a711f49d753d1907e23ec3f253cf8c0a123410453cd8e4a11cc3ba53cb8d46093c94453c98d5e1b629e3c83f11f6242a9e2c2e7067d4f0e31b863d0de14f06315862d0de14efe3d6890ea77b02fc35c93aea7771a3c3a548eb8f5623aa9cbc475272d4ee648393aaa76f11f425f53ab88e24eaa9dac423097d4ece20f936ca76309241258462a75f0b9c18b53ad8d461c229c1c76327054eae3b185ff0e4a1dd29d4c491270d4e9e9c684b2a74b21843f1c9090fc520569c684b08f331e6440a82e4a74709642418310823b0474110483d921220f29d0c4d909b617a29cfc36707114e762a78566a737153c2c7539987224e4a474c8e90e154e5e2ff86c70eed4e561b5939385ce120c231539183ce17fc0fe538f8ec60ffc39284b10ee64e364838860a71712140a384b88f631ec4452858ea7130824102848502bd4e1e1b383caa70b106c0f053838bfe1dd29c0c1ed031608829bfc90110111be6076937e8def1bdc31a86f8a6ff1bac8cf48698f5e21a2416c7af1059231e3cc88c70c5120a64768828904b244c412537d822a009a111c1ed04454dee2a9857885b3097416c53798e0e1ddc474c8e9120f2424483537790be4dd648987ec8feb230c3fa5373817e0c5a9b8c5b70a914dbe20e936d88f612fa9b5c48306251fa631488cf1202231a3d6c7ad0fd14da6305861e840f07ac0a48206897307ac10344b7897210bc25b536783ce17cc235823703f94d960f4860d092a0852311c0a703c5188631185b30c414d8e1f98491096d1ade35b845f0bd1) (ReplayFast.packedGroup 6 0x120c9d7537b829e4dea3fec18702411f1e33282688c4f505446886a481df083c05582fb006a017411e811303ea032c3e087c70f921f2c3cb87fd100a03bc313823b069a5112aaac8750f4e0952aa9c0670d0a17629eac65d288a4f54271555188fa12fcaa7c453062d55363388268aa97010413255498ae2057aaa3c75b26b1551633d82ab04f1550e42383caaa830cec34994008637045418d94a6a8570ceca15553f822606d40bf54138d2e504aa9ec419097d0c2e18586b3016954ee24e84c0aa73187441c88ba90f70184a6e832510f554de1b583a8aa6b4f9427040f585de191a079c7cb01ea001407945738ae613a2a99c6350dad02d605a82f0aa631284262551b8ab216c29f4c655015600dc17f80cf27d21382a85d3c128a522d634381f98cbe1aaa0fbc1f703f222d2a80c44b041153fe0ba879a91971abc46554f58cb2138aa77c64f11f51e7e3cf80f0a9b7087425284a70519535e23f84b8a9a3128410e54cf894a0872a65c36d024150c634494dea527091c3498293004e0dc40905273a8624a4c93982a525011e7e3e6879ea98f534427a5023a042408c2f454c3a922193c01d88d127ca138aa5fc67909e5017e02f83210cf609e2a48c64f0d4951c6a6794aea8df03440135463a786549aa1dc687280950c6a189289054249daa18c2a9057649c2a15c6930521509e3e8800895d72d64581822915d54f3634b9490a753015ca38539780be530a9c4c059297d244e153946e921308c4a5c49038ec650aa480c1eb271123ee33d946291eb192ca8548f38cfa535a35bc76d0d6d23b602a951a91cb1bfca7a48cd80b2536a465c4d52995232603394ee9187133ca6348c180ce53fa45bc23d284d06ae0e081aa91671d8ca1848b18ed250ea0fec1e703f908460f48210842f07a410b47798ec61de212bc23d04ad095611e825483ff079c0ff420183ce08020fdc1e703f5139626684e4915f0fa49d4421983d2086210ac1e90429084e0f4821284fb08fc13e4277847e09da27ac4cf09e909e611f8278915b1d8c9cb486b8ec64f323bac7630ee91dde3b18776816321ac058484d90d621323fbc86b0fed1fae43587ea9143230c460489391862282444c8c31125217646188888fbf230c3ef47a590ba1e9241bc85d106d1ef642e87bc8aa322dc2a847a3916e1e8a43ec8b710f91f2645b87c8910f23b4443483f91f620fa41cc90910711e8648487a09107242444148539226214a422c9131089225e47288f48ffb23943fe47fb91e61fea3e1c9030f851e5e48087968c5323343144859919618a242bc8c90c51173645885cc90ab22cc2e64853915a173241cc8af0b99154644b8550888b2164222481790aa11123dfc85708891e86429844486d320e41b442e5902e0b92058c7bf016100263d080088f3f1e7c00447978f2e00223d1c7a300111e963d280088b4b1dec33385a4a9f707aca7d54dd80c25402a57c06729b9520612294ae84a7195c129543380ce52029dbc613286500e615a80388e33127c9db412183de0482293c76b0e310bc612482f08523091c148428f848e0a3a26cc4d90a4d4d961189364840707ac101420583d60812105c1eb041509b6122826c84d709141354267848a099a134c24504d10a36123828c89d3135427447858ed21e123c1c7690f050dd6125837484cb0914132421f83da087a112c1ed044908760f6821c8f131da43c4538388f24e0aa14c07528514fb603c93ecaa5f116422983e0aa57060c013431b81ee009a18ac31508960c6a45ac5cd088a54ac45a5463854a518aa96c6af0dad4e562519394aa57230c42c552985e6032a163c06d058e53a2409c85d1025542e15d950aaa4f1a3c3a45463847e0c8c3809462a8c351843525525848e0f5c34b828ea9d3091ca7455239176226e484889aaa434e94257551f80f24fba271c4cd09c509ee11f827aaa3b121c23154d7847e540419694d6852b01d412383dd0529538633394e0a7c7091c9f145d9847e17629f1c3d527c5546e33d94daaa3302dc2f4551780e64fcaa8ac64f0cea1c0435254eb8e2619b4a7554e98d2e53a2a89c6970e91544646987bb916e1eec041550f8ef61b5a46ac7bd11aa1a92a86c8d50f7921de43b89010f660002a85c7030d49236648188d88f9724043e548e391e6238aa7ac2ff0caa14c4a7a43b380b606cc08983b2aa1320241ae5507803a04121d9c3c50b120ecca6e482f847e20baa82c2ff0a62033a428c91310a21112a6dc23f0546536aa81c65f010d540633e854309e553fe1dd94dc8aff1c4c3a5457b8af617442bf54fd8cc2514a43dc0f10f9a21eaa7dc603040953e634486aa905f09e41b08809905e2022a7bc1930e911f4e48087d2811308fc04454f58d5a1b42a79c6390c76009aa78c3d108c553be26783c5298e5374a67d4cf10f90a4e1238292a9db21bc04054eb8ae60e8439d5487847e0164044c683290d021e35786da8003021c0008088a9d30f5c14954e7899a00c427154e5839a506aa71c6870de95386389877b0e695196177846290df519443754df8e261d22a6ec23f0d0a09eaa14c68d285151be11f81b9077651bc04354db864209e2a6cc31d0209535e43e94cf04f153560229438a9a721dc0dc89010f660212a68d3e510f1533e45b88108b2b16542c985e88bb30c8c13c45a58db218f439a45a38b46)) (q (ReplayFast.packedGroup 6 0xd6a054d1b501520834a9f817f23d6044405c40a9924e041457b80a929fd07de0389540817315c440340b1863a0f4c952934d2b0a1ecca238679232e4cfc9bf84f52ad61ee442787b70ff61f4c280956f236a4d5493180b1259601c4aa082c1076a4c0c991875b095a4d64207866f06ee4d740fb820d020a003405980b904da0c5c3be847d0f2907dea9f817f047647ac08881f3009615c40b040b1a69a19e4ac287b3288e13d48cb858526fe55ac279860f298a234c3db87fb099e55bc8da80e126aa1b8c88b9119047e52bc24b83c102fa05dc3cb852305c64c0c05881f7265902c629180b1112a15228cbd263236a4d3433c956522fe56143d9944709ea1604904956f26fe54a496594af076a551418e9507041a01bc3db87fb298a234cab5956d264653948f593032ae6551c8cb557383ea4cb2a83c06f2a0e06b2996d34d0cf20f4c952956f04760d4435294910c9a4cb49ac933f0ada56daab6d5650a020f9c16d5529a36a01bc1e992a5269a56143d9937f0cf2511c27a956b0f72213c3db87fb0f6a1f0c28093552a820cec1609303264655b48f583d3254a55bc9a6875b26b219bc1da91b500de498c256840f06ee54a40849196aa5312b40fa823b041a041400680a92a5209b2ab6c3d3254a4d3428082c126461d6c9ac9355236a0cec34983a72b4955ae2c083d3254a1404ab2917f2ae655f4904956b058255b2ab5d5650a0255bc96582db295e0ed4a72956aaafb1404ab7956522fe06e40b89323295e0b049655573aade46d4038806f259648240b894ae87a74d341e993312a8e465cab2917f2ade016c9818827805e519cadc43d3849a14048da93552aca1a4403993f3104e465c05982dd05ae550419d957307a6041430a8220aae7550419d819f0209209e9a69355236a01ccab2917f005e0934280956f260656e416e82d7100a5504a6283d50106015c90445018a024c0a2c3c33510521efa280d56522fe4d548da942b25960164ab78587254a00bc04187b5282a209caa391972ac656e432e85012699551e08491b4904f4cfc998954726aa46d4a1592cb0d0a55948bf8587254a00bc02c956f01c21b8c88b911901061ed43d9941526fe511412a94af04f211bc1b3849705c21e844138335069656c4ae155478b0e4a94328934d26aa1924a295535aa6a1ed22c3d59b26aa161c9a694f58cca514a9c4c56129e9161eab2917f26aa46d4a1592cb00b255bc2c393892a8e47ac02595bd073a4d64135864d0ce24cb401880850f6a4f9499f84e303ae1ca458555478b0e4d548da942b25961a14ab2917f00b255bc01680850f664dfca348278a7134d548da942b25961a14991956522fe161caa391eb005a51a49c45547ab7a551a2c3d56522fe161cab6d57d2645161eab2917f0b0e0e74ab991ea8b0f06bcab692090b0e55aead091ea8b0f161c12291b500960454adf826b04ca18c4013948b01660c5a2c3d56522fe46d403792092ad655948bf91b500e64cc4aeb934d26aa50ac9658685099e01bc90480592ade038437191172232576440894af00021ed43d99447286613d499f85870b0a05dcacb95dba7ca016411f80310c9e1e6c27184e10a4621562fa85490f562152aecd56f2aca45fca6295910109575e332945326a950ae038942aabab18f439d55d388fe12faae8c02f01060cae328802f0cf601543da87b3282a4dfc45b825511da551413d836708de0c9c195881990a2206418355cf86ee57360eb815cab97011c13453d9a7b2163aae4c7bb1021562e025958aab8f185411155c5801609aa8dad33f236a570e289934c8e2b1c541ba55c180ea0f5414955bf80960e8c13284890e7156f6025866f074e09aa8dad1b52b35162e453858aa36b4cfcacb86792aca45fc98182bd236a015488b91190062020ca2f87b50f6614f42a093e5288e13d4acc95bb817e043aadcc6512ac556de338804f09d156d624e93b2ab674fcc2cc933eab6319e401795af8ca2568aad6c2f108c556ae0188084ab4b4d5499f86f50ae218b631e862d0e75565632886750e02189cab15593805655d602a8082a6ab4d54aba934d2b2a4cfcac994c511a65692ad4c2c127c5564eab2917f2b26016cacdd59b2661564eab2917f2b26465c015956f0105569e1cf826aab4b4d54aba934d0cea55bca489596ab472354041559f91a653140005585aade5612acdc503267d564eac9956f2aca45fc08491b500aa020cacd933126aa55d49a686752ade531446993030e025244acf55a1aaca55cc8bf559f89fa4cb2acdd3552aea4d3433a956f2aca45fcacd8543021246d2acec1b30109566eac9945eab33193cac755978a164cb2acac7012605564eab2917f2b2300c4996850b267d563e27184e10bea153cac6c537110e2152280c5012659176633f85d8ab170b3c3329589873a09aaac3c67f119956061bf9580ab0b5594041917eab071974270557b8cfe00acabd55818cb60952abfc36b07c555f60e09262aaf70cb4abcc0832aef51b413c556faade4d34abac513267d55ce0dd9262aadf5594ab7917eaae31a64148556f857a4c0aab4c0552ad155b6ab2917f2ad706dc9315569a9ba516ea2d8080aacf1e5c3e080ceaacb145499f5563806a0beca22556180760df412a406380c60eec13d555f913a1732aaec66f04d5556e1b584a307c555663158268aaaf) (q (ReplayFast.packedGroup 6 0x53647c556cb8c7e1bc2b64c4d52166197417d803709ae43444d882cb2d823caab63c4d721a20ac445b89b1100a0294a628f2b2d8b016c04156c38a263d5ab60c05b02215afe31884d709aa5afc17f89eb0a62407c13482c5215e1c0c4fc56bf83de07ac7a88f531e921954134829705820b0c1628f4f1e023d6c018805b0e0619e435288d111a64f94a6284e3010a15640d781bf02b63d02b5ec06711f5274e0f781f113a6274401356bb85fa3d223ddc24703de07c43dd8297057a3c0402080270c6209a23ddc1f103de50647a88675048e530c01384d70c623d4c13482c30d4a3c04469803100b61eeaa61c1f103de50647a8804100963c047a094c30d4a15844698f65298a19bc00081bf1e9e0b04b5b56b982da084a458c601090e22c2b5bc39f04cd5ad606481fead6709fc20d82daad6317bc06481ff254a1fa2424c491078e12cc4248862ad5f0924123833c8177180c05d80b30bd2113c10456ad8be65472b55d3cf008a58f2b54c197033a009ab53c5530b5215dab52c3a72d091fa62f796208d9b1cbc39886468d871b3436187e8ad47129430a819f04415a863048e94ad3f12940c5821cad3b18540c6821ead3718540c68220ad3312940cd821cad2f224430f47ed8fda1882b4ac7af042d5a4e2d59678ad231834658568f8462247a3f4c7e90d495a3635884d8ad1712343c256898bf6465cb1556298c0a58a2b1ec6052c79587e1ff961eacfb11a41a4967cad0f1e449ad56858cde09b2b3ac6052ce95a0e14082d2868b106c14182d286830d142298340ad030524a7d5657890a595ab3fc0a105b922ce2f7956b116559f617083068e170d54385567b81c20862b3cc1490aed59de0c881e0aceb051cb1ec48d09714e3e39284770d8e1dcc485890d107e207cb1e42f58e4a1b3cb15938f120a242c428883f05e959ce24f833eace31a5c147566f8be221aab36c557024159ae3949658acd3127c9da566780e20a32b0cc34b05c21b240648306a3a75864485518d8d460d549e582652976012c8c681f523a559963c584c6acc71ca4b30c6a30ec1597e41f8386acbb1e2c9ad565ba5b61dec96f565988de093c201838eacaf051c101482d81da0cd619a882d0a9156160919584acab127c9d955d58cce575436d56538bf61ddab28c2e110314f2e1aa93caac9f0a041448428a7ff0f5403a93feac9b03b4af8564b817e58eab21d6430669592621883c6ac8f01d414656458cd6099aaf1c49903d2205c3df88491052578ab21c7f510554f1e9e38386ac8358ac9df8200ac7f14dc2df8618ac7b0d541278305088311041c3563b8246080ab1cc27f067d58de1b383ef070d58d634786f2ac6717b430c563184ce58be337866b0f1117261c4883b1082214444985c90acd58b6170834b060d58ae36785fb0ef158a62468786ac4f17ec4595625891a081ab0fc729103b11a4b0f8861096210ec21c8307071220fc40e561f903620f4b0f42f588820bd41c3562382461592b10c51d0a6d587e1838441071158763338086ac37210c47f5619913a159ab0bc289295554f624e953cac2b105c25f48fd914223f2385c6a30e15584e12c836d0751584624480db040604ec0a2808b0142522caf0560b81b2582ab07c3fb06b212c2b06c2590751582e0698026ac130964169560786d60eb2b02c8150ee9580e42188a2ac030a0c1ef55ff8e5a575aafec6c52bf712c4afcd38d0eed57de28e8532abeb05940ed55f386ce575e23995d6abe31264308817d0e8608641e595ef90921fc2af6c071068557ae2aa8120abd30a7495755e7851203f419e55e58fd6228aaf0c0db2bc1578e1e3820f065d5786101831706220514aec55df8c2603b410c55dd86225766335826aabaf0e2441f890b0ee9570e211809103c156fe23c85ff0d721ddaad9c1470759569612c959b2b431dec189559b84b20eaaacbc47d26a9167e2a9859eab23036c9e755858e360eb2abec271079155ce06d8202aa7f17fca9f556f8a3a1522ab6c14f075955ae487956591421862aa4c5f710d5551e2409354aa7f0d9c239872d026e0e24420883f0f5a242c10087792a5302fc35c8316aa3b04ac0fe550786ce11cc392886b025653fe9e38388a94f241c435545d88b20c4a9bec5f70e461dd29b6c15509714d763678c3ea6b322742b15355893e13129a6c17107954cfe1b38850a66311bc2fa80c9265b04dc10053238846131a981c0ff06854b2e346828e905b20b444a52a5910e1f9a931c0a1021d48263378266a40b242c8f5c7a90ec146be8d79251041e48128dac4d90bd1465e48688870a6d45fe06d82088fb71f8c3ed511985d61b5a88bc49d08224db257bc04b04c9249e0b2873f07c5213e63680c91741201e13f833c8fa7199413347b9893a1064261477d8cba558a291c1cb294d140602a807e881f06fcab0880100010f4e08a81cf008a5522171c06f26f908fe342827883ef1cec39a836b2a3905fea2e84f48223519cab140a9a67e144c9aa956522fe02a4029805700b2016c90492cb26621a4cad940a98152566a05cc031010502c608b8374815355948bf95912aca45fc9a68679099e0f4c95285012ade46d49aa95850f6a1ecc3db937f288e1f4c41984f52ad6465c0b2933f01625514965807106760b040fb930326460ed43ad93590cde02a40ec926300960e9c256826d05e6) (ReplayFast.packedGroup 6 0x199434694e9106d15762eb85e7006a177c2f186b708be1154377833f000e0a5c1af82af057a0ae42ae80290022004c226831705fe1c343dd85a10a62141485045a18bbe178c4f2901f210a4284ad494e927de14242d047bb83d6409c857804b0a623ecc5e381f51ffd1c3638689ed215d1c3633e84cf05fe1ab434687bb203a4214332865511ca14c432388d713ce1c3446347bb8d1a116c2f1942929d21eec33288378c8e1f26b5b85268f77177c27585e30b4e407c7e190310a6216246cb455d809e1434813435f800e00d446c835f09ba2844158850d1e4d0d7e46c8f0105fe3bcc226845f062e00d422a86ef06861eec37f802903ca07ac0f68f1b0caa239429888dd11be2f1c63187c910e620dc27285f901c20c74067835f1b2602bc24a846b0452184c10b87ef0fc620e42ae81fc91b3026401a47bb83d63d7c79782ff008600fc85b8fb70a622872003c45f0dde0c7401a844d062e001c01487bb0dfe2364780804300823d44b5d8f490caa0d74a228f9ba82a20c246cc6ff05fe0d7441888d9282a23941298a119422013c0218f0c94233c6c020901e8f773d7c79782ff0086284485b400788be1154377833f063a00d401480072d763e6c32b9445100620cc1ae87030dfe44047af85052d824352003c45f08aa1bbc19f8035089a0c5c02581f103de506418e8029000e1eeca8256bf87aa53023ddc6ff03e207bca0c80830f6e20cc1ae82ff1ea219547ab87bb0a263d6aa82cf5f216e0bfc2988ced04ba09fc1608d631aea0fbc849400783e207bca0c8005000e00043da87b70f8620ccb5f8f5f2a0a42dab5fc05b0dfe0d7417f959f9ea6140c7ab400780ae016c0f881ef283207b40d7959f000e06940d196bf07aa3eb40df9088ad7f015c00395a92d7e16640df8fae800f1bfc3568f45000e3f42b5fc6ff0d5a3d3c842800785fe14c4003559f80ae016c7db90d51fbe06fcad490929f375aec7a4902d0dfe0d74418883511b25314472901f009a3e6c00094c383de07b40d781bf036640747e183d50345400e306969491eb00a42f385df0bae178c041805b2046142481246ef8dde20360f881ed1013041408746ef889a117c18b80350dde2034b5d88f51e92400c14b82b105323d6c4048f4aa007195c37f8029288a200c419810b29863cfa47ac0350086113422f83170dde203437f96bb11ea400c129880311b620cc47294c302163deaa61c32506b9400e021901f142314c404b8cec91eb010c50888f5203d284614b804305620a646cf8531215e202481f480dad763d7c816900314223cbc02190b70a6233b41588299101928468018f5f03d60abc5d38a111f6e013485b853119d928465088f5ea007195c7af8029052e094c40294c510e6400c021804d1e5e3edc14b85e70bbe175c2f181f103da530c280950d820a3e42a61c1bb2009400e7af8029216e339629884e08ddf00d4226845f062e07bc0f581f12832012c37790b71ebe3edc29882ff143b2f1c508c1f520092036828910110131a3414846ef83e207bca0c80350082113422f83170d5a1bfc404880d1ea23c0432a86ef1e960a44339868d1eb60af4a6146ef85461bba406c2ff101a23d62988d9e901b0bfc37f8f1b101a40fc148868d215e0af4678480d86460a8c67248098dfe012c02081f103de50640148297101a0bfc4f68f1b1f5223d481f83230cfe01641ae880904f123d614b81f103de506416082c5210a42bc0df86752b3e23d24f6c53113cb19544c4c8e511ba238e43984e0901b0a5c37f86ad008207c40f794191ea23c0432a86ef1e960b147ad867529851bbe0f881ed064619fc02c8279101a238c3778f57020a3cfc2a185031ea500d6226845f062e07bc22a81f12db200d4122824d28325b6cb6e80271312279417f96bf1ebe3d2c19f86ff064628724f2c4d708be07ac22a8f5d222242cc86889e5067e413c1918a110192256a4f2c67d006e0a5c16182c51e5643f402d80830e025434a484989889a117c18b803503e207bc12280270c6209b4b6d81eb08aa07b44c4895713da400c9b7822913c927b6226845f062e07c40f78035048a009cb6e824d2db21154b5f833f13d900d6b6c844d08be0c5c0f7845503e25b7cb5d96d3006a0d0c19f8247004e5b1cb648f5f2dcb1bfc4fc56c98a625b9ab63d6bb03d6255c7ae902b018e5b1c87e810b2d920abc7954035ad7607bc0f889d32dca27b4888902b064600d48278247004e18e4b63829121fa0a5cb6449ed93a607c40f6810503de07c4b718247004e13544f656e789aa27e437f90b6adcb274c0f881ed1ebe0c940828f3ead775b94b5d8f5cadcb0bec17f902aadc75b8c192832120a15b8e2f385df0bae178c7b983231f215b860f881ed02095b7e226845f062e41bc7a69019060207bc0f896d30a62418426a8027048e40dc287850d1e260b5c14e89aeadbb3d34837844d08be0c5c0f781f1048a5064b6d802720c20a5c26b85310caa00dc83184e1014a21d478987bd2d895b6e0f781f12db555e60f881ed020a0c74abc56db84d209143188026adb307bc0f896d7004e5b2e31c96caadaf18ec32086f0adab125425956d383de07c44f489eb004d27b60f689ed13d626240768f7b0a623cfab68d6d105320abc78756d1a02a0a8c78656cfad9e0ac41529014ad9f409c14c904aad9b029416b54d984f2)))) (q (q (ReplayFast.packedGroup 6 0x406401c8fa08f4f07bc0f6805b00b2015c83190371f9216640d683dd07aa41ec3ac905a84a71c3401480110026419c0ab906b000a07c40f686490cd219ac3339061203241dc46c88df1e2601444728559029a138c43a87bd0f4e560482d808300b2015c12948f580b6016402b9063206e4f8c7e448e59e2640640f588e5100a0954ac083772b9a416a472d4c50106016c281906291bf41dc80c9061089a175c22d85e3007e3e842be83b10ac20e0c04b8d0291b3406483b82b5056e0a7c82d8f13206e0b1c46c470da0ce07bc0f8870d004e18c40f881ef20ce1c3401384d720c6055c835850b20c21454789805b0c9e3d3401b85d70bc6237c2ac84e310ea1ef40418297057e0adc471905b2032569c2be48e3852e0afc15b905b2b12406246fd06702ae41ac002850b20c207c40f7870d004e145478988df1e9a238c83b88e5052e0afc155905b206e53a446c48e589ae418c83385151e26016c01b81ef03d6020c3da93e527121d6c7d0947520b51c360ab8f4d08be1134122831120d6091480c8247206e0a7c0f5851505ae1c32471c7350ef6420246fc1ef03e2190ca5448dd8ade15b47d0838320ed23663aa907a8f93267c1148a6a8e1b26bc4a885a1819226f2280c1ef03e253ca129cfc927fe40da0abc51320cd03360f7845508b607b40d281ad03a60f82002c007000a41842859066806b200403f4005800e3d3483780350caa14c40ab83012032012c7d080411e2600a4270887110ea1f143de82530102001428080cc84a7012c7d080411e2606ec7f24157800e3d3483785310caa00d4014844d08be0c5c0ab804100963c4c7d0825320b606fc2d08d6304ba33b415f906b09c221d43de90670a12418c02d80808b433e8426e88d884a7094c7d084dd073e23646b142539f4213742eb85e320ee15f43e441578bae13740038f4d20de14c401a8029089a117c18b90190e1a3c4c028825311ba055c1d08d950f12168483b42539e264064298865520b60acc12988e310092376298865511ba06bc0e68fc900ae53b427048dd8a6207b4631865503d62c740ae855909ca21d43d38253053a40dc9ff8fc902da365c2d490668e1b07ac5e3803f1f4214060fa8fe4800f001c28086279e56145487440ef836203ba280c007006a14048598f5d0052189c87e86570e1a1eee868850321d11c3615e81f103da016c33c8083298a0414abc88d3209e545419d91108caf01f40874627a166189c81586570cca0a5c1518831209d195e85986272056199432b87b326fe1c3428290d10f76413c46ac2c510631a3435547bb83e207b434288cd29b11c36874805b0a124342313c2af0efa2014a62862721fa195e28296c521a1189e157877d100a5314ac980832b2a3e2c02c91112dc20cec82745018a023d722aec0572b3914060218f2b009e40ac15780290a021ed4a0a95b921fa144487445018106016c87484ff21a1001e01a8099006a001c28086270a621572313ca111e36195c28684fd1e4e3c7c38182b10cf2189c129455d800e113422f83170a020bfc0f68c6303d62f1c785822b1b31140678085151ead001e003959f000e00d401486ef2d863d6a044c05b03e207b4082833b0e1a3d2a003c007006a00a4226845f062e0224280805b0aba1bbc7c396e10676412c386c2a30d0a55e2377c05b0e06192c15e86792b45157602d84cf05fe00a405586ef0aba42bc027804d204e3ecc11e82af04a61ffc40188050f2e1f14a6280cb024a01fa377c7030c960af433c88d52b25140601486ef05fe433438182bd0e1a1ed4405883106ba0c743dd804d1f5a5b847c0805f0a02410c0d981bf0d2650047eb883787aa42223ddd0a10a62366a386c64b0bce07bc2ef85d70bc607c49f2941504a6408ca0c8ce521411bbe17f81eb03e207b427e85030e1a1eec082833b0dde14c45e38c631b363664381822b1ffd1bbe857903f057a1bba41ad4c510691eee17f8f7b1f0e14c43818d9a8e1b157485446ef80b219ecabc408981120abc32b9563100a53140038035005207c40f685050222564c02d80591f021eec82145a18e463672044c2ff006a00a4226845f062e07bc2eb85e303e2168437782970e1a5064025866504ba0b3c41b88dd0a62421481f8fa9037e016403f87b326fe022485f87130e76144c2bb48dd852e358c46c8f9d1f523e9402c8655080a54d403f48d983d62f1c2eb85e3026e04ac6ca8b1d0b5e15da41bc5d7089a07ac2f187890afa20dc6b18bc71b3a365439681371f7120de298908521763ea41c08d6d0d8a35ba386c029202a016414b870d0a1a407c32a84e110de020a377c5a105fe01f4003844d08be0c5c41b96d129fa11342eb87890ddd20dea7a80068f9315846ca46ef99da33cc3628cf08b43001c01a844d08be0c5c2d086ef29ea1a1c148831d05720f9c17f844d08b623d43db94fd10660eac1ad83ff19cd1bbe00382c50dde1f0e0f881ed0f770cec08246ef8b420bfc01a80291ee202ac37787b50f86033c386c5310a1a407a377c05505721ade01480828b43168416282c92039168600386870b42199435545a18a2640922aec53127d10d7e22d85e329d21f22003c0350022004c226845f062e179c2ef84550bae116c2f186b70dde0cfc003829706be0abc15e82b90e1a157481691010b42424a386c45b0bc63d247ad8f4f0b43) (ReplayFast.packedGroup 6 0x40d242ac08300b64322427cf6d0f6a50541af90c4906f209c7a79089210a407402d865d0221209e15782b9203914fe16486aa8a57113422d87d32db6012c1d640cd8a5603321afc2af0ef9033600280cd011201447ad8f2700563c9c1af94050ce61a4434992c12096020c3d99579076513c602596a487674dfc4668f8686bf1abc14b82a3055e0ae48259027211e091c349866b2db60d7c0098646819b0014044805108be113418884f10a563d6c872802b0a06433402d94050ce614043478693009644248258fb305460ecc0418fd90f660334a23858111bd14be14b82a30572412ca74908e8a5750ec00244f181120d747934361858a1aaa1aec5131e4506963da807e811301440f781f1034a0af429f9419011200ac413852f106e19e402d945f01061ed43d987b7298a4f94a23883311a6237c087860f03ca07c40f680e1020a0c7455f835d0e023bf485b864f09c613842a7852b10a90d760f581ed06ba0d8427882f30192213c1188c38957f4014a8a8fee8a5f209c0d280510a7e07c40f79419048a0af426b80270096140c7d7852f142343b4a8a90a891bb01542818f84906f00ac0f881ef28320af40f690d52142545432788d111a64f94a6284e30002020c2ac81af00b2015c46e90431fae3eb40d181bf106d209e29f8827034a0144044802b000a0af45088503280a19cc349904300b255e40418f810f664dfc4764a118a7e07c40f794190d3a28424f3d0a90a064282413c1a500a214fc044802b03e207bca0c82bd0cf2016c04187b3288e237c2c08827215207bc0f69463217e1d64461908528ee3f42413c1a500a214fc04482bd005619e4a2f805b01061ecca2388df0c1e1ed49f2864f09c613842fa854f0a56043c37181e503e207b407081052af2152419d888f1df220e2044c1f103de506402882bd000a1ae47ab8f510062209c7af850301123d4c33c805b02fd209e02880050e022afa044c0310a0602247a9453f80a2069415e80050d72117c22683110a7e1c044138f571e923d7c01785031ea619e402d80830f66511c46f8089143a3d42044c05b0cf23bd415e81e528be020c30787b501124f9479f853d2b31209e028853f0e02113422f8311034a0af4002802b185a33b433c805b104e020c812902d206a1ed43d993e5288e237c2c0850b203e193c27185590b4a518c817875513cd30b661680508a7f01440d282bd0a7e00ac78b8ced185b140c61690249e2f19e402d853b01064094a6288d32922142c80f453f80a20af47ab85030a7d33b615e869d0bce177c2eb85e32046209caca805900aa015c86a90431f023f5ca15954107aa0b72673d0a10a76407a616c2bd104e565402c805521da411c3e18f84957f0af455f84d703de07c4122866b2832009c7a8802900963d0461680010aba06bc1298f44985b1ed4a6293e511a64e24a8a94911eca3d7c33b867b0d5e3da47a5871328e52afe0f781f11ea614fc33c805b28323d440189511292114fe7a48f530a77016cad8452f91a6531400081bb1ff506960d285031e45069679d805119ce3c6c3278ced1e5e3c7cb5e8f0f048e1c040d28f011e463bcc0f281eb03da14fc29d8f0b09e214bc55f8ba1187208bc30c8aed117216b42d788531866153c6164abf9e163c0422f81ef089a07c406481f51e0a3c5c6db8abf0622012c0134f17889a11540f68237046a08ac6568b0503ae12fa278c1eb03da308465d822b1d7106960288f0119da3cbc78f8f9d1e06339c78d80050c9e3cbcb5e8f0f1e2e19d434e81ef03e207b414b9515119e511c27984f100ca160478381a5035a5acc0824f179e5e1c047d28f17057634d27d2d4e91e6e1e2c3bd87551e653e76055887b8a8621ea676c051000a1abc67682a51e1e3e5634986f099db001479d8f231e020144357869d03e207b42818f1f0cf2366c79b8ced1f2a0414a568f030d26018446184f51e0e16040664f959f2a019c0308f0f06763c0a7cac1ef089a07ac22a81ed118613d47838581034a06b40e981cf2d663c5c7828f0b097e12b40fa8bae99db21e4a0a8ced0eaa3c34799866b2a1d366e347940499db0ac4adc4ce79e020144002845f03de11340f8941906223c3415895951e5e287635786690db52846002851b13db1a44a0249e7857a3da481888272b2a016402a911f20aa1f0c7ca49e593ca1a4c347905493cb447c34b905091cb520c13c48df80b613d246ec1ef03d6012c0ad48d98d5e51ca3a8c1eb03da246448f822912611c3626a84d70a3501460ab906b20ce1c34028859920c61d4428a8f128ea30a5c01482b7057e0aac02d901920b640dc02594e91f4241ec3a881af03a63f243d3d45b11851d4602d802903da5afc7e488c30366516a2ccc50320cd094e0f781ed0b320692028d0670a2a055c835870d0ea2094c0149067000a3c4c3d3808311b2014482d47518c9e1944830804f203101463da941527ca00a446f907b11ba1d44830805100963e849c490770e260e7c39d4051805207ac80c80512b9e09523a8c029009e013480c8fa104aa0ddc1c1875120ed2376a0a93e5005215642719061009e406446e825491bf1ed49f280290eaa41dc84088df0ab215b4271906091bf1dec22f844d0b4a1b8412f831091b31ed4a0a93e500522364830864f09c6156446f875920f5237e3ad907729c2420246cc04f009a)) (q (ReplayFast.packedGroup 6 0x2aca39826b073a0e7c7d985270366549418e80f10f9a1edc04048e39e16215414b8fc920c641ac47a82b70cf24064279866b19da21fc0028f4d0f7a002c015808111c606cc7d0485590aa0afc15e905a90ab21548354837906e40da785c5131e161a34787829719da023c02190470546419a676c04719d93c3e0478f010d1a3c2e32f82970d553c1e22f84552a4a57b4a744f01ada240dc80c829d1e253bee2d693f29df33d1c0db8f449deb064c0ee4ced8cd60c3c13447bb821a0012313c5891bd9023e086808f0009001e00390fd0a2643a2003c6270f7633b402d86791dea42cc018864f1df6079477c80bf1e02564ca2f87b50f6653142a0853d0a864f949bf944711a6444427184e111be1a942fa85810a9e214c4738f07209e1c1c00380751fba518c46180a89e0f23343834f01817e3bd402d8679216600c42668efb03ca3e2c041945f000a41bc3da87b3298a01bc038937f288e234c7ee904f11be54543eb85850c1e05dcaed4ef99eba3be40848f8a985b0c746164ef99dea42cc77d81e500b600c4041945f0f6a1ecc2a0853d27ca511cac788de9deb142c8744ced857a41ba616d37f04f12afe34193a8942707bc0f8824700f2009a4e1c65d007a519ca2249b7853a020a4c2c00b020925e61158ca292cb192c15586a492b7347c5db822918a5255e23585f31211254e2ff84790eed21969db880fa6ee12ca3a8c0792ae116862ff87768a47207c43245018a0240dc15e904a8a030a8c155906a80873c8c289804281130c8ca8485d8808700140218f0300e23c3c7898f0101120c8c797831d1e4e0a940378f0700e6117c2268f0b0a020c5c79582ff0e0607ac0f68c6d17a208ac6db45019e3e1abc46486f50d1e3cda044cf0300e23c3c7898f27054a01cc78f868500de014c13c881126fe21f446780fd011213d479185810a163c6ca8a94631e5d02267838f0f1e3e177c22a845b0bc63cdc1f285a70b120f146e54051a84e04e2021c0e1021d001604480a5157e0224028845f089a0014122824706225b3c4d7804305f6042c1238f4b08aa5abc79f83211369010e0f58951048a16847a44005800a02640444005808601440f881ef004e148c15d86310112001422f844d08aa07b4085851501de028c188826b0a02203c7f584bf0ea2089c11982351955203e1ce8faf1ff607d47ab4523811207b44c281eb12a614544e1822b1ff503be31f86310db5010e0448523008603ba291cabf1eb6014422f844d048a00441238311204e5b3c17d880e81df2afc7ad808900a2001422f81ef089a07ac0f889b702163e1c2918fff14261404188902701de0bec7d98957007e009a280c45f03de07ac22a81f10cd601041358501004e25e41a7835912b6259419e9117052503beb6790270d260ab4077908f2b823f62509c1ef03e207d47d9803f004e18c401f86af03de07ac2eb85e30146056c0ac85150aea1ccc36b4523957e3d6c044810b1f0e001422f81ef08aa07c40f68fff142607d47d9803f0a02009ca568985067a083c11382931fb2248c0c9852294272afc7ad808900a2117c0f7844d03d607c44a9802700820c4481382fb174d26de55f8f5b0112014400289b7185a2afc880805108be11541a18f87064a284a616c10b0111284e55f91011eb60224028845f089a042cab882911f0e4334280854300820c4481382fb1aa526de88090af08be07bc22a85d70bc607c4825833f064626dcb6782a10cd60104135908f004e13241ce91050afa3ecc2b08a12936f07bc0f581f1175226dc013803f1ffe07d47d94abf8a2e02224d1c1eb03da260c490822712a125d635794e2808707bc0f884d50086009a41ac45f08aa20d249ec93d12ea089c4d1484f83d607b44c38955044e2492407c1ef03e226bc4d88026901b3cec3bd8f328a5f179c22f85df08aa175c2f181f103da0cfca86435d80b2203c2ec40cd805657242ec4089819a02241ae81ad8a064392066c08906ba01447ad80cd000a117c22a90cd109e0c7419f81ad0a1643920d6c2472202433433e8f2700b600ac0f781f1215e146c7ff81ad01061ed49f2941506be409c335910d0a5e423c0e084ad101a0bcc36e86db0ef618fc88280272712012c7d9452f83d60b0455f8fb303ea2ef20d6c05b03de07b415782b90a5e409c8479109157e3ecc0dd80810f66511c46f88c30b023f641ea81ac957f07bc0f5804b073a075c0ac48558572423a427c08906ba033488080511eb607c40f68f9d020a3e1a41bcf4b20a2410c7ce8f7286bb0d740874835867e5b82413c02b00623d421aec44d08be0d7418880050cbe0334413453f8d1a14fa413c1f108be11540f6810511aa0cfa406c001106a0d6a3becd8b178a08ac630452ba7ee1b621aec0050cbe033422f84550db618d41ae86ab05920cfc406435d909e0d74028877d052e14ac413477d800a213c0f881ef0cbe1b6c31f8641004e00a4286835d019a117c22a877d11aa012c19f85130a0a5b8442a87b50f664f94a238abf106e42a255fd0d9223653747c94837a7123eba3bec005109e07c40f7865f0db618fc3208027005214341ae80510a2640942898505106e21543da94152b0242ec3be8f64909f07c40f780050cbe1b6c31f8641004e00a431a86dd0a1a0d74066805108be11543bd85130a0a043cb70833f11aa14fc4138855109e) (q (ReplayFast.packedGroup 6 0x156488290e506ee199c39d87132212230c7ec81d32d7d094e03c90af010202260f581f1185a270a03cc081000e07bc0f581f109aa012406f82f3061e409c01780792096091c5098027219a014c038807501063e1c7ec87b50f665054a23944529ba230c32d9101221227944654079805e016404187b50f6650549bf94450c4a23340848f868073033403e80070112135c01c8029006200bc0168a1309fa140201cc089019a001c03c80390aba135c2758a130092279a01cc0cd011201e426b808104a6284c0248045008e418485b87010071094e066808900f2020427e903f0212016404190612dc614ea03cc0790112033400382530abb117c22a862702120cf2129c0790c9e137404480cd0102166408496e304a60154041853b8f6653149bf88d32a8a1f32129cf730a76016447d4079819a022426b8a13008e011434c864f0102001c12980791f425454a028fb680f3020404484d71426033402280470c9e094c03c87b527ca50549c4855d0102001c281902521e222dc33382f3010d15762cc84dd0a06284203cc4d714260114023864f04a601e4041800100aa06ec46e87c30a7654547f2453b8bce177c2eb85e302123e42129c00b11a2234c9f29415298a138c041800100ae06bc29d8f9704a63eba29dc53b298500e60f6901f1f52194485b86750d4a23444699415298a00e4000855d210a06bcb5f8fd08a7704c412a4501a03e3ea43358ced061e09b41ce82da811303340448501005200c4017800703d607c406f830f0ecd140629d86570102016c04187b5282a4f9400380bf03d607c406f82f3061e22dc2808767a03e142c81246578102001c0f581f10212037c7c082f3061e01548108083100222da29dc0070d5e03640238045009202fc04081ed0a761ed4041800100b6016402b81af21423eb481090431fae193c20796bf211114ee0408007282a14ec7d4901f0ca2095436d83830cce42ea29dd3e5000e14047d6938921b2199c36d45018c9e133404081e500b619e4041945f0f66511c27a85850eca1d9c77b823d118d0226066808103de07ac0f68089048e140443d853b21aa19d438086572a2a193c46888d327ca53142718083000215640298057035e3f5c0d183d5211206fca6a8fac8caf020400381ef03e2428426a8049004e238c02995ae8a77020400381eb03e2016c33c945f01061ed43d994c527ca5054a2388d309ea14ec4898657116e30b617980de8b0b183c327858509c1244e77e860f017e07940248047216e40b432795830b0b1474ac7453b8102001c38085432a2a14ec2c28049008e339a2c2c1090b0921ee1238081000e07bc0f581f10052000c018802f0cae1c04471887b0b0a01c401384d50a5e339a471c5e703d6177c2eb85e303e214bc811465783d607c4297902c8b0b07ac0f8852f1ee114060668081000e07ac0f8810911c600a42c24089819a020428080590112418c83988f302123dda2c2c02f203214be18780de8657016400580292af102262808059019a02fc04081e501123bf42c2800b0052011c041902d065614ba2c2c0891dfa016405f8081000e07940f581f101be04241878f8d2ba240b2044c059010207ac0f887010bb2022440882f3298a020c01480de8a030334040800703d607c481b904320a21c0429d901502ef0c3c02380de819b020400280530cae01c461680cd206e3d2c0158083298a234c3e6850b208d033604080050cae01c46168501019a01bc029867b02ee209c015802d1e9a3d4c7a28ef91ebe3d04b5e89130c9a3d3ca758f6482ef19ec00280530102020c3d994c526fe234caa281770646418ca2f86eb20ce142ca48906082ef001402980810cf6020c3d9937f04f6511c3da806f01c2079486a8fdf1dfa43b4267945f09ea183c2c281770a16576c85b40cd800a014c8358f5b209603348804c2d8cae001c357800500de01c42808053010230b46cd8f5320863f5c01580830f664dfcaa294c9063a58d486e4d9b8102001402985010cae01c403780070d5e30b477f8d9b1df13bfe33c80e1010200ac041945f0f6a1ecc9bf94471dfe3f14a3495449dff19e427a860f099e001c35786e30102079446185851e165514a57831d02ee58d477f90f52bb6142c85f4f0b8dc6001c4f29404985b43347ad904b1fb200ac34288c9010644243d98c2d2c693c1e32686a49df33d147a588c91ed123d6a0280069197232c88248ed9ee2537481648e3a0c63ddc83590730cea21562a1945e8cff19fc2ec8279065a3dda280c455000a01cc22f8079067a01dc0298081000e189c27e850120e640dc7bb957b1e99140604085011f1a3e1c7b994ef1ef5140628087b3298a4dfc46987cd11da561c88047cda0964144a8a903e8c4f1abc293c6910de9140600095931df1116e9f887768103001c14b8f0b08b614042938ced000a01e414b8f0b08b6149c676800510aa1404038807508be177c22a85e311c60af48668fd91f0e1f340408f07068644042d39109064a189a3e6d0cd0a861f3488048e39e16116c28082970a4e33b4002807100ea418c7bb88e30a8641cc3e6c6932809149e293906b056e4062293c2bd055e409a22dcf0b011e0a5c0218f131e4e33b41588f0c81031abc785829708b6178c280869310aa570447182bd055e43347c38fd9204e016c3358ced000a3d6c00d800b0056) (ReplayFast.packedGroup 6 0x9a7bbc13d004d1f7e0e187df10cd3dce3638d989ee317ec2ff8c1e9edf0db40134f6da76e126cb214ced99da0ec27b4c28102060d027b2c33f1eb60d0a07ad3b101ea118a7afc495092232727a9c4931ea53d7648385729eb701c41494f57a74a12da7a9c4911b993d461b7846286330c641d84f4f88c64ec417586469e7f120c79f4f4d901e50d27a5c04909d13d2600e81a89e8f01b41464f4585ce120c003939906213d0680793949e7f0c4c1c8c39108c53cee0aa820a9e6f0e7418a48078c06201a799c491274d3cbe43484b29e574e0c091871b0af53c9e2d796789e47184410b4f1f892a085a78dc16b04213c5e43484b49e27129423148d5890a2352787c17d0c220852786c6c52ca53c2e173936a9e0b101c25b431988b20c62781c5371dff21744104efd890a12e277dc25905b93be617383129def1e74b08435d85460d724b2c67b12c902ee0f580ba9de711d4b584d9b8bda159a673c60927350d160488344985b154cb494ae5846a5ab2509c6112d712846201938e93cf1214ad949e588e254724e1c4832b35244e01e93d48aa3134c2a8436984860da2172c24105c91e66120879891eb11d442a43b788f20eda11fc067047d23ce33796b691db00ec9c448e5839a4ffa471c4772c552376244917e91ab180c9b648cd8b36504a02fc2a500bd230e03288c28abb11fc103452f8cd615721ccc3990a5d13ce33684f2809f013caa648cb8c0a5a2a45bc04f290121ee250969a90e717bc30f48558bfa5ad241bc5fd2a425ad241ac5fd09664e94b5a48278be6203623882350c3a2244b5648078972082405993f8900b054c105480188f217fc3f1890703fa56149c147cd890e053c39983ac8f8709fca5546c38d921b0a3cec0db2cad1d9e306817d0b1e4d942da87ae8e2b120c0f580db272a1754105471382d64d92376c6090d6f17cc30e467f881612da32dcf591eae17a232bc79d042919461f884b68c4f12141034051815600cc02846258c2205b410a45e786a2513a2f1c4a3100d177ea16861e8b33062c25283de8b2f1164224825906251616241945d075515ce236937c876f17fc0ff432f876e0cba2aec047061e09b21e7c66711b10f361e78439079914ee35686ec8a5f045c38a450180b25512279c04d0ae5115601e865d09c5103e0358115039606a212ac1ef03e209521afc5970e99094e3bd878a83cb518413c41ad80de0412047c5891cc900e61148e76800f001c01c808f1e4505de024851a82af108c169411182d63efa003c5030a2a001a021c06711e5001e28980391e3e3c9c33c8039008602fc7798081000e07940f581f10a163c6c0848f0300c2044406f82f3061e3c3401e80890ffe2014a23887309e6161427a41118072010c3278007010200a4022804701b23c1478686dd101a4e241c19554819b1a14033937f11c9022601e865d288901e61918a22807300e42828007007201e40bb850d0222033404090a10112001402980830f664dfc0ab807120861764a1d90d482af177c08885d70bce178c003803900f2143485080891ea603340bb8081000a014c04187b5282a0d7c81187b326fe197c0ab90d50cfe235482140898102001c0f581f10212037c7c0830f00aa02248104111800e00e403c811102ef00bc01881eb03e21434413852f203d044602d80790072020400381eb03e204440bb850d0212037c179830f01061ecca2388ed13863deca6e90b682ef00e434388f48223001c01c943b0221055e34386af08be1154a2188b50d0e1abca2080048223016c04080830f66511c9bf80cd000e00e432f81ad02ae1a340bb86250cfa3d7c088836111d905dea2f81770a86144c7c241ad80b6020c3d9937f000a01c40bb85d90a26411a0bbc51321d9055e27588372dc608fa066c157007101e6066807920c600e4284906680f3002c0028045019a3e8402390190092418401480070072020402d807920b605dca1d903720e620d44798f7682ef1a3416481f8819b002c0028047008a012401480390102117c22a8177035a1a34129840f06860a4416480cd00b614ec28081bf0aba021403c87b3288e23b22aed0b72ad23dea280c00b000a01140148fb70a023dba29dd0931ef2140633e885480f301e40df8034819b42847d69021019a4222207c00b021200121d9c23704622b72195c22b15c9094e01c81ad0d1a23d20d6c1ad02ee001c01c80812876002c821802920a220d433e88551ee506b60bb800b00720204003826f00b250ec41a96e30d6e1ecc9bf85d904f21a1486a41778a0a00e2066c65d081d01e632e956080730334040803920d601e4857803102ee412c0d690cd04a61a1402c808306560ecc3d94253807205dc8258059019a41ac03c90af006201f4040800704a6020c81387b50cd633b4187826d27ca0b6c1ce839f1f664e2488241ad807205dc8258059019a41ac00381eb03e206b400582530a5e409a0d6c4d7007203340f781f1035a409c12ac245008e009a0d6c0cd02ee00e4825906b0102016403c90af0062020c3d9937f0bb2440434887b5282a4f9403e81eb049a197412982d709c609540228fb3026204dc8728efb15bd05de01c80cd20d606b400381eb03e243342808177204d140602d8079215e094c0228fb30cba016c0188081000e07b4041840f0f6a1ecc84793e5282a511c271938904aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4cb623885f92659572e0f381e9173d53a60c294e8ab734e34a2748058c06122406e8804ab67082cade8310ab631a1c90a4e358e4638d2ad7c0bf279d56a61279210ab4f0cb495b558f8956563aacfc467071156762368776a9ff53fc3bc559b914a1632accc4991cd15656170846f0f413dce23f953080fb01f40e3477988e61de2775d63d2d56057a75dc9071e193ae69e0952c9b6f36dc75d8db90d923baa6dbcdb70d8a3dca6dbceb91b6d564e1fe8f5713c9563e38f840b1685561e24584628b3309fc20d8598a77311c49dc558587fe12da0e6c1cd0441560e18886af2af719ac36b557988e25474a5a55718e861d72ab4c7291dad558e35c8314a67f125c99f556188e204aca3a89e4aabb0d9c1c3555784fe128c9e2484986ce0fa4424554d8e5a17dc09895d6aa8b1e2cacb5541893a58522bcc5ab0af154d62398f0caa5752d49df9548aa530ff487289e4aa43091412382d4a1eb43d4701551d826e4f429dac4a12769543e250950d88fa1312a61c5ff298554262488e68aa0b05b40e14817acbe205a38fc3ff080a2d62314c71f0e4e18a2a7ec13729eb1ca41c454f38d16191a87ad0551dd90cde38d833690ab129487a47e7ac5a1f9c42a54ef8bc611643e152eba5d61f929dcd3b910c253b61ff84b2a9d70fa473454e986e21f0a295c6670a550f8eb4f818b07c61662a71c28906790f6e1ed833ca9c30dc423154dd85ce4ebc18980470cca09aa19bc24d070d0cce19b843b066553663f5891110d553563328314a98751949d54f5b8d1a3d6aa5ac4710bf204dc0fe54a98bfe04dcaff54a190c2524624884b2a77b11e42ff87e3120e4ef2787c4991e1d520e3158736a77b0edc9de8776a903046c1ba54778fc607f2a3ac7e5107e0e12a34c17d0c220f2caf78214a8cf198439b44c1893e13029e8d3d10711519648787ad13c941862ff847920c20edaa30c3170626011caae545d808e01141d4545b894e12faa22ce6928871d0c771544188d20c12a15c469060d509e24380130d9a50661d6804b0755504e3a6932aa80b121c39986010f114fbe9f7804107513e5ea028f971c91501674d83f317094ffe23d9484a7ef1b7493253f38552456275cc6cf1d7123fe33386d8909b213447f528180ea0d023b9d4b50ee5462e96d92810602462a9f7c3a9235209a29f4c66b0db14f8e3b6946491e3208c478419b8336065401353d5a7324ea603a833c9ea31dac7a8539986860cf43498292a72739a46a482711c05405680a9388a69b1d0c9a653918aa64e3e2d485789fff12140a88ffea71311a425a4f8b8e663e2a9b6c7f125d71f740e14a89950a2a2401352c1a352572c1d451a9875219bc1d6503f894a40fa789c36b1e2520a61708828a2ff1f7440cc1c3024658f22e5c307103220842e5885d0a6d447e3648ebca2371f9c18351118cd64f22886c19f2125442630a8224a20b17142c75101a71a4e0a87ec4a1044543d630a819f04493db624b8e6890531bac7b647f38e86153c0be858e865f1fbc3f987a110520cba847c4a127653eb61388fac856b0ad495750618fd6423a1f1d06107c543c62f085d50aed43b60b281c2a1d31e4c45850e5a74a12ca86ec7430a9e195e3088656a1ab1e4c3c347db8fb6072285fc5f921a9409e302963d07421e2215bc2b7251257a48af42b7a17e0aac15b9270969f409c5a78d1ea1b317e423590d5825a07f2868c18f2c2d433622c839706253e167c28d1f081a2d62864c483074e0c3c1054f3fa93213022ebc76909063cfc18985d7073e1e22862d167256e0a7494850bfa27e0a7c8a650bb89d256dc0248310969f0fdc2068b4e8e63120c39886d50f0542de00a828ca1670fdc91550af85720af415192baa15311e49c850a1ab823d6c10e4fd788f23f5a849c36b07bd3f6623c85ff1fb1423e4888778a11308840378222a10b120c0a880dd0405420690e919b065a48ca83dd0731e320aec79450739e2a417c15f906ca0df1d0c970506b80d6068a833c27107ee4aaa831c4590621029e05382d2a0c31a5c0388290a0b71a243a550558dd63b2a1cac39508c54146241825f02a20ea2827c06b03513f4623c8fd08b0b09842c24fad87ee3eb2825c28b067d01b60368292a08f127c9b75043a5de4bac37e92eca07f066cb00503786ca0ec281ac4a727253cee3018f3aa063002c146502face24fb414680750b4540b624883f3096540ae215923ea04f409c20383f31a21409e5a783f1162140961b681150751408e3c79238a04311b43ba501fa93e404a80ec25906293bd620a8ef4a0331ae418350158a4659f2802c793247d3ffe12e83a89fdf4b2c96c4feb80d201bc0ed4fdf832213e42d14fdd84963dba7ecc777277e0eda7ebc9070fc617fc1db8777017e1ae4aab4fd1920e1f8c24185ff10020edc3bb84592a513f262f5938a9f8b1db417584629f870624a954fbf8d8e0b841824f878c223e1a7dcc1832bd53ede9bb82149f6707bc1b693929f5317fc23c8fa903f9040e2d681e08203040c0804faf84e24ac27d6d1a92cce4aaa7d4d3bf27051f9e40f87e69f4b2f8c1388bb69f4301d41484f9d828205440134f9788160fd45a74f91a74a12d27c3cf8709693e361d7804f0af53e2e24294a09f0f4ddc10b4f858812102c5884f8182e2070a7bdc4590896117c07a4f7988b2112c1d541018202) (ReplayFast.packedGroup 6 0x3cc2047c45d08ae0f7c05285dd0bc20b6c82d88c90d0e1a2c2d3808f2e9644aa047c45708ba0f7cba3808f08c2115c19f9065208a435c7e6c3bd0646374a047c46108ae0cfc7e68fc7077e023a7e6c3bd2e9e3f846e983231f995d3e1de808eae8f118422b833f08ba0f7c82f903d1f9e422c84a83c50b125d1a464c24508ba115c1ef80a505b6199482d876d0ed6191c26b845d08ae0f7c14b88c92e964164895974d877a2982ba5c44f08ae1da4ba4c4bf0f19232681e8fcf2116232484e505b8ed6416aba3c3231b952bae1958aeb2e8e08b41138c10ae8f32ac1198b9eae8b427c3ac912aae87166c86557418eb24382b9fc75921195cf63b6876b048a13543388646a2271d6486150b5a226545485a573b8ed21e2c84f4f9b8c9a42d412990c68c9b193c32690bc86c70ac417e80891f360d8a22dc6c508b55ce623f8202ae6f1a1c34982d683cb19ec0f243db88b20f6ab9ac12d25d642fa414c0ed10515cce23b86c708b55a5630685f12d2957361fa9490a6db05aca1a83ed26d951ee018865509c5139632e84e4a2db00ac8b649b7805e26daa28c05922db0a8c04151558d0a51ea4c4c531006e262212bc03d04ad3e469b382371f213ab623f95cc9b5336a43678eaca28b51448a2916d05364552a28d45105660a9c93c5451a52a0a7495e44e5a8a2139279fc47d1e7d5c2623d970909855cc60b5972f89320e6a18cc48304b20c62b96c5ff0c324f749c1572b86ae4e22b94c6a307ee1d82b93c41f2cc955b61b584152ad914a639185fb0ec6153c3049633117222ec44d89070ac61dd43b884350a52214ab92c47d2a795c8e23683570d8e57e49c4571991d622fab89c35709615b6625996b9a85a1882b08c3e9096153b623394eca3a7552439691d2abc311c40fe55c5851e0a3431595c484cf0994133800b0c560a4a3f9c6110fe53c9e3018f26ab4b11acb6c54e9845a5c4a961c4992c213ee620d94e89ee304fc7dc4ae58be23dc229fc6610a7d117e2388ae4889b117c00386b9089a0c5a17ac47705e94ab624195a4a2831224af0431b80de0c6a3b3c7430ecd116e2f8845aa15f11acb8c491fa28242ba48cc919129e08d448f4919845608bc48c45858cc216128d5d1ab15e608d45c651b1892612446e94993845e264a8d5c22b045e2b7a8d2d2ad234a46c419191aaa55b4b0cb5c92acae4311dc3ba571f8472246ab5ac2312d695c7623a81feae03123c23156d988ea5c02b69d6d32db15c6e00a800b01bd5c6687281fe8f5f04f43d757178c1a182466c5715a77e589ab89c4950c495c463f183b7017e120c18b845910014dce40083b708b24dcaa25c49528951a6634c8646ae1f11aca17570d88ea07f2b85c4870f115c26228844707555c1e3109705a85a12dab81c11902b55be612296f8a0f718143c45073a0f641cab80c4791b1d3cee2428f3aa26744cc91782ab24393c4e0f68f12906b11d441a507ba0f60ae415e9090a29b3e7425c42a185424532b7fc4db0c8618e43a585a6adfb02fcb7dc46b03fd5be61248312adef17bc2f68e729bc717bc2f68de2adeb1ae400347af8aae1ebab79c19321255bc6330866507555bbe2439026addb17c42f68e8cadd74ddc9c456e98e86481a93ac5f3183717bc2f68c1aa2d71ea43af50cd890643328a7c5ef0bda2a0241bc47506a620da857d287255a0a748ae42a1a15e0a8415282bb229d0a868579153054245aa8a8c4851fba0eb41d582451f39450693a91510532450293ac2af054649d2b73d6c52da95b8e0b2839aad9f0914b6756e1a8ba037ab6fcc6111ea2e523fecc6919ae1b3c65b47af86da1ff2109c60d0f5e084ab6ec49509695b6e2f885f30bde308a7a7c4831e9d0ece1d98231046e2e32b6cc99104562582b69c231046e2532b68c5f10be617b461743b38766312a7bbc0451eed5b3e12382d2ad931f8c47a4979ad9225e460456c9846208dc5cb43b384562eba195c3b306560ecc57d823517290ece11c83b2865708bc19556c7a4a219e49244f4b8cd23d2ab52d6a508120fd462456c588d611a42368bd2873718343d7821487230e6c1c8515f8c1218728a6d15f25564abc15f914ca2bf5b148af82a922b55b1615582a725b15b0e037807121255b062f885ef1cf55afe24281eb1edf4ec47b78462ad7b0c941909224ad774e3425b52c3864a0c8496156b9865a4bbab5bc6370c561cd2b5ac22f12595ac62b9846d274d5ab63068216ad4b312c1fb8c96ad271834109568b87ea317a2e1c85f0b82170c4285689892650749c48c6eaafb125cabe56798be217bc2f68eaeacbf174409056538c1a1254b4a56438c1250bab15cd5108ee377a7a4c0151e91587636784772d11585630188dc8423126c0f48210ac2318440be8218ac0323d49d29388abff190c318873aabdf125466e47e781921b243f34331868e0cc2af6c8cb2c3a58a2aecc31700965762198c2e1066157a6a2192faabb71064263556398d6089c59245a188f21f8c48383b70b4202fcab155798e5255e21e3cb85064f33741138c3c84234dd4422885104220c9c1e354658bfe519445655d18dc238d498554bba9762bdc10155cf840e1cea9e4c65f279155a633787369c6b38d4ab48e3c9c6b1c9471a4c2d8c0630b2ae6c6030411563e06e814504051c7e38f958f1c390976210825d01360b4aa34c49928d1)) (q (ReplayFast.packedGroup 6 0x1d4c794904d0d160a8c83647539e7a4164155868a8d371a6c35245758cb61794275805f0ed617742ea85e121ce42b487c867920be15d487987531f6219ec3158749291e1d2a3a9c4eb0ed617842ee93cd2092019c476856110da4dfca23943322aa1604a31874d21de1bee1da827d0dd63b7227ed0f30cde13f236fc51520e502e602d80b88d5b1604a8d465ba12a179432d910e8d373cf415590588cb71cfc32d905f2e891a6689490c711da3ef233dc04b2b1119c62f29095221d196e88787552251179628985278ed21e2c87d44fd80be1dac3b495bd21e21cd21eed09521c50e7e35686fd0da10d7e409827c811f091433294f280bf0e7c02f82c5011e0f7486790650582422c1af829704f6435c27e951487bb091402f83dd0cde0b04293805f058a15b628190e68a4f149c281908c8a4f1d6c28190f2873f149c047805f05820b1412290a5210e42c41ee866f073d149e047805f05820b1412286712e7a0f7434b908b2e82433a27ec8d3298a00040e08ff687bb1db43b584d70d310e7e3ad90bc811f023c1afc0a500be0b04ba58f3c84f71db47ca408f80be0b14047876d0ed609ec33986810cfa442c881874b04fe1bea13dc05f058a0b04047909100b60a5c13d866f0ce2441c85887570062442c87382770b02166c46f94d31fb509ee02f82c50582023c848805b09d60a5c3b585dd0bc209ec858803106be441c3ab910b04ee160446f887f0f7a02149e6859b03723f6a1afc03100be0b141609091052e1db43b587692ad21cd412c83a70ab23ed40df80850f6a4f94a3d86df21fd09ee02f82c5058242443b587692e7a1a5c7f0910a811f017c047973d0d2e09ec3ad875921f22324893427b80be023cb9e8697058215b484e408f80be0b04b9d808f00be0b0413d835f073d0f662cd8276873f5d2c894435f80b6017c14b876b0ed219bc1af83a7073e56ac3da93e50e6a15642ec439f837e06e47d88f99119a1d647dd435f8ed61da4ab4427b811e42f413d81af037e06e48568fab1faa15c4a07427b8cf20a5c43b88df0b02017c13d8fd522261dac34b83dd0ea509ee2c0876b1186544c861408f80be0b0404742778ed6544a047c75b2e75017e02f87690f16416202fc27b119e4dfc052808f00be3c5413b829720be3cd43aa8f391e4a0d7c1da83d90fae3c221afc76b06be4eec79095531e6109ee052808f00be3c5413b867b052e09ec78e8671073e417c7838f34873f1db43b487030dae3cb213dc0a5011e017c78a827704f63cd43aa8f391e7a0a5c3b587692a2a3cc43c68417277509ee82f808e80bf023c82f827700be4dfc467839f2106259440894c500b245b43b687690c9a13f43aa8f6704f6445227ec27700be4dfc467829709fa0164047839f210623ec4b28811298a45b443e91550b02149c2f2874d0d1e104c85a852f1ec117963b68769015209ec7b545278eda1bc43459122873f420c13b805f102253149bf88cf09fa21f48aa858100b245b44b285e50bba17542f0839f0a1643ac297865a873f5cf42758277011e0b3c2098259073e1d343aa869b143a02a227ec05f26fe233c13b82970a4e13f483490ad2a2a259487790cb13da43aa2ecc64f29cd13f627e90ca8a4f017c9bf88cf1022531402c82770eda1da4281906522da25947aa90d304f719ac18786de84f3436c3aa90e080bf023c3b587692002023c13b82792106447446994c520ae016414b808f04ee09e484188d3298a233ca2385d900be19ec13d83b50a020c7485c8f7f283653247ea806f0a4e42948aa858129ca020c0168faa8a4f1db4293541ba1721db4b1a90c2a23b193414b80590bb219ec13d83b50a020c74352911d0eaa521c018850106a251443da93e52836539aa43c76b21864eec85c511d8dee4472a0dc7690e521c8c750841d1c89417e3b58769200109e613c905ea1071da43c59082a0bf142c834439f8ce21db43b4839f04b21b7c88a505b80de506a800c39f2ad109e614b80590bb25cf413b808f059e09e4347850b21dd09e6b9e90010d2209e2800d73d09fa1a6a4b2c70312c909e6b9e8501063a1bdc34d4277811e0b3c800808f059e029479490b10062416c826906d052e09dc40894c528a109de02c876d04ee442c341827904f60c7437d8691219e417ca38c87f0f7a514282fc74322a909de3b6876b0d1e4eec37d83b5063a09da82dc08f059e0294794904d00b241b414b91030bb22044a6290012162415e0189450a003142c87346a7810a0704800468b8ed61d243a58581076a3f32047c08f014a0b6a047c6a7048a1994a79868b20be023c3b6876b2e7a191c82b90a500620a5c3b5905b2e861d2282dd04500b24384ae49486a0af416c82b845d08ae0f84ba6974b20b1415e230845720fa415cb65833f2e9e448a82dc2970ed6113c22b87690e921d2c2c083b51f9a5d2482c4fcda8e24552345d05b20be02941228f290cca1a2c7888f1508c2115c22e86890d0e0f8479c833f1f9a3cc2345c76d0ed6191c78a8f110eda5d1c34554f38eda1dac26b94f2a13306fcad548c98ce21dac3b488c88adb1da43aa973f213215b4b5b50958ed21e2a82fc0a505b6091433286a720be40f43b684610ed6115c32396cb067e4254ba7c323144d5d1e23084570dc60c8c19f8a26a0b7029434e82da9fc31d5c88390e7119315b439a468b8de2) (q (ReplayFast.packedGroup 6 0x340e530874315753396021831295ef11d417f81fe955f1aac38647e788ea1f9a54fcadb0076260234dc8bb120e1a6c56d4a8380861184227831295031b247794a7d82ca5cba51bc46d1e1928ce236942e932753a49bb96d49263264cb478930932708e44c94a1d8be611aca5c49ed8be211b4a5c49eb9d7621824b7c5f30bda25ba3edd0bf025a1f6a4cdc887117d2626446861892b750b4259493dad9222ea49bd4a71175248e2f885ef15252466305860d13352456954930b05324b4a261c411098523362ae847f0c0a59d4aff88cd0f1123ee28e919690eb564443a48f389ae18540c696a32dfd23b62fc88e18e524e7246dd4b52bca159a468c3ff0e4a11b443595d7122210e479748cf804a004c24480db2c2a057c10148cd8c7e18c4ac886da91931a8c98e48c38f161312460d38d2da921fe246873690f31074263487781b64e8a43ac6db2c51082e246820a90e31044a9d486f8c0615f23e2c47b0f8921b626a84db0e6618042be481586ce0fbc3a1946890274a3c93e82a3228d20462369604901711cc40a95488faf028c0f145978b2e270a37dc7230df51f161b5841107591ef6236902c8f4f0dac2088759893a0f7a3aac259075d1d4e44886208df71c9451b41618b5e058236fc3b103ae0eaa360c8bb0c311a9e31c86310d551a6e54c962714111a6656d8699151a1b3c4fc46998d8a1b1c4f546978942571a347c6f106811a2e22983108ceb127ca2c4671ae4a5002337c2fb20c1196e17e80888cb3129cb4d46558a862a7a326c9191279179617e96e48bc3291c4c081372bc1139601e84e48aeb2abc3948a408a0f1dbc3c544fd894e088a271c3ff2da9132e27e90a888bb0dac241960c873f5c5447a416f882a5bca057c24104861e82032c351283900ee565803b08ba188445d87e3120e0edc29889528077188448a845d0bfe079c3b184cb09aa22e445d88bd27ce22943f1890709c61ea485483b72706254c5408123007602fc032871b0cb21ae4283886d10e216bc2d488db0f8a21ac38e8937150628cc092860914fa05bc4f580cf063202ac05789bf0a8e1524429840d073e160c3af445d8ede1e2c22e456d869e4eb229dc7232e59149e23d84c482df03043608797118e05bc27787410b21141e3f189071e5642a227ed3bf12a5138e3f18907215215849c144c98e36048c7d4445d89aa491a13ec64f04fa539a1eec6af0d660d0a1ecc62b0c6a1b6a0e8c1d1209d015e02b87a6876711fc9aa435f8e6655b2163c4770d8e17c43bb42bb88fe201a154c2350c4109e6114823315e5019632a806483cb0ecc4ad41b9898e12fc240878a811f22ec9b440438a4e142c021405f88f24e9c4a940438086017c047856c80bf017c021c04307b90216155805903c9017e281805f0eda51f4877405f80be02142819068810b010c832405f8372141c0dc805f0a0642b202fc1b9010a0aa402f85031e49017e32589890dc61ae402f8031057a545446888d327ca531413c805f08c2113c18b88f31ece23b47a1839d15ed0aa6042864b131206e415485031eb10aa634e90732a2a233c47081b90cea021437e805f055214ec18e83230ea23c42154d51511a653140dc86e300be00c413cc46108ae0424a288083068601543a88f74837302143258043214a26247aa81b92a2a234ca6282791e4200c4084808300aa3e0a13cc0430a2a432a0dcc04305760a9415e908b208a09e47904085808606e404290d284f30b1c264827884fb21bca28427785460164abb94508373140c87580858eda1da4abd4065806e3392021c043055209f4032827d2e9501963ad909e8087196c2f2910b21ce42c413e876b08ae1174021862b0e921d2c2c0859b1fb60f7c2718065212200c40dc86df010a1ecca2384f50cfa09ec88140438cb61794885827d2122439c85882a900be1db43b5824506be010c34b83d904ee191c7ed85151e5206e436f85ad1245010e848904d0086138e28a8f288087019c01882a70d161a3c88180431f12138c3d986a689c74dfca2388c1295e45547ed83b50b02073c82d435fa12242c438d805f0eda1dac22785d508ba178412283ad0afa3ed413583810ac2004c0208d030c8e3ca434b82a720990aa633882a90c9e192c7cd42a989fa09f402f876b0ed215d433795bd0552425439a8559218e427c7de803b09c621d43de835f0a2a3cf21afc05b21310aa602f95bd0cde19e413e865b0ed61da4154909d210e3e9c01d87350ab2138c436944706be233413b8fcf0b02019427a435fa07a0aac28a8f1885530afc154835f0cde1dac3b485151e721cd42d4827684fb417c13e8575a12a44a213ec65b04fa4254895435f8a2a3c4213ec57520be17943b6876b0baa178484a87530afa1bec33c864d0e921d2c2c0859b076a0f5c34c806704fa4554379887f063a0d7a34cd0411f3e3f1c4768065298d193684a869720b21a3c34b857520be179484a87530baa17842be86fb04fa0ed43a685810d32455213ed05f212a1934033827d297e1a6634c88788c9b1a64405427d80ce15d482f864d0cf2425413e87550d36234434cd3e50d311d5637591248d37145434d46fba1623ed4476856110da4dfca2387550ce61a5c347904d2206019c8aa94330b021bec3a647558ed61d243a5858107ae455482647538bca017c33d839d03ae18ac21483d70a2a) (ReplayFast.packedGroup 6 0x57fc32688ca8037004c479801b10fe004c31c86310c861d243c7873524de49b4681857506d610544f3487f804a2b2c11889ad002623cc55d887f0cfa453c79086191176241c44d887f0cfa00940098ab501de153cb3a963d148e048c3948d9a90ff2b2c788802490df588cb1e480d81fe5a7a356c0a12d651a6644e88848cfb235400986310c86081c43f886e8cf703fc25393f48cab177cb6a463f88ce0ff425944d788d25b52150c4a7260503be55a857315b5008630a84fc8027006c3c98acb0026008428a925880272b2c0108012804b006c53d402180363c72009c64d09ae135401080130a35008628992588027006c00996cb09ae1354289879324be49a4923924f227648fc15f80310cf9004e00d8013085610b431c863109ae1354355851b1596193401096a30b62235445882a08043004c26b84d50c7218c4355851b0c9a006c5658931004a44ec92f82bd2471004e326802109ae2b2c2898013249e3d6431f80db01de58a434c93328c7f18fc31884d7279e1b5c356933280270a5c565867b0c7e18c4009913b22fa3d6432a93cf0dae4604356c699203a233a32ac10922ce44b4380865480272b2c318801309aa19f4018802b005a00bc923919523c24a647ac80db073a09b233ec05b0cfa006c56584d501061ed43d993e5288e13d42c085b10d5a3c7492346ad8ab218fc318947b0bb24d3c92f86db2c2a3d6233dd6cb09ae13549a89183266a4cbc33c805b0062073604187b50f664f94a2385d90d5a13d2012c01b2d96135c26a893124d2491c927913b0062016c04194c511a6144c92f95152471008600d8acb004a24c40104025959608340e681f30c9a009478482391295193600d8792839b2b2c7ac8025803600863c992588037006c5658f210049006e40680212d96526c4b680ff00360734326402592d22b2c01288b90c310096513802527ce2b5454c8aa703a31bacab741cd804218fc31880db119e5644b9c86d7203a554433d8314804b20345658a27004a0834115822f01da24e449180210c7e18c44e44025804a26b44068acb039a3d62012c0e1135a008423e953d0c7218c401284a10d2e53449da84bf03a2074c55749c981b6564436b8a00901b25a40108acb2d96203448c861f11724dd44e4801b12da26b45048a27119b03844664a09842e126c5134a01804218c40099551062a108c20f826a9393008423e863f0c62280406d93cf0dae553c4e44a01930220344d689691596203448c861f11761f8c45c9375129650d422f8a61222e291a4b4c021159617ac2f985ef11ba25a24fcc6d706292726010863f0c62036cae988cf2e721b5c79b480d901a0736250802108fa12fc31f8631039a56444e4480d8942008423e84bf159626042f989f90846107440649f995aa18e431886ab1ec2273451386a3069e48ba4e4c6d70942008423e84bf0c62036c4679739062a407433d42ad893a0ab24dfc411283d19c635192fa8037008423e96cb0c72006c24f82e72cd23ca47b2401b804218e400d8670936346b4ad3930892db127c9e2494f88fa59a20e6c4a101b62374b9c85cf0399248e4a780ed12d92336b5e908089e3036c18842a19eb22a7a010c2a1130213c456582350042252a278ca09159623342f984f100420a8449189b111761f8c23a81fd024621b440649b18c422b2a491c03b14021d4c47a8a92919b0a844c045e588ea42fa278cacb1e420a844b7861b11761f8c79e42ad882255fa150c63f0c7218c400d847f055a179430286db0f1257fcb1e84f107424f3ca42810d222e500416986ab05422732386c49f2ba5179631f86310db20ab423f86390036004c34c878b26aa179443884c7260a500420e92cd04d2273414c92a68bcb18c432187350c7e1b64b65801304da15d49af930b255217949ad469b8f163dca156c603055a2b2c49181eb1e724e84303869b0c310ab60f58f390c064e8423f863f0c621b6c3c480210c7258f42b893d70212043438686ab119a185415a86390c861d2c15648cd804a006c30b84a129a206e420b81a8856b127420b81b8855b135c012801b0346168c30b429ba4e60a6c15682b105324aea14dcf2d05360ad2404c5f10d4f55ac435402180421a9c36fc78b2645008635380a10036004c0108481119a59a49da88088d4f18e400d86a7090254f414986310d56190c3a5801304d203bc051870d0b5a340c0548ad514121b244df8355056d1a9e56580a3153a1a9c54689f911662b3a353ca9d0d322b2c491863f0c621b6400982690c861a9c38685af0c3226c439a88bb0dbe241c4e48355058e4a2c1278a40939327245004a9d9596182c304891910f62a72404c0df10111b7e23d8f250dbd3d8625096cb0c7203fc1a194d10682112cae084be9eb3252c11a89809eab3c8430e4f4388fe54f279ec981153223d45044f39889e115c3b488c299cb11846724f35855e0a6415891529e63010c1884f2da5560a7c96c4f2b881642ba794c4190e313c9622893b29e43182c553487188f621c278ec94b047229ea78cd29125420a9493f4f15a9325432437c4d509b605244374f11846e2602784ca7b13023dcc4d64f07846a1d4c22f480d954e26044a58a470c1620322f0c5e115693bce23e93b489fb03fc27e4ebb88960f5419e46fb892a5caa2bac6fb0ae9272637d9448936326c44df88b31391)))) (q (q (ReplayFast.packedGroup 6 0x6f24aac9f112a906f600393b108f611fc33781bd097a029451e89d71f2927c64f8823512493e564fe89af0c66091c00880230c8a1cdc39280a302b23c948e791d7054a47a24ebc0a30c66191439b82470022008c12281591f2a3e644908f27049e275c9474f999382093c7cc812b12e53e661238245238e471415291c89f2b3e6411a8f9512a13e664908f95849e3c6612382451e313c4611a892a947b11ec52149d7a53e0a9493e49bda52a4b6c17d9190837b190431980110046191412281bd0eb2548405086d928ce0564990929523ba0e0c4ae892b046a28e23acc7590c8218cc12382450db24a5495e829925b51d6632086330c8a26e44e387370e4a1b6499041bd8c76091c322824b048a06f4a90829b13720df620283ef124226ec3ac94f707c106f632086330c8a1b64a3380a30022008c0ac81bd0a32478a0dec245037a24ac1be8381254519be33782970c7618cc12382450d564852337c47f08f618cc3228245137a02944a889b9138e26bc39b8725246a19bc90c49bd88fe11ec1238011004609144de89d7135e2554169815729123e5449249bd88fe11ec31982470022008c3228245137a0b4c0ab84bd29121cdc7888f9914793c461228f10947b3f644a18f9514793e663208633048a1b647844f958c8218cc09586d9237926f623f847b12a226e44e385ff137a1fac48887250ef126f647a89bc82af091c122815692f71c944bd4f898492092c23e96f92dea118a7c1ca390e4a2b027bfc4a109024ec23e4d6d30f9225ca7bdc2af0532455a0d5c1ab22d206f489741ab835606ec8ed4f7794ee08cc4be4f75849e4a9a7b7d21b247e3d3e1be8f4e9ec30fa47b04f6b8c8218cc2448f678dae5be27b2c0a12d9d3d862d094a08eb3091c12587589eb312544d44f55aa924e3431f4f4f86fe3ea279ec471046654a279cc1eb0ed212349d84f3794863cb63928ad69e53275c39289fc9e4f24ac39289429e4b275c492812b12a93c864dc8725138d3c7630686131d953c46a5e895c9e133c2490b82fb24613c2618082ff24213bde4a18a3d07fa29c2555ca3d0e522aaa51ac72314690d0e25182e7068607ac244846306e20dcc2bb80d501ba009a04dc09b04b60b4a681c73326f533fe13f941e99cb0d0c46c833c879f0dac32a876b008633941e783aa979f05f41f7874309324e1a407c80f042901b6161806c875b0dac20a83ac961b1d8c2fb88389617124c1a4960095bf05b41cd4adb894e03fc10e4ad58bde08c424a86cf153d2b3e9bb93b695970d24a274abbaa924f74b194ab5844642244034aaf8c12291a553c7290acd2a7e23695f909691d560a787548c37153c30d95230acd15de1738576953b0b9c9fa8577867a4ebc2bb831095334dd49b24a93a6ea4eda46dc5f9026e236a342c89d0fe10efe184830d08c50ef6342947111bd0eee1df83bb256902ce8ff83bd23ed024e04e8093004d004e059804500252a361118a7b888e0822530c46d06b25b72523c5ed0c3901468548051076d19f6116867c9483153c304858c8cdb08c41cd42e380923d2c274866d0f1102de35880b709b1004e00982e28577004c15d4a2780264532504c01322a128060098f4e93cf004c7ee49cd80263dba4e4c0132d7d26de0098f76935b004c7ce419b8026066a4c9c0131f850406009810081eb004c07a498180263dea403c013100d236600988d8879f004c1e7496f80265aa20a6c01302991b3600986cc92d3004c9fc495b8026582a4a5c0131ded0c6e009831a9273004c94949318026522a491c01328e5191e0098646804f004c01340578062015a48cc54f11e717dc8e948cf919e23cc6b186c51ad923ce36786c71c55233e7168d6f0d92390243fccbd08ee318a165c68d059601b2077c0ef2ac62f3a436c04305620a9480b477d8086406a3a4d59510c109de1588299209900ae01582768e6b0164abb89b6823b3b1c6fe86eb1dcd046608c811d088e12e233ec3fd132507ee09681fa84ab0b9c2f184a308c61f0c003806f0d72095418946558026128c173836b272a3ecc0f8844d28ba009cb6194e28ca311e406496408897116422583a889ab13543be8bcf045231aa326c01301ae51ba321c639161a0ffc5854639880a102c67f45e195e62c341148ade8aef004c33588d884ab004c12a800487a3078c1e881da807325e465c8039183d136e89984db226a0a8c91144db857a0a9489844d589aa08ac1188bc489ab2e3c11b8c6081df03bc5c7823515e903be115822f15c100ee20a955a804b0d64328401b88ce583a009cacb10fe009400984d509b6006c56d8a9f0be23c9c07793dd1ea9006e00d89ad1596246443f80250026135426d803b0c023c9c2d785771302053c2f9846b148e0ffc32a403b807600944c0846b1596453c00980a3003626b424a887f07363d540b288bb118a1f8c43485e126ce3cf4b6a812307ce10240ef89cd0a263bea01dcacb229e009400d89ad092a21fc0099675148e119c7aa83ff12b5006e565887f0c7200ec56d801b004a18e42f9887f1eaa22ec3f19367024621b423588c510d257340098a4714c20ffcb4f84b301fe124c5134639930219f400d463190d215d623595cc8037006c565896f002623cc43f80250c72190c3a48f55117623143f188691302178423595cd14c212940c584152afd006e009801b2cea) (q (ReplayFast.packedGroup 6 0xa6c31d82970c661aac122842b13520a8c14c82a50146450a4d4c245048e253493b82bd014644f24a6c2471299262e4dc8297053618ec31982470d56109421684a3128e19bc4a6c0a31e69251e320863b0de6091414c82a5253a29dc1918359143519be320863b0de6091c122927b24ee29dc380834d14350a6e31d8633048e09143378947052e1aac4a684bb053525363b48928928f1da4494866f097606f44e549299f1202ca337c481098a19bc56895470c8218ec379849d048e288c52e827125a21bac551466faa8e190431d86f3093a21d44a6866f135225f44e582272646251a337c247245249a43378323247119be00c80231316282c4da9323034619bc49448758c8218cc43a4cff87d20d9cacf4ab18f2649a2555c49f1f112a3e8cc919f0646466a537c46b1f2116661258491092629542cc8a14947b0e842134a398926288a41bc409106d28d61fa89ba9257102c1ff892a929b07b43b48f7e8df325dc4ac894d0df225aa517d6f903f209da4fec479046e0fc425949f7894a44324f8c233128d27a61ff83f514552786123824506b2260c20d80a6923708cc114891a93bb0d5cb5d88ac93af5bd4b7c49d3882633fa4e8c2470492055c4d7d6d7067d261e1d584c9075123062f8823108da0ffc460886a92e34f748af49678c1650ba48bcf77122e08dc49d484f8922124c42787f51415257e7aa84392a9925761b3954c92ab17c48104951869212ba499d101096524960be90dc922b11ac87290d89187213c4be846b096621843f1894721b22ac2436c60d0be6216e2ef84b2909f1254248898e90771834409c5f10c391fd61238249094e25ca3ddc92908be25621ddc9671266117c517437d92be1d0c4b8420b8c0a082a0e5c47708b5055e0ab89d1141a0d5c50d4157820e27841a889f6820f0d241a58a6e81671eec0ab8107093e127425084470c7618cc12380190046191412582450e9628144d48a2306fa02cc0d1841f0752073c0e592f105a61aaa059c2470166107420f89cb0776251a1bec34706fa272a1ddc27102d647da059c7f5077602cc8fc43bb878a0eec95547f5a5c20eec8ff41cb8032008c0e581a28f77041c24e8a5c888b0d1c127928e82af041c24e8a5d0f7607a40ab8763088a041c24f848f14862814511847306ce0b8442d891111c62a523ddc107094226a20abc107094226a4083849f093a290c56b8a0514ba288c3dd87f502ae272a3fac247048a0d1c138824f24e11eee083849f144628141708a4308de11143dd834b15a11eee24e8a5d128e0fb40b58023003212840d1836703d2123c7e58851107647c41c48227024658f44be41578142055a337c16b23e9113e37189b1064a0c8c8d34445940a3cdc3228107093a18ec3a5871b088e11143c2860114861ca455844458942127424f8ac7091e190431d8247097652345218a5d15a226a4511846f06ce0fbc1a581e90c1a0b8497092ab25ba4174222832d078a1fd410c4107820e1da422788c284ef091c122827720da406c14f903a84ef091c122886d04ee40a2287c95d13fa27dc36289e8897b08ac30e88912e390df620e81bd814a5b3a083c1071e72004400f80190492092c240846301be0012083c6330c8a06f41be8951020e12f423d847f0e6e0914287810d1025143e4eb866f0a1e14542bd44bd86fa092400c824b0f76118a088cfe305fa3f92083c95104920064011824b020e107c88b847b124a277423181ed109e261c0d18110820f25441be8633048e004412480190c8a092c25e8463000a1cdc083833d13a63ca483b905306423e4a25ec6330c8a11fc25e87371e52275c48a89af08463c944aa91be93af004401181d502b124561238245122925464a889b9848a091c4d1c29b12f70a5c3ac495d92ba2b343648a8e92bb1b3c3638a8a92a30df405289ca9027204c18082ff251d204e8c482fd231d0df60de837d12ba131c23f847b12a225ec31982470c8a091439b8813135e4c2c17e92a892f7091c1228f291e42431417e914b054649fa4a8c6330022008c322824502ae522439b89511e523c9c4bd91cb05fa47624bdc97b05fa486c0dd914a92f748e40dd916692a3091498592a912a247ba4aec37d0989254617e8f2486fb06f4124824b06fa118c1be84bf048a091c78081eb03da18cc322895d12f6268c4c18951135e107c115873713e125ee1be84bf12ba07ac0f680110032008c0ab84172912068ca1f894692bb09141238f0103d618cc00880230c8a3f8c7f282fd135e4dbc0ab94891e521cdc79291be86fb12f41be8245048e0a6cb6787598c7618cc355466f95561c9451a437d897a5b3c4e541bd800e4ec423d81bd0cde12f4b6787592d9e25744bd863b048e1914125837c92bb19043198247048a25724bdc6410c66091c12289b912bb1b648a2466f88f619bc5218f2d0c66191439b8157048e09144ae89af1027204c7bd92b3053a458a4aec6330c8a1cdc0ab89d7139519be4ae866e92e703fc19e495d898e0f9c23f847b08ca18cc3228737147a105c4b9895d12f6190431986d926b525ce51c893b1f0625cc5608a55025617fc1b394fe947b1914319847b0e6e28f24aecf1112b928f623f895508f627c47ca8a3d12f6275a7cac951046a24824ebc247048a275a4bdcf27046a25ea4f8c247048a28e47c189c113af093c40941bd8a2e) (ReplayFast.packedGroup 6 0x244443484e2932b34846918d19175e17863628fd884f3128cb5782e7067a0a241b9827b12b607bc231847d08ca036406980bf0686263c9fa85e30bc209e40c289a503d2265468d8d211a4634645d7851d0c261d8c2fd86c52b1a14dc2a6888b12721fac0918200932b08a45d88bb3177626545dc49a598aa315c6268c4f132b17ec36288fb0eed17860cd94da84f317844ca8b8d04f2312a4cac227045a2eba13dc4a305ce0cf413d93f486e7128c224837106e6256c54e498f89460b9c19e82890ed2122c4c7895b03de53824c7c48b0ed2128c173844d28422a721e7c483079d260e1ff885a90eb0d2443a49818f3a4502088c111000d25de14d8f6a877f010c1df496b846a1bb2492c5ab1a0519f624c89248bf3119c33e41fb8bf207ea328c5fd0ca123b609b88ec92c307b481a43db88a20f6a414c34b1051113e1a5844e92b308cc86c4941893a26fa1afc48706bd095e32e825686ff114c1bf432f892e0cba496c2971f590bd63b182f492431224ad9487589264052424c485144d1eee11896528ecf08ccac946f988ce21222dbc3f9269916161fc8f8088c30044a13444f88ee3efa219c2310ecd0f0632f85848723010c1c8437f88c226021bcc5ef1a5d0cd61ff97068653124c2d985b70a920cd444a84331e2d0c7e54988b884370dc40c294aa819b281414d821b019a28141e08f6b048e0924223847d135e256450682371429086e0668a05049209140de84f1043629da14dc48b13ae0a6a10dc35104350a6e124824b00f21bca0dec47d05360f02066ca050492092c0de847d2df21ae4003831f019a1bca190c44f236e0c84968431f88fa0924122831101b611f4b7c86b90492091418880bf15ae3f644be41bd865228141248245037a5be418a936b08ca122c24480bf14860c7c4968a70863f290c05f897d0df2124c1a6896b07ce0c7c4e38f651ded0c7e0f380bf048e09143b183b70fc21fac488938306f20dfc428831f241d1be64be8921143d06f61948a050d7229dc37c80cd03791be635c80070492092c0de86f38ed2561a0dec245049213c41e0897d08ca120c52181bd09260d441a68acd0bfe1bcca9486f9128106f6122824909e225f450d8a1f142a0d644a986f3136a243c50587ad0f76106c0de4329865221d453b492d92c224862ff94d9076d21d65028aab0ed2213e23e83c0865328141948249048a13c44be824508d6213c43a84952daa218443385a11142248456085f30c1a1872490c249048a122c18880bf12d521d63fa82490496091443a876909165be418889950d7202fc2fe80072e0242ba43ac46b048a1fd44d285a110c23d64259484f90ea19bc2058920865328141948245049213c44be43298cde190431d824704920ca442784a30de20cfa427c92d07ea19043198249048a213c05f83150622122c36b484f909e25ae00880190046007c85788c30be62a22496c84f0492091452c89bb09163d942108311149a27a4496432988d6091412487f50cde091c3b785a107821fbc430844709060cf452180e10de61be44b5884f065125ae3fa8247049625ac7b294ab130627040b2969292d70f9cb6a89e08df3271452b841b048e091405389c48de711ac7b0466f86b22b42278c48909e10f0632086331ecd0ca64c796ad14a9086e55e823712ed01e603c829b0f250336337848f088e0a6c320863b12d61fd425286f3141e079c48d89f108d612cc43080cd144648cc7f38247243a1294247832921021e8410d91f107822972066c1f3091e111c124824502ae0c4405f86f90199283e14d8a7713e225f43fa829b0c8218cc32286052b22055c36d922b0f12409cae7842692d7190431d82470de225ac1a08a0f12fa04249e74a0f923619bc4b584a313e22a542478447049209144618835017e0c4450249f190ea28d24b5c6410c761bc41238019003e04145118947919a2a3a496c0bf1185246e14d8a7690eb0f9c0de46f986a225dc4618a8a819b230c5074079923648e412392290c8218ec06687f50de601e493440cd853619bc48d9239128e06f41f382472452111c43a848f0c8218ec1248019048a007c06686f502ae041493483110df20c8c50780bf141a230e2fe90ae819b0a6c337891b2472251c0de83e7048e48a406688750c760064011864509461d2c21381a324de22c48fa83c51186292a48dc0cd10ea0a6c49687f5123524b649686410c761bd44f8897712b225ac1a889a98dd64c22066c66f139626a433780cd1e021fd4320863b0de64c2432284a50e964c3412392b7048a4a440509167005e2afc900821b15453c0643a829b0f9126a614d866f019a21d44d487f50f912a8e123844f144526a653b8a2306a22b42066c1af0c8218ec12382452452486c91c894701420b5c89d8059005e01fc1ae87b324d20334282924e928f190431d8633138a1aac92f87010de249a239dc2471e321cec95b829f25f91cee14c82b1259119be14b8447053619043198645137219bc30295910db61e24813873b040e10b2337c2970eb219bc4a38247048a262e05182b6929b08dc563494793720a5c14d863b0c66091c12286ab08564854252891a922f245c496cf77125919be4dc8297053618ec31986ab13161fd4252894708562534337498b848a091c31d82970c661aac90a898b13720a6c4d48415123729dc48d897c9353))) (q (ReplayFast.packedGroup 6 0x588c25c491b89ce5a9a46dc72911b5245e21885b6909f1d341e148498cba229c2c64839ac4e1b3c48688870a71201e4978a672c4a258a3fac46d2da91f2620596b08f3f17ec3628a9e8efb028c0ed475b8146077a3acc6c512a51d3e26684d30e4617dca2b85728e7717dc39d474b8e4617dc2b1473b899a134c26887630e4617369ac85cc8b3f18542cf456b88f651e22b4c5690b6a15aa39bc40b0386249c3ae41018202089239ac71b0ec11b36a02873319d91a0e1ac84b6854f4c7c8be82a7259119be1ff895e8cbb134426988388cab122406d93ae8c9b0fd41fc83ef1679191e2368f33204119161be95010179190609d837c8c7711a4b894019807a0062319c60d19a516660c5969f03b203dc07d814c823307ac08c85e88a330d5c50e450f8912082222ac0ff06810046008898e868700441a140138022004a049c01101250eee0088ab48707004432a437d8022193215dc01105750c6e0088848853700444db4277802226b20cdc0110335092600889928203004408042478022201a122c01112dd0536008814c82af00443664111802225a2059c01112b5029e008831a804f004432340238022009a00fc22f2e61006622a865d2aa90046008897b004500460118297048a091c059827702ae029c21692150536055c05380b30022092400c801f122e044425289c88537055c05380b300460a5c21541579372008a059c247004609144d18023052e1d640118247048a02cc0ab898a816729dc053c023052e18ec059847d145e029c25d89288497080c1028447037b173c11041578cde008a083c2af22b10336151914a814f041c05982f3019a029a083c0a7004603341a98a76814f008c1238245218a1cec28c92f280f31e5498240238046029c03c878d1396091c12281072d9904463cf875a820f145c3198641004625dc03c86d9020e143c98241078c661904011897700f21b64053863b048e191412280cd020e055c4e884a30e96143c05492a7259a4604341873480f301e479c40a792ee02ca011c023037a02ca011c97d14ee092c1c180a706fa11ac08884b510c21f8c14d8011004616640ac91b91e4a58041dd459982223f943b4873682231da412280cd0222166439bc48700f24ec22ccc92b019a11ac259883510c21f8c1dd437d94ee092c1c180a70f1e091491c921b019a0bec17e8fd91582250c2f98f2a814f29dc1be83830496272c1238245014e25f456383e708d612cc43388a10be621b430f860b13310df61c1824b139618ec1238645048a029c20d8a770b321d3c05c873706fa295452b8a5308d617cc4cf96428b335a6c03c859912f91cde3a18ab68b3309143c78ad72472486c06682fb05fa3f621e1c74301710e0e1c1891b0786213c05943c394ee0e0e4a6897c8497092c0598a771eb21fd451c424b9396092c53b829b05e6123c31d8633048e0044011864512524dbc23e84bf082e522439b80cd0e963e8c83c877d207641f41c183c31455092e255897d04961f2448b82370b31092e247829b05e6033456b8fe912fa0bcc31d86330c8a092c12280cd0b4248447f28861140212dc7a78a42933f0d5c066493b84e24b3a3cfc79f133e1d6cb5a822d12752696567941c93231b1c4b243298dd603b419487ba92cb17c49bc48f9845a50d246fc5af2689234e05f94b68f3f5ad4b8f475b93225ad453543bb87762a1214ed2c725360a748bd46af87fe2042352c5f1153d193e25386f2809f013c025857a8aab48e489d82a32451150612f89e68677091401382ed12625564148427d822601743cb425380ba02ac3cf40b9a46e26bc4d291390aaa491412988d3298a02e413e425384a6489c4d788f924ba1554922951524ce1a4c32780a90d5e150419d86f48a8323e492e92570a06493433c864f0aaa49144d29139006226bc804900b234255d43da87b328be4f94a2385410a7a1764a1e88df0bea153cadd958c8c9f495c4d788f924ba1554922864f0e061a9433c85032499094e129827da49a140c92b4253934a44e402c8555248a00c44d7951111f249744d291390aaa491401884eb0a362594054926f04a649ac3ad923d04fa0ef42ac85610b0247040eb85b0935f23e492e9237057a44e44d2c51524ad26561b8966c927318f436d48f98a26495a2aac50b24ad138e2f8872511f221aa232c48d20f50f3e10f821d0b9e29ea1b9c00f001606a21a1c1ef12b6113204cc4a32d5e0b9c19e828904f60d0c9fa83cf0bc6026442a969f04f3342c5de8d491a862c5c22f889112d5026617385e309c6316404c84a32d5e0b9c19e828906e609ec13c844d08c611941a193f5079e263c2f18d4f1a16125439283ff12662ef2271c4a32d5e0b9c19e828906e609ec13c844d08c611f42f18d248133128cb5782e7067a0a241b9827b04f21134231847d06860b9c2f184a3067a0a2408796af03ca13f4a6d85db032a02f404c802684f3128cb5782e7067a0a241b9827b12b607bc231847d08ca036406980bf06864fd41e7898f0bc609e42718555033608943038d4f12722ec45dc845b176d24e67ec85e1927235322aacc5518ae2e342f08c4c89c726542718d2d1a122eec24a83ff1185138e4ca84950512138c2aa89398d8a34ba2aacd2b1772341c2fd952b1e7a34f4589813f0aaa061449c44e3932a138c7ec8bb889c73f645d88bab1e1a) (q (ReplayFast.packedGroup 6 0x1a629a80688adf0344122456587fe29122b1c045157101c60388ab88a97182c4594071959201c44d585f12d46297c30a84fd144a125c21e8a790e9e0fd4559961511aa281c52283490e4a2042038c5f10ec607a430680710a961cec53c89490aba2aca2a5c4d309a207a4306822f2a71151e3058a9a887b2b2426684d30c2a128434b82e30442422455280e11566065c1be843d2e72249c4474539ac4e0d24adc45358c162a92299c557032e0504a6544438bde133426884432b5e14d2221c4cd09a6221444e886e80e318342f88070887b133c268860b0a8d0e3626784d11312152a022c04512fd058e44186c0808b01141c6855d029258949fe82072d02112422380d701a210dc0b1843d152217bc561443d8be217ec5434163817e133426984d102c62b0c54389a113e61d8c0f486110d9e214c440853882c702fc26984d10c1210f40f481630ec601c442988811255058e3048a730462058c52d844309d204340ec44e9830a063c1be444387ce01a221ec443134d10de7b887a7049208721c6c045071a10dc21e8ac9156658f409184cd09a6159444f8887279e02fc2668aa5286e2a5a21ec807155217d45434437886e17ac2d985bb2cf24e2c21e8ac2886f2b6421b8123099a134c55985651132229422181470a6613a451d4533828e04ec0a28123099e29040b2865d079f1e9c1e7443789a6133c21b8aa9155a267453f86090886080c125848902ca27bc2c693db2c4d10de2998ac3150e26842b180d701a215bc21b8a6c8ac713342699657040628ec244872d13e6158ca2a88e28adf133426880bf01ae034406d824913e62b6c3678a170a723bfcb3e453395b2182426984cf0886595c10184890a66229c2c68165049613a44c64533899a134c44d89070ac61cb4518962713b1110e05f80db152e281c26684d1107110de124895a871b011426684d3099e07a4308856f1092201c2fb8685126a257c548838d2e7202fc21b858d114e220ca1b8aa0886f05f47a18a5a871b133426984d10246051c2b282bb147e227c45184370886221c42187290d3214cc180838c92bf212440384cd09a64f3cb1e804d024619042b2895f113124d62fb80451092201c2b781af099a13445568935279e58f402680bf0c82257c440853492bf18440f484d3099e134445288530e961632342c56f0d0a2ab4ac889ee8d0b2124403856f0c2207a426684d3099e1a149e7963d009a048c320856505761d2cacd88988d0b133426989ff1296036c7a1810f2e72296c070812325861a142b245f7808a21242fb88078bda17bc53f45f7808a21242b78611035e17dc44c88b9100e257c5394807899a134cb1e81230aca201c4afc2310c3917de424856f0c2207a426684d3099e134445288530b1a17dc4af8a63152208c40268ff08bef133426793cf0bed257e26684cf12be58f42fbc5f714e5257e05f81230c821d2c026869915591d2e26684cf0e9521262b7861103d2133426984cf09a22b0c5548a87279e58f402685f50c82048c2b28899114a214c2c6874b9fe2428c10780731ef915be30881e9099a134c26887630ade4e2cb2b879d0bd602fc429858b10922204482873f02ca05f43a5892b00e227cc4b18a869257133426889e312c6298a038c76300e11d2e1568a4f2c4e277a2b7c76f0ec618440f484d309a210f4b3c856f10a6212444c817d0e963d0c528443d955210f451d47a781f603dc011465d89a62674479898c8bef08c42e6cff11fea13fc7fe456f83d21d8c2f880710add058e26984cf02c515be533843d145913a62fb865c887b1d8c26684d309a217dc39685cc8577133426984d10bda24aa022c045129106de0d884a50c06087411181950bb60df432283ba836303ecb4c407189a613440f482312a710116022897e80d3134c268861d00e222e421b843510a50116274816d159218240d8804514f206dc55989ab02e2059456c8a5f00d2533a0dbc23909a613443b185f112be54e2034c48d2c7a091c0398069036d06f62f8897110d501c626984d110b610f421f9538808b11fc0b68165008a12e4301895b133901160b68609099a1344022899d132e180c2f793d7017e15bc30c404582ca05b4022817129a201c415d8ab2808b11fc0a98045133a082425081bc8adf266c29a407182ca005c039807100d206dc0af87a714a106de26684cf0ade06dc4b4456f899a133c8b8856f22e925a6920856f249113a6564897f099e134c304858d115222f42748a97279e02fcb55963d091a181426784d30c12163445388830b02133426885ef0a721ae43c49495284a42ac853884892c71b3c29c44e98c1218642f785f115210eee08894fa85c711fc25083ba809b123430282e30416013427984e90cd211924afc4cd099e3fe47f984ff1fd9256e25081bd29ad249e44d962283632b2449384cd09a6133c30485ed0c3222e445d88a5113616340d88564924f25fc4938ad91592182452388bb11361d2a4a6c2710799249e26684d30c0a123456486090bda249c44d944c925f04c44974699899a134c26886988b17134c267858a8d3317d429a86990ac91d2e26684d30e95250e9c58948926b29fc2ae89349093134c2678848925f1ca42b4416382fa3c3c0b1858c8cbb133426995490e5a515a2c5c65d0b1524aeaaf856492530d4423686eb120524561198914924f) (ReplayFast.packedGroup 6 0x21ecb518a77885212fa112c85520620892517c44b27451bd651786f480f713e403d42bf862e19ac36b42ab83322652152d25124420a94916429fa56e4bf414f9290854f0a9c15f916f05564afa539c25b282d29c6173847d2bba4f4a536d3830ee230943628c4094d718aca994a6783de5042531c2591ef24e8a52fd3ed293a168a4cdc5f10bde2da2491c49f08fa526c33a899b27864f049f189229337127c17393992936005c4cd466b862e19ac1884a5d997e33846718c951992182c4a140d58046035405e4a5b8be217bc6f44779a78e1de252cc8431189295e3ee90ec863f0c7c9b449258c02249212bc2f324360c4412b8f4b248d2956a60943894a7124465045bd8b7a291a528c4091a2d293e2498df0949b3ac40968b6a949717cc30f8a459176241c5074a438be217cc60a4a419d1e388ca5a8c16947f391476f94b51885193e173864e9477109c326923e9473126c8014a35884e19348024a3188d61d6a517c2eb062d28ae305956e865b0cb49104a278c5a1192326ca2b0c9a289a516cc8510d632ba515c64d08160ffc59d4a27969610147054a25a96638843918e1a944724c418b4a1f88120d3425b4a1d86ea18dc1494a1b86d60f9215fc2bf054d10d621a8b0c8acf1c8c2b3439580860e5250bc19d048a24c405e4a1594162d4c1f48b48941f388cb378ea0941b11b47224101894e0402505c3f307fa38524f8c9f11c6522762e980bc8aaf00742ab91b48123108412c80912d0503760c8889c81ab035406e49e78bda279a503c467130528161b886f293ff17c42f78ec293e71e4c46549f19cbe3b1449c8ece93df17b42f78cb493d316b47ef49e78bde3ac24f1c72d1969191e1f4872d0c8d27861fb957c93bf17c430586eb0c325c649d6489d830e008a2dfc5ef0e461b14a24890b121a243c44e8887114218642df85bd0a6e592c6cd49d9917a100c35191ea812716b401180932ced275e305963293a3182c55d488d911a58ca4e5c311062a197c88c48f38b7a23ca4aec6eb16e124e61f6895c8c5f16b49a4416382c61fa2083c10724fd0ebe22595a1075d0e6612c93a3062a1dec7bc40b1873202c4232862f127127260d991de938f007408b95ac8a5f5a142978464938b102c7ab89588237046c19e49c1824633fa4dfc4b708162c8a4ddc5ed0bde3aaa06ec0dd004526e6235846717e526de3648536936b20a473f49af8e5204c46cd49ad8dd652c24d5c3f3215d269e2f985ef1839268e46288692b09268636a86d3004d267e209825906d63c4c225903f20a20ba40a08022933b128cb1c499ba7860dd24ccc49f132f1e2c9f5499388e207fa4c8c1230c45263e71d872d1da52636244958e8f471e8c42c498b8fc64dca4c3d21f259648ea15fc2bf27e525fe23b880692fb1b143638d9690eb1b2443a497b892239924bbc76b2841225e090802290af125466c427d912e215a022c04504f9094e022825280a301140284629808a18a2361c0450d85002602280088f4b01143d24797808a1e5a42cc04510b1215e0228856918f011446347a3808a1e8a3cdc0450f3525c624f847d05ce53c438c496f88f64d524b4c4931bf906a67d993950351258ea2180b892bf182c5b6495b88ee26424a4c41d1df5250e239845a926f182c763493587e63d32495c5b124591abe39286ae924f11241f1491dacce0a3403a94d08a5714ac96f48e3893a105cae9489f8c261bac07693b7281255ba442c131154d2206241825906d6261a437c5b124b1212617395570bc61b8c070956e8e9f102cb83411b82361d3a41cc40b10b520462f885cc900f4df49ee8a468eb70d44249942e8e9f01d40d4432986a20ca22c5c7e3120e162a3a5c49b01da5a52318c8b9102517369f896268b17011423c85ff215207fc78681130066559a29ac2652412013a269c5ff0fc2241457b895289a352ec90844cf927a21ca022cac90a6a0112266d42d2b990e3631888c4808b0e340228ac90be6079c26684d3099e13442e6953889ff16bc3ad4457890254f21c6c045159208dc53c874b008a2b2411a85f303ce133426784a112925a6c55c8457071a1d3452f874309fe162a1c6cac90e961284022823512925a6c55284570be65a7c40680e1144a2b4c375838c8e970114564822b1355115e22b8ac889ff43dc86084ff21bd1cee09195e08d3310449ff468588d608a40be8611101d198677f962c8cbb04ac202939e844b185412282248bef119cae6458d8d1215be35585638cc2197c23245478092525222bc6090a8d10de10396810892111c06b80d1086d110e0a387af2cae0df40c8808b03b5092e125969d028a04ec3d3443d8c2a154c30181eb043e088c546824508ae546215dc4892ae5092e0c6969b2d3a092c228844701f612e4b2f837c80e318543d3821f0ade2a32034c9370c39011656480450bde2a5a022c04512fe01c456c856312fe134c26880690576004c4d581e90c1a54e426684cf0b99004e30a869709424f3cb1e801304410aee15d8949045e10f44d542bbac7a048c9e784cd10f615744d58ab303d2183415d858d0c8101a62b1897f00d229e41188239091a17dc48e8997040e110c4ce45f7a79e0344b55963d0c2a09144a4821f01f619022c6c04d03221d2c7e9406980d229e22b2c6050aa61ccc0aa938e80d325fc2b2860500d2102c4a145658aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294a565c2e70bc5274e25189d2950f1c64173849f089a11f4543486d846e21b2496c31d12590bd61ff82f4926711ac499461b8bda186a407c495101d27f624889fc95930fe4ab84ac7845e2b7a336c4950cd90e0e241838286c71c0c1b149ed846227b2561c493092a31d2560c493092a320a55fc4911cd92af63068aa18be22a8255cc5f108da216a55bccc5003e397255ac5ef10712ab623488388e6f183439b4aa588da11ac6114aa188da20e254fc46b1071293e2498dea946317cc39bc46b10b50e061f98aa484db121c0ab8784817723d459540b7816e09b4550838101762ce439b8c8294471b14ace4737892a296c306861f118a21a431f88b926ea50d445d89071bd6374c6e48e0906d6204481087f51aba1c6c1f38407138633f2345c3591e090e061c0848d15421cdc24a826d016e37ac59c8ab30bde188400f846908ce22f46e98d5d1b921f743d4868a942b17cc2f78bda870302dc1368aa10e6e12541c0473784da02ec641468b86d6036c4f9820b0e36048c1d083a70d161cda506c3b712a6031c06186bf0d961e8a429c60b199106d62359367036a5b52136c853016e2a7c249826d0bde17cc2f889e71d863094559856508ce38ba33bc44b0e36048c39b426d953e214c05d80b704d9137e55b8ce284db137c3dd80ed04da3b3226fc26d19c100f623784050e5204c4497875d0ec20e3c0e49659007a137c33b95a2932b4dd49db8e8490a7214c2f78b6a90a72d7c05d8b090f7603b45b8436989260da23e8c3510d4b1b14352474588d21d6a26cc2e905d61362388ce4d2c4e35ca065c7c1019500263e8800884fb09f43a2438196720e045f446478bde17b45b142e586922c9a136c3510e9d067e47a8d90817728c455080b7017637ac2498b6b033e2adc753419f8c16067c136861f0be23b0a136c8c510d22aac6cf419f8c16124c0cf861f117623144348a8d0c7e3b0c6978e2f02a209642d08c24833f5b6cb0a9678817728c455080b7033e0b9405d8df10c1638244088d5c8177124c13680ba8aa311a4816436986921b3c35242e5816e2a84518819f0bde58540a896a3236202ec17296b90c7e370c3de8dc685cb2cdc5988b2d0c8e2cba05dd6a302a217bc05d89f10bde182c30f8a15118a21a431f8a0d0965067e0cf82e5157217bc305861f1176241c1b48be72c4e2efa1b4c5ef0c16187c18cc8bb0fc62ad2172d6c509262acc556419f86322ce40cf8a4f156e37ba0cfcbe90bde182c30f88c510d222ec48387e311721474179858103ce11ac9b396fb12b227940918125018638243b1959d20421ef442986bf0e221544172836910a246c46e4819f10aa265407d8a2286330c642498381156e310a1c0c46b15650c665b884930bde182c30f8b8b15e222ec462846d0fc6241c434942f26ce5becace902109660d3409180bf0d721c6c1c08b1706322d2255ccd531bde0e7c5ee4ab788da2ace20596d8951b0d347824a31951a28c2555c493156528c655080b7146237ac6128aab08d617cc305875b1d812ad647a8d5c95670d249c44aad96562c2c5784a31954202dc5188df115572aac5b84a31954202dc2f7860b0c3e1e4c5188b3917d222ec3f18f0712b237244588df8946317bc3058a3109261d3c205835110b611ac6204a3195e228c45c44aab89261d3c20583510c42309c462846b1e5d2aa623495cc954b11aca484aa38dd60462511c90712a61ae42d080b30906097c5114aa19bc22a7e37b8793016e49a454ece850dd63a7a08cc6c9023102ee30a8b8b01760544b518a150a722d4c5a48b7916561cb41b3848901b658ecaeb4a9ba8065522516c469159502de05b823104722c2405b8239145a5a8c54681510c9a109c3c7826d153a2a6a136c6150177154c13680bb01f604241dd4a9d8dc24ca4392872316812a6e3708b4716ee1ca43ca9328951b2a6c0384a2d816e285e11c8903846e2bc229cc46d0a7115a62b993dd13ad14ce23b834b120510f605993a284db180c30a843d01ae2a320a8c6150a66054406b80d10f4e091410f41518c2a14cc0a883cf048a1e9c13640b7816e5a8c5af822f196114c62df8ca6816f02dc5af822f046a32c454d8c16816f2d7c05b8e7d2d8208bc11a8a170656325c6578ca507f2182c30c88b31176318444d89070912036cb0a8a2d0406329c09187230ad2512429886b9203a10ac8c94a17ad823a1460b8ea10c16186445988bb1b22241c46e80db141e174c2999085079e1e9c50b4151890a054410140b796be08bc11a80b7196104661a58706816f305c038c6150ed258a430293cf2d5602dc08c8070953718540f5878f293e181424693cf2c7a5aac0388141292604642ab80b7144d2a5e6df86c51b81227676082c71d8509b61118453113a2a32025c26d0096011c1054a95ab4a07fa377c02d0ddd16a62d494cc9317241c4c54225acce0892549c0e102ca084a2d1c7512a4a0f542d1498bab7e262a112c855216e08924e4c47d2a8126c64e4920286430c844d844f789ee1aaa548c93106212a3e24e8976951711f478a4a89885e085a50ecb711d9e397c2f8801e8eff003c12d8a1c8da71dfc36991b487172a245838c9319a21014098872907152a2643594490e46322a543c39106212a1632f94d489ef13dc34485a294ff116409089308deb52b437a4a7b9a9e20045de4a798942) (ReplayFast.packedGroup 6 0x2cf4117860d18862f5462086c910e622e445f88bd27ce23ac3ee870b177a09fc20b81c708b20bb4177952f025e52ac3a38bfb0342066419d41c784fe127c2f1833f01c230ac3718a2a825f10142c084592a5e52ac0b2859d0b36070c0e3930f25724b5c09783bc855b08bc30685ef016e2cf4173847d093e310c00880e101fa21cc615834311721bcc4bb93e706e228ac13186e320950016117860d1a7a02dc2f78b37000a007c30e88bb0fc6246a002c22f0c1a17bc5a087690902187445d88bd0fc61ea447a8dcf1b7e0dac20882ad0ad607c4b7080050342585a156c41106d6120417682ef055a1f0c4e981a103321d1c19dc46100450ab6208836b093e33d420686a30ebe1d8439f871b283e0ab47bc94190512066419d4b41845e18342f7861d11761f8c5ee4b37845e183405b849f0bde11f41738b3716821da430e8dc71cff4ffc36acfb30bae1ae436a80071e8a3d4405980fd19c92d0605b8b370bde2d0272ec01f1c252cde173847d045e127c2f786991cba004407080fd06861bcc4bb837104c60a2c19f86e31cfe38cc59b93689cff18344134e5d845e18342f7861d11761f8c4f28e449c1708bc6f7c60d10e5373e4f288f51ae1371e45c88bb26ea1f8ca1a8dc393ca38526cdc0bf150d34f63b780b70f16565c9aa847b192e1dbc36e92650d8a1b3c46794c317a1256e375834b12b52cb6902886a95375c6430c49f188ea03244c4c6c906611eae064851d0e4a5872198cd53104258b213ec497066102de3d5827d016e2dac11a822f184a32fc00981510c2a5a8c7618e2f05c6395c49c8eb0866309c419847ab84fa02dc3d58b39046a08bc5f48c830026054430a96a31c1237241718dd3127237e22add5f70ab651223d5c0b70f5627c44c4869701c22e2430a82e316f2004c5c5815116e22d243758a9b145520b61a582e109361474375882c8a672cac4ae8532931327c45c48b0916e218342f780ed13122cb24f8c0b70f5634f434b80e10c2a0b8cb5180130bde05444f8860b1b2e1bac4c4956e9b2f3bc476e89d11c8534f613e822f0f5602dc69e8ce10f56564463886c9279e02fc6a988ef154633226a9c5ef11422174b1f4d3d845e33846718d2b18e214cc3758cc89a57338c670847f2c2a16fc6694d21ac7a1da423f81eb093a15ac5338eea8f5709f405b8d2b1a7a2e245b886eb0c161a5c070956f0f5622fc6904d3d99da34ae11a822f174a1a5c0708c2b1882182c375956f0f5622fc6158d238c1634862f786189a371e2ca874d078a963322681cc431856152c5ea4ced961233161158af0992f08bc11a8ba498471b249ae4c1d8d9e3bc25f9c60b1b452f7647a8dc097b7004c6704bb391ea032488d4bb188fe036c27895d92e7121f62f98c2490b321f442c4b2f8c1625fa13ec27d1bd609f475485811d821bdc375817e93bf0d3c4ef4ab781da3aa215ecce32c4e31c213ec0b7165e09f415e8ab708fe2ec43c59530976331fc6408c770b7e2b3463c961518b52cee3058aff912221ca569c8530c3d2ade13e80b7165e1a6c05b8b2f08fe2ec415e827d0c4222ec4838ab7160a2c1c2df82c715fe585457a4ab78bde188445c93750f162adc37b8ad324d12cde45c93e714552cbe15e827d016e188445d878b166e1a5ca98950f01c211ec59d8b2e97630af413e80b72d4612743c593eb166d2ebe70496271ab90af605b827d175e09f415e80b6943b35dc00f8b1e857b18342f7861f11724dd49db820d0f16287424e93eb05792ebe306820d0bde187c45d89071c122ce456b886b0e4d28e651c8b089757338c64a953519c12e36188825b00452d2e671886b19292d065c5801f1cdd2cf6603801f15e12cee48387e31676310cb138bd4967723d47838d70938b241c7048be92c4e59bc6ae898b1b910af62f782bd13892cde31088bb1663241c5d28ce30eb23382196d19d065a495256cd71b021d2af65939627170d098e05989a1062e0c54175893104c6009a51ccba51e0e325248dcc0711ea360a393d1171b9114be61593b717490c9663888f517490af66648c2b003e3c1c72f88711c6509f605b891b138a09f4703862111724dd456c427d8c4222f43d486f70bde16040bf8abd076a127488b81b907ce105c15e8df1144233f46e486e50dce1a8c3af87610e4e1c3c13e42bd94721bac46683251a6e14bc3518513245d05fe92a92330a2a140c2858513226e492c921925b00b619e401882bd02fd246e05b84a10c2a004c34b822101c203dc0b281b9048a0f9c59780290dee188445c88bd27ce1f740e381c302462cc448d8b371dba04b4620491b8c02246a59bcb371d8a04b46154b378dd62fa40968df8966349549198a2b0a06144c925925b0cf20af4a2f4b2f8bde2cbc45c861f0c162dc2597d3e716e2182c5c48b2daade1bac59c49c5938a2dc445c8adf8c1621ca51cc6eb1472332256ccce1276e3b3255ecad315ad2ade55b8abd276e338256bcdd3003e320a569c6eb1992007c72f4abd98fe007c6e749c5a6ea2ce45b893b71611267e7618abd197d035649880d48eff002c3bf46cd8912267a342c23313890ca611883288cbb1264342461b890e1b322d1c6090c3514be2d1902e874711c432e439587460e52023c0470a5d2b462419612959b182cb99474f84721d3a2b5c49d0ad51a0e2048682907708bc41d4a53892a)) (q (ReplayFast.packedGroup 6 0x331a002c8c510d222ec441816701e200dc00c8005034202da177ce6d06ae317a105c48905ce036c33541a184721e4c52981a10c7e32520d0ca5304720684b1488cb0d7233243f480bf04160e9c0e48ce12e5631c20e4c2e709e10686529823909bd03c60d0823901e218820d0c0f1000a17bcb48861881e3059c0d088bb120e17bc511883d006e006405b81c92b2203c463841c982d203c463741a1806e33820b4c4a303d6122417380db09e24ebc12b824d00860efc35c80f901fa4e541b28371004620141c54167800a00dc6584153aa061b6c177833e8287054c0a180cb81f203f401140378bde1834117861d00320684117860d11724dd4a1a8e6d118a21a445e87a91176241c44181f3000a17bc1ad936514461bec3dd816902ce07246c089db08161d3c1ca8a1d0bde03943f495f7006e1e5c06543958d721c0c39a8464839322ec483822f0c1a22e49ba94351cda17bc51188c510d222f43ee8883016e122417380db09e24ebc1ca86050416048c0e490c913e5072635c822f092a18fc2f787bb0c1a4dd4a1a8683145208bc2f78e0d0fd257dc072803703910e5611784950c7e397434193a31a290d6e0d08005045e183445c9375286a393a192c0fd04db0a041a041c98c9a070c0e4816902ce1e5ca3541a19c1602dc00c822f0c1a068424a88b926ea085c0708257094607ac0028325091a09b405b8019045e22e40d0860d092a4dd410b80e104ae231443485ef06b50c96117860d092a22e49ba821701c2095c2f78324834300640d08005045e183443980b7091a128c0f59591072a09b61b593e30f261814b1483d904d90e5605b88bf11d6564445e87a90f263a7c7118d912c52232c20286c90e36199c3b0870b00961a74692827f2d99068600c8005016e382c45d890703410d6e11784950c7e18345568d70864b20e455082a988d2370212bc4a303d6122417380db0caa25dc0dac66b19c9068625181eb1d42283cb138d9105ce058e38a839509e1026637d8bc280570a2c131401980320014015809881e30d5c3a7409981320aa45d24099865622ec3f18324807b2f0437d8bf68057006400281a08033001405b802b007a0b9c1958793146a120c04c87e316621cc445890bb248e006421596a5247d00661bb82e7052e09649d1921b017e00640fd8ba481330cac43088bb10e65a446508575174900f630682e706560c743c98a351c1622e445d88c526ea220c4349435007a22c404c8e6d1c9e1a0c68b409989060ddc91c82f30bde0a5c12c93a3062602fc35c82570fd21ffc40187cb10660d6c9b287bb0a6e05a428f80f0807b22e445d9375120e50d47368c070eb239ba015c0b705ce0014195901f09461e4c015900f272a045c5658a5d01f203f424586f306e202cc5c6402b89460b9c18e8793201e48e401e848b00221bcc4bb80f901fa0dc413180b3004619cc1458311230a0104914802b227500f680f900f272a18342f78163247e00f404c80e10c3a1eec52241638c1a0f9c2168acb01c237bc45c816326ea2a220d0c60d065617bc30e88b9117623149ba87e310d2067c9b281b517aa102c0d0419f833e305a156c8f51b2225646d641a191ea135c60b41639176231448388692daa283a08bc42d247e190c01ec4010e79001605b849f000a574c01e82ad279e02fc08b96ef0d7217bc664860b02c5045e01e80b7000a0a240d082ad07ca4f3c05f963d2d56127c23f81eb02be045c9f186050ed207ac2f785570c0e2f6c30c88bb110633243f486c918e10f969e7849f2ba61594214804707c9068605b8289093e574c1f393eb11c6445c3c5963d279e048c05f81a11a423bac17786050ed207ac2f785570c0e118430c88bb117a20f444187a90a0e1fa435c86c908ca311438d96608a0f32246608c4f2cd63192230cc9118da3154667846f049e58cc3948a59071d06860d080b6807b02dc0028289093e574c01e82ad279e02fc230841d2dde1ae4117860d0bde007c30e8e6d117622fc44188eb0fd2360c3858d0e88c34f3c05f849f2ba610a402383e5045e18342f7801f0c3a39b445d88831136360c36487e90a6e383472c85c5135d0f9624f95d3038e593c04680fd06820cf4b9b836385de1bc219dc8eb0e150ab605b899900090a2624f817fa7d656443c5403d867608bc30680b7093e0014ae983e708fe12ac4719117055a52ec0d082891a424f3c05f96ab2c7a528c117860d0bde02dc30e88bb117e220c475803d1ae2390c36487e90e16340201ed63d024608bc2f7860d0c3a22f43ee81c302d21ea445d889b110620f49e780bf0b0205fc1b189af007a17144db43638bde08bc306861d117e23ac45d88831dba1b243f4870b1a6105fe11785ef0c1a187445e87a91176226c4418459279e02fc6d68729135e1d743b085c50e7e0f9419c853702fe1bf46df42898bde1b74370861d117622fc45e889b11d61ea41448e411ade233c684835524610a2614484610e5224bc90c92350ec20d8c93044619db634fc1dec6c90e150a266de8cf32cc636aa0d0c49f038e0a240d080fd067a0d0422c82ef07ca1d1c378433b816e127c002850727d50ab688b88e305ce2ec20e3c47f1d5a524c1be4199917222ec9ba87e3286a246a002cd3d016e00145d28235025e127c23e82e719c61da473f8a38825f1d4c19240059a7a02dc2f78005055a) (q (ReplayFast.packedGroup 6 0xf4c28d42f18942036c46e97390b9e574c84494e504410a56b138dfa83534f3cb1e8d2101a20bc41858277144d066607f880482ff12740bf40e799c21ac4703407d816e06640f687370c1201f460b8e9f046a25ac26788bb1b22209c4838e230eb23a843b480e7094e03fc56d82e7275206a2073cde10dee2a74558407d8c1208342f780b7094201f411a8c410c3222e445f93e7108a23ac14a8c0702e2039c07f8adb05820dcc7a48bd501be1b2408780a50e15039e615851d18822fa437b8aa30dd62f54ab7854508fa039c27684bf07ce301c3a687430ada4c1c9cb83cc852b30ac25081ed052a24bc5f4429595461bac5ea847d097e105c2b68bbc80fb02dc393807d109e301a03ec7270bde182430e88bd0fba22ec3f180b7052a03fc56d82c102ca0dcc7a48dcf01be4ffc08783e700f90a562f786090c3a22e442288bb0fc61d740f386f712360a54480491b909e374a14ac51d0bde182430e88b927ce0a52480c84f1cbd1d762508e6d188205c44f288f51c8636fc23d936f058212fc6a68e0707ce1d72393c5ef0c12187445f88eb11761f8c45c93e7094207b448d8727120224be27e8adb0bba25c45ea8d030d92120425f84170e171c2c5de4901985612845f486f715461bac5ea956f08fa038425f894707aa5342393c5ef0c12187445d89070fc6079c4f287590e4e0c7407f892e8e4f17bc304861d11724f9c39386f71202147414ac6eb200e55bc2a2953901c2160ca6880b9052a2332480d1171c651cde0cc85ef016e3b9c74a8c37094208d4763860b10e62a0445d88bf1b6a1f8c475847d13ca12fc71d841126de0b046a18dfd023a15b2160c0ff094211f41738719293619d43e593c3278223641608ef8833317bc05b97171202325c30e8199117222ec60b8cb10e6e3a7c9ba87e3120e284c00f8759033e038472780111d410666b8b894d0332255e4278ca0833317bc30e88bb0fc62b1c3588b3d0332371c2178ad71b3607fa4a6d717129a445c51c494d8bde187445f88eb1176241c3f188b926ea2b1c3588a13085e038448d8f0d125e310c5f484810022521488b8bd5082e0ef413c492f8bde133c4f2892f0e4e004488b8d70925f391434c8e08923731044f291171c852406b8b85ef1d2a30dc66c890110e622e445d93750fc650d44f28e65222e38ea480c235045e2e7242ac0bf10771fa435c84650e362b22419c21f081e043a402c4a5044608742e78752900708d460b47cb81fe4f5456d475d8e8625323a9c1b1036e06541be8901021e00fc1024747ad56528cb1e473d8d622eba39bccb11bc21ac474a473588a2200238ace65003e336237cc609126d1ac624d8ac6816f001405b8b6a89a7217c26993888cd7124472b459d8be25c8a2bec5ed10b50e9e24a8cbe833b11a42338d62816f02dc01083a7033a00142be95911b3e11a411c8cbf092a2aca2bec3a70472167400286b087f308e455943a78b3a001473e415994ce05620cec0b7000a1674335871501fe215437c819d074e102c2be96b907f115f6234846b178d0fe6a4884d71ae90e9e3b484a72212059442a861503da36146048e4708ea17cc1fc97351ce6154c30085e90ea618046c2847513ca07f470b81230e6650141d3857c833b02dc002859d0e2a19ac0ce46f98e2a02dc07f8855000a167433596db033a1be42058aa50e6a135c43388a10c3a182c7528ea713ba306226bc4b309ae12da39acd931b3a35d4305849115411be673d8d851cf22b34738419d894e03fc884819d032e059442a82e701660cf49cc826f274639f472b86f91c5d1c5605b80050b3a19ac2ce80051cfa309465f86fd892a102c2f987368d6339f465f8495133d19ae01080388b3b00145b580b70b3a08bc0028021197d16760028b6b016e00842ce464390764f74163459d816e16741448005197e1834321862111724dd4a1a8e568c8711fc47191171d8238bc2ebcd9f1a5e1346127835509a116760028cbf000a02dc306887d0c3e22e49ba94351cae1a646128f071c5d166e1aa95a88acb048c39987c48aaf4fd4059848b278615da28fc2fd070900ae36483570055141eb82936889bf1b2474e44d786ae2afa098c3f908de0d9c09894f48983182c7424005800a185427e80b6874f19a435886da84c71a4c8848197033a122c9e1826286b7182c4398037118a12441f98f2e805711a4b00843b176500160158005161100ae1d3860d000a17bc0159591279e02fc5958b890d921b04441835a88c30f640fc402b8056001467643a7805608c400283a716bd01b6036810e874f02dc24f802b000a265c676439586aa093c945402b8056183400285ef016e2d7c5c488730f7622ec46280e10fc6241c4348a230df62e2c595801105ce2d4c2fb8b49072a2bc406d93a3004a2c5a1cac9572df60d6405f93a3162d0e2e59388f515d900ae002860d171221cc45d87e3110600ac595881111ea1b245c58af1279e02fc1adc7e916e100ae05b860d171221cc45d89070fc622e49f385ef05122bc43ac8b8b00562d4c24c900301c2526c9e1867529361a4c173847d093e15dc4d080bf13262d242eb93fe80571da4173847d093e004407080fd16e20d0c28e854908c62a3c3718371005625b219fc2df0b91068620e84c082cf128ca3c40379cde20446c14005806e059c002823901e317bc56940198c16) (ReplayFast.packedGroup 6 0x6a605b8037024a05a411c85ef0352182430e88b9117623149ba883d1106241c43494e904ee066411c8c71192a0ff425b835719c109de11c82770bde35746e48baf1be211a41fe863f279e58f428e84b7087202fc091851f0a6d09de2498aab0c7e35c212fcc711556320a0d4c169047236d449b816d0352215c07f8adb036e065477588111dd106a649b846904722ad20b6c469047217bc4b4883882d308e42f7816d0c12187445c88bb118a4dd441e890710d253a40d48239036a09bc12f959102d109be06d8489210a143c10181b10baa05044988f1284bf320c5468c58835305b42f786090472187445c937529d222ec48381a92b22095c07f8baa835305b42f786090472187446288691176241c11c81a90c7e124cac896151c1219bc6fc41a98bde5644b0a8e451c66288c6cb416d8472036c49b81a902da38ec79d8ed3148e231443481b51a861a2c77341b581b6104c12c93a308960ba413b808d050658220d4c96910ae03fc12b416d847218fc43388a110e5049605b8037024a08e42f7816d0c121874462886903522f5433f8357188106a601b8239016e04940b685ef0c12187445d87e30956373c15690e9006e08e42f786090c3a22ec3f188f5120e37045118dbe82db08e461b8db5126e133a092c2390bde04940b681a90c12187445c88c526ea211443494e904be06d45d28be9180e0b9c25380ff07e612440b8833d292209bcb2441b58472187445d87e3090611ac0ff90bf017e09ec1fc848f092246c45298e6305ce03fc0f694051ea206d213dc46b0472187445d848304f612448d893bd1cdd09ee11c861d118a21a445d84b3080e0fcc03e8e6e84bf182411c861d11722114249825f086211ac2db8c0684bf08e42498838835330dc4bd828882db08e4505816d0c12187445d87e3035212446e18c06835308e430e88c510d218fc42d846b17f505b64bd816c824b08e42f781a906d609ec304861d117222ec9ba87e329d20f4c092876904be2e944b08be884bf1da41b58239095611ac0ff90bf017e097c4b090e91bf1097e641844d272904962f786090472187445c937529d20f4c45d890706d604945d28be91886258423687770d722a0a092c5ef0c1208e430e88b926ea53a41e988bb06d6120c2558125060e097c80f896084bf0dac704829519f9049623582390bde182430e88bb0fc607fc05f88b926ea53a41e9836b090610d4092848305ce3cc44b041258472120c2f786090c3a22ec45c937529d20f4c4628869080e10d423587e303fe02fc22684b3087e123c9b381250246079c45e87a9120e382451089c512aa1ddc2d0871d0a5a097c1c8953905d215340cd8a7f00a628343a0869f0ebd10d667193bd19050f4e11c861d118a21a445e87a90fba0dac2418493151a0f4c3b483f9174a2ef42528f1304b2104c33b89c287f308e454f43d3847218744628869151a124c1e98aa118850f4e30e88bb0fc6120c235936710b6048c1f383a904b229ea183c36b174a338c62c82958826200213dc36b047230dc37e8cd9052a37f44b080ff04f50a56249828988d60fe20d4c2390bde06a414486090c3a22e445d93750fc653a418383d301fe004414a43d3974a279464a4295835217bc14486090472187445d87e3060e22e49ba94e9120e12ac3c78b4b01fe2b2c14a8278860f372422f8be8852b0a5c08b4289847217bc71d8c3713ca1f8c45d8adf1d8d06a611c85ef092605b4304861d118a21a431f8a9f17f505b671d8f3d186d039e14a8d5680fb241c23689550eee216c38d86b907ce165cb888bac80ef048c39b401f98b2007c68b4037816e01f401b96a11d2a3a7c74285ef0c3222ec441851d00ee364436488b30fd256bc7504077920e5644b0a8ea11d1e3c342a78434806f02dc01b816d05e201dc30485ef01ce186445e87a91176220c45c88a50d364f3c05f81a90d921fa429b8e5f0b8a05c43a1858e8353368c41d8d8281cf18242f78e6d1d9a36fc2a586191de222ec45e93cf11061ea442a407785e2128423f8ee71d8e36d436480e701fe13f456d94850b9e535c9eb94e5081e02fc03a80770fd2115419e88870d6a4f0448686f10db6589c34383d31dd105b60bf88e3036206640e380e70c1205b40d485ef0c3222fc47588bb120e2ebc1448aa311663b3a144cda319ea2a5c375834f0e0d05b630481c702fe17bc7668dbf1dba152c2a786191de222ec9e7963d1136034413b89af1c85039e2f78ee71d8e04746da8dfd0c162a6c08c403788fe17bc05b971701ce05b438a8619117222ec4528883120e0c1c144948507ce00dc6508c71057a05c436493cf017e14dc3a19104806f17bc30c88bd0fba08bc39b801f024658f401b4307ae2e17bc073816d0e2a186445d8907103622e44228ad70d62328424b870b0e4e31c49e786c905c20d2c05f8917060d1c2eac88d2a877b007c732416d9cda007c67040e7ae2e11fc2f7817f11c6039c3858619117e22f447587dd02da4d54a4283e70f1658f409183bd0e6f08bca82416dae2e17bc3858619117a1f7445f88eb1176241c393963d024605b41decc71077a31620b6c22f02da1ac40e1840d19f91c9e2f7873d05791c2eb8b8cd91b6a350c11786c910e60cee19d88be81cf5c5c23f8ee719c2039c117816d26aa521430e83e7117a45fc3c545478f160f4e23296ef0a8e)))) (q (q (ReplayFast.packedGroup 6 0x589405f8ed92c5a17d4781461b817e048c71f8ed906ae587a2fcc5ad02ca07822f3c3ff0bcd06963cd81a48bcb04f40a580228baf18149c59625087b58a4aea88ca8123024421e45d5883653ba2e1cda1113e35622e0c6e70dca18a22b8d4eb1c7d159e2e082148acb09642108a2e8aa30d641a88cf88a9f0fd441a454d88a6114421092ac8a5b0fd432e451fadaa12cc2498c7c8487002409c42418482090c428450f91c62c5a280c47908ee2b82277c54f0acd13b61a984090961138e24986ae89af1d3498344c98e864c1a261c89b11d912e61fa863a887f10fcb1642e589720b945ad44b986a20d2c58d445f87fe28b221fc523145910d63b481eb2c7a15c4775862d138d10c6309882c885f407421786b907ce017a217c2592746298c264844a8413121477e814106fa0822156c49307d20d9c3a482ac87f317f436480c911ea4a94b1043d382361bca1e6c5fd2df50efe2458789280a51821ddd0cd28c10bc617384a31409018e03191f484bf2cac1cf8af084a3044c028424787da08d612389e4838b16d43d84155892228c203bc74309c5019e2f8959c808f13b427787a2803f007c05b8eb70c12011c73e823900ce01dc72b866b02e20fcc5188c25091a1814ac88d9f097211a426b81230fbd01de00f80b71d6e011c03387691d8239f411c8077038a309411a815513ce457c46288690d1634bc3668d9f06ae19fa11ac01f038a309405b8eb7008e39f4033807704721824717846707fa06dc1df89e7149e216a0e2c01f016e3adc02380671d8239f411c85f312d611ac45d88c50fc621a40fe89e50d16048c5268e2f1a5e121c399825e80ef08e465f83a70bf21bf45638e2f184a05544f340679d8239f411c86091d8611b440988b9117623149ba890710d253a444e902d00ca1a2c65f8d9f1cae37ac69780ff1595011e00f80b71d6e182403b822f197e08d461283bb1cae05c402388d513ce3ac43a1861927c24e6a023c01f016e01dc11a8c25045e32fc1dd82f11b3e38bc2378e5707da0d9c75b860907a64f3c023963d02465aac0b8847f0e86019cb1986191d6216d4a4981c70b1e1e9c45388a529a220f447b904f00ea0e143af824f0d3a0b5c69740678e8611bc1f6836702e2182445c88bb117a2114452883d0fba1ea42db83cd0b220e140e2875f092e019c2808251049e57221e9cec3113a17c4ab543bb9d523b0418d817f11c606647618d9f1a5e37ac23b86c706aa1bac4b24077816e007c03b8e57109e3ada03bc0b7003e0f4c03b8cbf07760c6c61243bb803e02dc1e98077197e07b42408769093a3adc76085f312d622ec3f1889b13ca38bc208836b1e260eec7588a4d0bca4e746cf871b0d32270c2d88deb1a5e0d3c20692d680ef120475b83f9184a1814217815513ce01da217ceb707f230947608e2f0902564447185d680ef457c35888bd1bd61f74a4294d707ce01da1fcc5f312d62b1c45d842f0fc642fc4f281fd1d62159471743d3816e007c75b8ec30be2457c45d87e3120e22746cf817f184a29b485489e50e36048c3e28e2e877f06dc3a38ada8777501439986b307560efca03431b8c0a4f3cac881b7036206640688d21061602d418d8a26872312643a1865686b711ec261433785da008a183c0b71d6d0b0e61588f51b450ab6234849312a1091e09592ea836f06c40db80f7048e0eec088844901ae0df40cd95ea852b31b41a98c54851311a4141c3571211097e209960684470d445e841c386260cdc3c441a989261f420b6c497079505a6208953682ab0dac0aa8f3b1f16104c30d41259b1e116c6c6403785da059a00fc125006e08e42f780b702d2007c0d4816d0c12187445c88bd118a4dd43ee886929d2097c14184a7047203fc10e822302ca173c77e81230816070a141cc710aa2328212fc609047218744628869236209dc1f9825e84ef360c5558dd284bf182411c861d117a1f7442d846908da360c6e08171103105b67328db507e611a413b893702d906a60d4825f141608e42f782770c12216c30e849114a622f43ee8adb1cbe059440c835a84ef08e44bd8e650966217c433937511421c4c66c84fd0c0e21ca0d4c25f141608e42f791b10352182442d425f88d2119c6b841a9a36208e47328db51c7637f41b3846902da17dc17085c2803f17bc12f81a905060b9c11c80db04ee182456393a30c3a2314434801f094e1f2a00fc239003e1a2c670428384be122411c80db04ee1824563861d118a21a4141908511ba080c2e781410f4e20ca141c23915ae32849b1827b86a2338213bc0db091208e4732871507e65644774908504061ef4091814110c6295c1e741a984be282c0d4425f891e46c452982e701fe036c3e5833d03920b0c08741a9847217bc0d4860910b611b423395911c8906a611c8e3b2b225854774866f1da505a60928037047217bc05b81690352097c13b86090c3a22e445d88c526ea2294483886929d2065463882bd06d6102c25b835318b2104c4e987c31f161cfc0b2939b19a509de6da893704ee065607f84fd03622b6c2e785db032a191418d427788d208e42f788571071097e0b482390bde09dc304861d117222ec4629375120e21a4a74825f036209ec30293cf01a20c6a13dc1b106d608e45d78aab151a370467a895508263ffc38d8a0901ee201213bc2390bde36d44b489371559) (ReplayFast.packedGroup 6 0x4c63738071002612849b784810dee091c09884bf1b7635249c983550d464ac497b868d214104c6373801300e212849b784810822037c12386f7170a04c46a440138026054c1e342b788ae2c420a9c6e7087e01c488b904709025214b1e81412dde2e141ce83d90ade36ec66e8d491cd205ac1aa86a323f641ac47282b68263103446440df88220dacb7886ab10621a244a040b587da1c2a038cdbb0dce02d424f8481290a01c407f802115b6054c21483731e9204c4052c0df014a043a098c1ed2c7a012c05894e5081e4f8c0988f6882a702d403884fd0b9e2b6c3738481290a55041ea963108aa4f04a2983f880e3004c5c2832700e238fa098d7370de101c63b486e7090202d424f81eb2c7a054c058846305be048ca4283e7170a3af42378cdd1cd256641b380711dc60f9476c85f502621ca442085c91126171c442415380262e140a9832688af314c1138bb682a71b9c2409541016a127c0258e3f1a923af41fc8355049e1b242b1883102a64a2a1fcce3f2796352205acdbb0dce10fc1fc80b50dce10fc250848114ed0fe618d8e03187a3af41fc8eca816b36ec37384812a82091c37b80b51c0610d61a582e11eda41d471f8e69187a3af423783670bfa032436485ca816b1b9c240843f0942550437b81ed0ed258f49e780b101a2118c18580b508ca10d4316811101f6534403a91a51c0510fe66e8dbb1c063b2c2188ebc87f31b2419f85fd0192208442e962087b702849c2433f88ea5862112c34b2ca107de1aa866080e312640f4861108de0d9c0fb40139b761b9c009807109424dbc37285c30042089437b824727264892123d0551c0507de3a181710b6e211c42587a11156171c2c7401380e2004c373887b090254f42e1401380e21b9c250848103da004ca42802109fa03fc56d85cf0b861d4c1ed83d52a824f8c22a83f92c6256c4378401380e21b9c0fb87130026170a0fbc0710dce0c6c38941c5825616143a1860f048e07143ec40719b763374038833f091a5954373407199ba0cfc03886e7090259a471f8d4906aa1a8c2cd87d3245d01c603881f70902134438941f788ae0cfc038842303ee10fc1f7922b0696380a22bc33f08ae01c219fcdbb19ba1b9c246833f1d7a1bf424f95d3208e5bbc6a483d906aa1a8c0fc922e8e27380c61e87e71d790cfe37286e7091a3af436480071d7a38fc2378b851cd205acacc88151dc60cfc61e85fd048d0cfe75e8e3f1cd20d9c5c283ed093e12043b4963d2d560f9409180b129463b642318fc10bea1ca419f470b880a3842372c6e70dca3af424e84112ba61bf637e8c3c8dcb1b9438543f99a522edc1fc8d328e1730f475e86fd87f23b2a372c6e70902238c268ce3f09a23522038c0710dc91b9e0388e9a8dcb376c4148e808db71244116893483ef07dc6474667890e435231ec8ed2c06155a2e1c74d12c639a2291c28b29bd147e25580c6891b380c4148eca80e301c475e443f9b9a20a472d41f79b8a20a4718416785c22aac291944080e33bb46dd84ab018e01c461e8233005501c62558793018e059c28f88cb095606bc7cb8cdd00e258f4a128a3d2631059e6dd8eed0d9212ac3c9851f018e102c2e18233187a0d5c3b481eb091a58a4465963d279e1c6c3338123017e1b6c21f881d0c7a1acc0fb8c7d02ce323a2e1c51f005630f425587930ed207acb1488cb0cce1b6c31e86b319ba07de25281b703ed10fe234843e8a3f3bb425580c7045a147c6dd84952e56217c78e937511f239a228fceed1b7612ac063851f1e3a1e4c24a822d00565cac42f9375042e30f407084a32c52232c1eec66707ba1b6a28fc22d0b8611a4205851e80971234302962f00951b362fe8f3c8a3f380c106851f1d951ad61a282e90bc9040e05181028a3f2b3c28f41c3907a1e8416f81c28d3f4cc409b94748cff05340ed466f907a19ba33bc0f7014217940ec466f90c228b220dc0a108361662102c2e7040a2602063c0c71d7910be173842e81ab036c3d383cf03120352048c42101210816244898d01b6080c931813b019505160a28204827b13a40ec4091812204f4568466b81a602cc06e808b03c11986127928c887b1e4c21e46578f5e0242063c0c71d3518fe473856c8aaf11c4a7e43cd88e24cb4394951c818f2e1406385571dde3bb431f82e7079a3374217cadb101a129c07f818303121f2c0599262879b0b9c2368f0d122221a448787ad121620fc24a8657013639a43308c3d04520f342fb80bf085e38fa330c46d2c2a1e740e48ed91c7e0934396865d87d2557232bcd49130229841148c3c813709fc7dc8acb0836026a31fceef1dda380c4948eca8aaf031c36e8db71dda1e446dd84ad86ae4c1221dd265034b4c142569324818f3bb45c2843b0c7e1e4c0638cdd15b6129c07f81830312155a063cb852b2230f42fe846b158a12541148f1d2472403c1ac8d49014644ec32b8e6907ea42bc40780c7018605cc0bc81a48caf0044178841b04fe026e07e80f90136008a31fce0306a21e4c76586f71351070e24581c281230b9c048461b8c2612e607681d088773bb45c28ecb0c7e186c6dd85fd0a3a0d5c36480c907f214dc114888b10d2208ca15843b19ba203425c8e688c3736ec3648c3d0c0a4f3cb1e938b2c4a186a31fc51d1c0636ec23486c90c7e30f42fe80c90cc214da31fc6c9279e)) (q (ReplayFast.packedGroup 6 0xfe252829f218a53e401f815c833706bc3a694430b624c5a0cbc1af1f0a065c0b882711f4a347c3428d3a82bb066c50d415780e21e4c458801300c6564400781af02ae3e5c0cb8f6d187a057474d415784b207b4245876906d6129478984131f8a270c0ab828513ee54bca1882d4832f376c5f18df51ea624520b8ce491ea606ca031c0710026122c3b4806302e20b9c9ff849f0da905c6009959103ee003a0add5910916096420e8399075e036408b836d02b5045e20e92ad08a64dba031c063001e06bc7cb801300e205c43c9806305ce065c00781af15d622c481581af15d60b9c08b93a2832f036c30288cb274624820adc1c302b5045e05f8117032e3c74a1a87ef26ea1f8c42f8c3d03f6512c74442119dda0d646a44171801e06bc0318171169e10ac3c983e515d648fa0d9cc03122a39820b8c06300e2003c0d780131f2e1e4c4589591022e003c009807100c61e4cac8848b02e21e1c80e85eb017e56640d78aeb1f2e3a6c8578c3c82e3003c0d7801300e2018c3c9959115d6170c25488b11f2e1da435c8007247e05c43c08393147a1bcc8e181b323ea496426c8594836705ac0d98e491806398423587da82e306bc57588b10e623e5c12c848b24da05c41d891c308b242ec92385611db105c60d78aeb14aa47d40b58e4902e2300a0e1d4050e660e644e180b306de02344d082872c11065e7248f5f0385018e038801302b2445c03141598ed200449ca80fd068502d60ac85511bfe0d346a24063801e06bc3c983e515d601c4458801300c63e1461e923902b257bc48a80b482e357bc0aec9151db105666ed8e97069e347a031d00f11621cc41b5848b05e61da414b82590826486ca9b923f07561cbc279924701121ffc9bf806308a62804142952f0d120b52031c29709160c4c18889a101b219cc142943900c648a208bccab173e3334af78914816b154476a40718026057403882e703da0a8407f864f15b64f0c008948080e338fc0099591001e0c9c0b880132b2230f400780b5022e057424f801305ce564475e8e691d9601c42fe836702b23b8a0b8ce3f001e004c08b959102ba127c173801101fa0d0c379836509160bc40598311049a06bc61e8ebd078e10142fe956082bb38fc007829b016a05c400981172b2206bc24587691dda380c61e8ebd1cd23db409585fd042207b4250950f0c2a1bdc123869714f2088484480f7032e0914059825b062a1b4c2a9859302ba4792108c367187a11c40d783c719ba27940b587e126ea159c1084171801e0a6c00995910dee1d340d78eed187a39a477182470256510c0b891ed24160dcc39c429b822e004c245954104c71bdc7768e031a92091c351834f25de144c97b41f7864e0a6c66e4159801e27943f2883f025611c40d7801309161da4ab095790712093476c871b0622180406c81592721045e74d83e503ee003c0d7871f022e109ca848793062e098c5758a3a84c7004c17382a101fe129c9e193bb067a4cac1319442862f384460186cd1ca9045e009800f035e122c00880ff01f203f43c98aeb0686045c17880b314e6008a14dce031dda3b2c44f8ebc83ef3a6c75e8e031c7e124c00783e50d9a30f20fac0a303b1070e6018e550452230a0c7c74d0afe16ac34a859e820b063c0c280b2818f18041df400f970a003c009842f0536031c779887b1a9239a47768e0328860d3c0fb400f85362e1400980c71dda003cb2a841f2766380c263854d03e9003e0098cdd001e034c05f9591187a3af42fe95991dda39a4ae5848b1c7e11c41b383ef079a3b6430083170f123b2c78e83851c06091c37b80ed2c9a0744771888f0b561f8c0e182011f1e048c7f58104870b0b9cb349460862f004cac88c3d1c7e0fbc05f8367079a3b6423880d901a63af42fe86b91d965884441888b108e1fac5e782011dc6048c06e82198b561df2007c0131dda564461e8e690916086471f800f08e20d9c1f7955127a60c5418b84231c06571416f8d4927260d3c90e90392bc50866543841f1c06131c1cc81f59a920d3c10c400f8026113424581f505ce127cb348a7106221bcc007877f06ea4f0c4b641f59cd238fc1f783670026380cac88c3d1c7e11c435c8ebd0bfa3bb41798ecb1e3a091c28e80ed113e152444793e7107a220c47385572c4257dc2b681f512260e1214dc013170a147c245953d1d35087eb4e87af0f4d048612485d10b9e088410f845101f61e9c14d812087cb5644009432f83b202849f741c586e204fcaf541318f42211c4f0407182e20712009ceed1b7604c41aa86e700e2120400996692caa38fc12786a3065e0f943e9911f25150f9688f92f4865f591423093ca82631b9c0388481002659a46a440719b76380c03886e7002604c420f95b5069608666a48e690d46419c1fb8fee826336ec0988e0283ef21ec37b824709ad04c671f86e700e2004c09884191a921bdc12381f7009610d2098cdbb1c7e01c46a4824f0d46100c37b8247263a1f4c94b407180261b9c24084232a824ed425f848f00e259d4ae58dbb19ba380c7348c3d06960b8423a86f7048e3b2c78e92dd20ea03b42c3832f07720862038c6e70902004c21195410dee091c6dd8e3f1c0639a41a583ef25b9004e373848100e2004c250936f026252140108adb222e054c6a4874d1b7639a41aa86a32bd1054ea85942908a9) (q (ReplayFast.packedGroup 6 0x1ae41f3807d0b2e262cab68398878b2f643ac8dd485ab18342f8861d1176241c16387e30ede0f8c5df89cf08da1eec33681ff00ba087e055858a83ef320c306876f0f2a17c4313879d043e1b7424a846d24ca201c6d497231aa9039e123812d01ce38240fb8c83045659d45f441f7990638240fb847b2a7a0cc20fbd675124a07dc306861d117a1ea445c9375083e11ec5f482d52a7a4ecc2638451091e045c10a8e071ba633f435183f7130e0f143af42d58c1a187445d87e31aba23d46f540e7848e04b407382d5046208ac6ef967517b10b566398c81046e0fb2121c033048507de2f985ed17bd039e0968247085610fc30681f71bbe38146fd849501ce2f9c29686ed05aa28c46e888bb06b20d5c1f387e319f6356c9b3848304b2048ca9b40e78c4e1e741ea80e707c907de70382472cea121c3068de1092a285430e866d117623143f18869086a11340be9675142a1874462886911761f8c34181f726ce5bec09180bf0aca33f20fbcbd717520dac20a835f03ee2f7a226cbe1089a4d9c2ba842104b2048ca9b8dca886b1834b3a8a15086a1872226cbe119ee1024518444186ae0b521c8c17d072110fe6398c7f190231ecb3a8b910be61bb445d88c50fc621a49b396fb0d06048c05f8c470aca316c0158c748857091c0968c83085638146ef860d1bd2296c43988bb118a1f8c43483e50d06120c3ce8cfb17ce108405082591df65bec05f89ca8857381c12396750c1a24946f1861d118a21a445d87e311724dd42c081af085637843dd93650d0601745f493672df615d40918113017e00cc05581810aca1f544d9879a885718346f1861d118a21a42158dd517b2133c6a84435918a21a4215c6fb1ab90fe6234857c87db59d45c843e39bbe17c49f883e287cb377c70286fb1ab50f8e6ee82c71aa10f562f885ed1bed087e639860d043d0eee5df835717c9087e6ec8ddf2c56201a096c12d043e0eec6e4908f1bc10eee10f824687431e2c293436d869626b213ec6372905087e10f83bb0dee0db443d8e331c8638ec375827d1ae211f4779953d1a1638543a6834f099109f67198e430dd6182c4ad8e4509024ed4685856d11ce23bc41283a104fa0384b4f8e1486db087c1b643c7869e3eba199c9272a7909d613a8332877f1d0c70a43758e2e0dd21ddc21f025a388a1d7d46d295d0ea61d0882a871730546058bc5165e3032193c38b16cd087e096821f211e0a847278e8505021d3474a87430f263a7c37b83268743228444493710c310dbe3888e46843f04b410f836f003e2bc21ccc72317690dbe1c488d5003e2dc44f3836e87272d84b138b1e8713007c5af438591aa21ba10fc5f3025a087c00f8b5f06df12849b7860b162e2e241a786a312ba2a6c384421f803e2dc2096c21f025a372210fc12d09561e4c1b783851c66087c5fd80d50bad0e160968e3306ca390a1b7c12d06db007c5a443658c1611ac11b85f30eb5087e3058bfb1c5e391406a88b31ae1035615d88dd131a04ec2e980d4825b04b410f824702422fa2073c86110ce241c450915f01ce379210fc247054208dc8d88331031a087c04a814b1be2076430583e714610cc63a680b91ba61d0c6fe431786a20d34589412d895604b409082a10f260c5c6208c07050230dc3a687430dee30ac193c6eb26c10c5e09682a10be608dc140874d01720c5c732857510ce22849b48ec6862f08dc24986090e86070c1a88e6c850316b414043099d6e1d0c72b42a1894a0dacb4f841503160f8c0d8867684bf16bc92c412d84be04b4ac88286825b04b412fc25f0906007c1508b6b15e22e2c5c488d50b7e2de2150c1f3050d097e00f825f15e223545b88b8b0ad22de212fc1f3046e0a8412f8b6a860b182c61542d5846e070a154d36918510a865b48b0b1651088e1a48222853f0d241a88dbc853718244af42878926007c05b8b6b16fe2bc45c485ef0c1208dc2358351285d098e54d8706825b04b400f8b6b16562bc45c484690d924f3c05f8330825b11ac11b85f3092612ac1318287069243a4096428d803e2e2a143c46b0be6124c5c48b7106a2259a096c46b0be612d45378867025a22849b48ec4850b28b4ab2886682434e2cb2b80d701a20482140c21f0296087c0c6809503b5098e5f9875b1b7d091e00f8b38848b262c45d422188da0aa20fdd56b144507de12c84830752270c091871b0b4507562348b28838717ccb8741b38dba4a2a0cdc367092e5654aa141978936577a0b8cbcf109a55c209ed681029204f2031c46f0882018a0aec47f2975056e04a81d5112d055e11684ae8203125411480e58bfe5c8a038c0e500ba162a031c773060900fe0068984802738d4994400f8026122c3b4807100c607b400782e7054203fc253864f1ea215dc19e8fb301b202cc349828100ea268408083bb0b9e5c2a007c06300e2003c0d78013007e543c0ad8262807f01c43c988b102ae003c0d78f850026018cac880b5007e10ac0b8819703364afc30a93ed2ce20a347a380750b4e002c8b79703136100fe0ab80710f2622c400980632b22003c01f96a3035e3e1461e85b11db24c6409683a123cd00fe0318793002601c4398836b03da122c2528fc50ed23c4c1748157016a003c0d78f850f061e1418485d10b9e4b8c1d88d49007e0f541eb875128fe480498692e90b4e4c2412385891dc1) (ReplayFast.packedGroup 6 0x4fb43c58605041201cc37b832c83ef2c2457885f309360e6c0be8b5283ab1fb47874051877a1824122812d00a2154400f81d509260a7c16a82e515da07dc5c342e5892618241a889ed03862bba16ac4930c122b740fb8b06853f075424988d5053e0b545c383d513da0e6c18b817d036a39b216ac35113da2ddc2f68aaf0cda23140be886916a212dc0da840916290a7e249860904722c1458383511465075657d8b5d0e962d52028c3bd0c120914096855103aa0a7c17282d509265b1425a885f10c2219c9ba87e3120e2284557832903d23c8c9db821501d205d42b0893f15da01445c3456189265b1425a886711422abc43087e316de1d8c2f89723015e01f4570432986522c1216ac6090aed0a7e0ea82d50be217cc2268a4317a60a7c24d96eb29d10b5635882d483ab15bc1728561093618242bb81d511aa15f20eac6090bda50bc4f681d48afb2ddc5ba859d164115de5ad8b1b2e662d722b7c56111aa126c31293751172217c3588aaf0be25bb45558daa8ac30b5446a823885ab0b548af88bb118a241c4349689195a31841638cae8aa30ef4274c58101af1e4c06b42c391aa26ec161842a87c7007c5bf43bd800a0794122812d19b20ef4117822b07c613a43ce8c3689d311ec5bd8ae911aa56445b98b650b7e2df21f1ccd9045e0f8cb938cd9045e08ac1f19675186d0f8e5918b7b16ca10c45b643bd848a04b40028cd907c63b1a161c3bd16fd035e458886e800b0794122812d09d20b0c002841f2cca15441158005083e035c23d85612a7a131c25f854d1882158e6038bbd18560d3c076892c8ac315441158005083e035c620822b17aa08ac2188c2a8aa31544b9380048aa3001420f847b0aa254f426384bf0a9a147c37b8ce1194231641a783f725b91546002841f01ae2e9467089f118e115266e0855117a90b0e122854903ca13a4002841f2cca17bc002841f08f60b0ca9e93b3098e153424d900301c21bdc4a385ad205d0b0e00296750bde0c7c306887311761f8c161454983ca13a4002841f048a04b42a49665000a107c23d85612a7a4ecc263854d19c23164650834f216515865d28c710fce33822a4c1e509d2158400244e983ca152405b856309d1159e0b281028ac708ac6128561883e035a1d4c22b06db126c3068c41185603b41b686eb0751154626c8dac89d3079405b8549048a5c9c20f80d7124a49d427440d78f5e051cb2b80d101ae0df406e808b03b115260968cbe8a4f3384638895b1991147e66486eb19c113ceb3a855d197a21fc4038cb489d3126c55b900289b311e440341f794620f9c0fb44d78456305a268c22b0462305a264c14f0b563bd2257c0ed1b4512a6801848d81da3a12242ca4309361834801861d073603b445d8c0b1d0629943f195a500f9115e11b8ba4889b17c42f98ba2888711dcb488806887f17cc2f68b9a886b007c5bd442b803e2c021f2c09500450f562f885ed1db50ca656e8af5115a2c1a11cc5f10bda33420f2c245025a0ca40f28239046208dc1ea8cd516022e7431384852cea332c65b85bf19ad0f560f2823704620f542158ba087ab07941ea8231046e10ac5d18b99125225e21eac1e5078a08dc195c231174907960f28cad1d2208ac2158c1283cb0794654822f04562d5c6078627090a59d47438e750b7e3a4a0f2c3d507ca08ac2158c150be218341958c0b13be18640f288b9084202849ba85f9032d0f96657969107ca2e541958ca512b6277c29d972d18c20794653871b08421d521f2c48511aa329c2df8ca287ab0f5411583c5182d0f56b4883c5172a17cc19587af194a1bac30c88b9117e4f9c475856d03ca10840508039154655bc63080e1021e03642d6866a86d3007c5ab432987aa04b4122836907ca0ca421a8c2701da30842f787ba886b17cc3dd80ed1d990ca612283510652126c30681c318550f9612283e507a90f8e3f693b687ab04b4122836907aa33845d28351092611acb5c84b487ab04b4658436987c618341b483d50f3a007c5b28b7b16ae21cc1a888c510d212dc50f83f5161e06d45a6436987c610ac21a8795088610fcb2b80bf0dba49942268ee51b620da4759444d92fa36cc43a8eb4887f126c306844d11aa10fa226cb7b15423b9221fc49b0c1a0d4421f8b731b4a190c76844438c1a36247488e9308ee190c4038b570c4e3a1a21ac60d2cea10d400f8b6516462dec2f78744887f17b4523942f118a11a443489be886b36244da8e90885702dc1f6c5ad08850f964ca88b90c410f8e1f18cd519520d441f68c690f3a0f921f6c3511556218448382c719ae59d41f2c74f16010f8e1e2902305aa1e7446a8cb106a2124c5828ccf0f92337a1eac79d016d0f16b3a80b685ab0b541a8834918d90b56656834b18c109461a98908848b019c6e441f789060914409412986d612140a3965709d20cba073c5f3092a183445c88bb26ea1f8c9b2821726ce5bec09a812904a5019e12380e700ce1dbcb93406781ce091c096806703ee08c411b8b910c4e31e42b48c7683ef31cc1158bd90f3a37546a8854b1bad019e096824701ce320c30685f1035e07dc0338a191bba2f9424a846d0c62201c9ba9365042e01f43f188bb102501f602e825103f9019e096824701ce07dc641860d0be2187445d88c5120e21a416a8483078a1254236895500ce1fd434195cd0e36))))) (q (q (q (ReplayFast.packedGroup 6 0xee0289675006f00b401b803b18e103d65e680af83aa2f0a01dc03717aa00dc057848701ea11ac30685f30c3a231443496d507ce22ec3f193672df600cc3dd80ab11724dd49b281130246059402e8051035e0e3409a85810076360a09ac1810faa280c3cd40f5806e0e5c6c840f394a632842a78cbe806f04d401b802d174901060158ce0806f0d8c255802d026a02bc243876900a21e4c1bc8ca106d6105425180f3075a00dca9b91a90e5e07ac020828b201e03d2020c05106d6105486884a307c2086ca18802300820b641538c5883d7014424384150ed203cc1b5803721a21ebc0c981eb00450de62488ce106ae214c0e14363826a0be601680512caa32c201dc36b09460eb401d852307bd04d617c8363026a30c21b1c2f906c617cc24a84690c1a24243dd885b07360d4c0708165065b35341fa832d1cd90d8e24a860d08810be617c80512caa305a17cc0512caa17cc306861d11761f8c0cf416f894605ba09ac5ed01cf1254234860d0c3a24243dd885b073623141ab835301c20f9c0b28869177253bcae68e6c815f00b417c80af18ce00b46378393005a13645c740af85f20d8a022c49508f21d8c30681e90c3a1eec1cd88bb00ba1f8c48380af03fa07fc03e87750eee039c09a80ab0ca6157c022858b161a235c290851d0da10be617c802d06f20e646698f5d1176214c523439980a259541bc82f9005a0ec21bcc2f9005a338a17cd6d100a20f741f1965508ee183417c880718190be6306861d1176241c23b87772e421d8c45c937503d2125448487bb15724d941a982f901c205941cc8851065a0ee41bc43e38c1a1874462886911724dd40289655182a11a448487bb26ca0d4c070816517760cb4ae68c0487bb01441ee96552da211d4306861d11761f8c483877715ee408a1eed6d107ba183430e847511724dd448487bb26ca0d4c0708165099a39bc1968d4e87bb0144b2a8ea087b3294c25a416f84fe05ba1eac5f10be62f4a1d2c02d18e10e5eb2a805086f31c8c5ff43638c1a1522193cca712fe3182146c71b1f19073e78787f1115210ca0d0c609039e0684686867d1a3906863048379092a0e6c42d817d0341073e6258c51188a312424883f8834311a46744177a7fe1e3a079c36b21a200dc2f2406f80de4a0205cc60d10a500de0f88036805b0144016807f95b606240c1880d01fe129c04a80a1034100b60288adb005a074c210880d094e5a6c0c4818300c32b6c07f84a7021e06840a9832702ed00b627e85cf01fe0184253802d00ab121c3c9866707ba1e12016c051101a129cb4d874d01722b6c37c80ff02420184106831d0f1e44ec8d1828d052e498c05f96db0c3e22ec3f18a95186e496402a900d202206bc0e785032386493c016858300fe54e43d9853d01e50a36030878f24b20144030878f01fe2034253969b0e9a02e456d81cf051a0d8c22587ca86c70e941cb92c1021d0a3691f875724d907ae2d6809d03bd067e0cf8e7c81af33ac6748575174d018625393b300a3035c1bb805100c2056434c878f0519058e25182e703d6058a146c699203e3d02030c01f00c202dcb8b828d06c50da60be972e86c702dc1b180d706ee014400f82e700c210ac5b28369169a10d41fa8873118a21a4a25868315d221dc58743b198c2110c65343938c1631920fbc01f16d5072e5fe811b1ae5035e03080d7003e266c0e5860922be22ec462890710d20e4c1b1857703ee1bec5948a2316390e4e57e8b072c4e2bd20e5c01f016e10ac5b2843516462df430681ca81af02dc1b180d6870b219c450915e86c7445c00f80b706830a345bf433d986a3c3c60243398be617bc5734337a8ee22ea194c02b16450ac6a069516854b03fc2538455067a1a1c1b1428d8b021d34a4b80b8837f470c0df913a843b16043a694970b624d2a0d0c3372731046e23a85f303f901861bb805101fe0ac41bb805100c20a940d083290c121604253821d01ae404c19c811b12c20a3219cc9d304fe518c1a0432d882653ba152c2b105490c9ea8f832d06810ac603083290b020e12152c2a500c20ca4304837700a2129c0f69013051a0b9c9ca87ca851b007c158850105190ac600f899b0c3e22ec3f18907064e0a341c98f0d159a2c72152c2a509d20ca2152c06106ee0f5402840618f2601841bb904700a101861bb805101fe1e4c23d878b212a0ca42c0837700a2129c0f682a50822534408d93e312c20184a0283d92b821a3a030d09506ee014425383290b021e4c152841129a2046c4b090fd0b9e1e2c2d8837f02a60184a6b804d081e146a152c3e30f2509a682182690dfe1c0499b4269a67a1c0c99c406186ee014425383290b02445c08d837326de1f2c9ff815306fe16c4495943924925b1c928919d00c20a9485083390c56495413485430e02484c1588d34854b4944253936f08f612ac18e845524420a949e0882f04d21c0c1d885a524a50f8e1bb805108f6516a08dc45902350f5623d84a70989068623d81a086530ca41f1437f81fe129ca8f8455065b0cf49e193c10d220dfa194c3770042014214fc3bd025a014400f8ced003e0a7c46a8b090b0216c488b8317834e1d345a982e582fa5ba216ac01f16110a7e584807384622d7a028c051222e01ca0fbcabd16cd01ce00f83bd048a04b42c0874d034e07dc46a85b110de47cc05c85892492) (ReplayFast.packedGroup 6 0x6bc057849b06ee01440d78bc92b4a06840fe81ff13f6090a057caab090901f61bb8051008a157401b802d077a160405785f10be656d403e40af86ee014420f847b008a00b4033849b029e0e6c0b2832f08a212fa01bc03706ee014402286270182501435c835f0e66121c0168067093607a40a783bd0b0216e42f98125015e0b84555834908d2059c42f8851049a40da01bc37700a2011431380c106be00b4033849b0ab20ef43048581035e400c30e839b01c622e445d88c502fa4dd43f18869006e2aac5fe81cb2e3a031407a403780a20114313835f006e2f0a060c051008a107c3e68451037101161bb802d077a1824096806700a2011409a80c1047218744628869028e05540738493155604a4153415586ee00b40968051077a182402281350182051c11c861d1176241c15e84f2828f2e6c5c7897f1745030609a805102aa03041bb802d00ce126c09a8045077a1824028861d073622ec462817d120e21a40a3812906de2aac0c04147828e2aac1c5414797a62f2c2b98bc481830ddc028813502aa00b4033849b008a0ef4304861d073622ec0b2817d1136030409181472b6a30142778bfe82ab3f24b684135805a0114028967518360ddc1de80670c1204b430e88b926ea14ba079c0f3073605f460340f38b6a17b41c88bfe81cf0c9c657404586ee00b41de812d008a1bb445d87e301ae23d465f40d786ee00b40968c70808b0ddc02880450be600b41de86ed11761f8cb86812300ce126c1cd8165018223144348aab0951030620f81f4808b0ddc0168067093617cc2579002806f0ddc01683bd00ce126c2f9839b02fa400c0768d76805b01140288037005a189c5d28051006e03cc264825d0182039c2f980d7008a00b409a839f1976313420489dc826b335c66f813518ad03ce06080d7008a00b407940e7805a011406b8051006e0d7c49280f318d25a2c62f860902a9035e02282f8818301141d2407d980a075461a404580a200dc313814f008a01f4060849501ae0d7c20a80e702de073c42f937526ca059427f41cfa7125cac1a98bb882df00dc1bb80510c4e011403e80c101ae0d7c073860d0ab206bc2f985190c3a5b1445d88c50fc621a414596e70812352a073c3d501ce2f445e68ba7026b0e1434140e787aa18341bb80510ab206bc30e83d52d8a22e445d88c526ea1f8c4349365039e5b9c2048cf281af030424a807d008a0ddc02880370c4e15640d7816f2d8a035c073885f10c24dd43f1890703be0cf409a85f12e463c3c61941df8a320a2c735852d1dc9035e0608051006e189c03e80452caa035a0e7c4950c1a0684318416f80a2077c01b40e7a7125cac1a98bb90aea344a06bc60d01ae18742f98bc3039e2f3206bc8c510d2035c073868317a1039e204944a8183014401b86272caa1834060835f01cd030603e8051006e189cb2a81250be60302092cbfd03aa303a060c0512caa00dc03e82950c4e183430f88b926ea03045fe8f0f181d030645d87e311724dd4306855906ee01440d7847511ea07fc0fe80c5018203d424c8e4681eb085c10a805d022604e43e78797149205f4534407d808a0ddc02880370c4e59542ac831d035e16ac49284c9024a1254b62807d01ea17c4b91816f05162ee41a98ad518410a2e2f884950c1a134c0d08a9882df01440a787e30fd6218448896e712aa0f9c14640f5892a03d443388a12db612540b78c3f1a9620dc75f416f8a320aa203ed6c5092a18342ac83d505de4d9410b816f05160b645e88d7f13ea33c403e93a513f90b6630684950ab2116c9b482d910be21843f181a118310b6653080d68517125445c88bb118a1f8c43481a101ae29845e8416f8c1a1254177821726ca0f546c082d917a636f44fd8cf307e205cc4338359215e2284537803326d2094a092c051006e189cb2a89250c1a039e073812502de243c45080512caa0a2a0d0d3750ec607a410b824100f905beb1382c71cf1049660a84cf1cf5039e3068bc51b1e11e40928d84808b0ddc02880370c4e5954306831d02de077c12e81a1008a039c40984950c1a03d442f93750d6e0cf207ad72b0659039e24a88bb118a1f8c483886927125cac19685f12b3a2bdc07340458c1a06bc1ea861d118a21a416c804501e90976210836b04fe3ee4868825d004603e417685e28343290c30682950c3e22e445d81a126ea241c1b182c71c963c3c74843639d2605f472642959ae607546c441dfacaa43a20b7c0510142108401b86270c1a053c2d5892502de077c0b28295092a4d949ba885f05de5cac318832d987e15d473542efa6ea217c31882d997a615d46c0429580a2595401b8627124a0684145c60d1486187a0d0c60d117222ec9ba890726ca085424c8e4b1c9a2ff44568d72826b30141638e6c807722ec4838ce32c4e32fa01bc051006e04a401d828b095604d401687950dba499416c83ed0ffa0bbcb5281a1096e0d6414a42ef8252108491f92392d162aa417742d980a2219c45083ed0472457c3fe42a798de319cb4596b0851704d40168051007659541d88cae84435b8c0ec421b952e367a0c0cd810ae635e2094c415025104d609a803b072e086cb3c846904a2060210dc60d2dda187445d81eb920e3a7c1638ea083031254234860d0f760e6c484885b01c205941ab832c826b183401d83971b2236b46e08221100d)) (q (ReplayFast.packedGroup 6 0x33d20f5cde110f637f20efc609025a2fa46f08dd31c0e17cc240874307de4ed430c8cfd117a1a8c8b541a7986e3b1c1b28ee6834301dc72841758c1217b4470889b0d81019e0d0817500ce092c4f381a6834300b40ef86e102ea019c12581a11b6a3ba4763854b1d6d06860a2812d03423a1476780771e86397a0d0c1eb028a04b401681a113a23a84394847f276a52ec2228d4e83d7051412581eb1bf9077e0ba8067028a04b4125963d2d564f3c091813b01a21e9c12494d10bda3a540fd8e8482eb05d40ef8edf1b5a3b142a58eb082eb019c0a2812d02ea077c0d08da282eb07d40338145025a092c37c85ed02e907ee4eb952311c107d603381450496077c0f58ded0ad237ea0f5cdeb0a5238220efc4ab00ce072e016843c834327446e0418185c20d2423383e90cde28b467f88610e36206c80c8464828b13f456d80ff0b9e176c0c4818306fa19140a2802282cf0d5c2834155a96a1f8c45d85bd11b5019e0d08155025a059c2f9847103024e040c584a50c0e019c20c861d11761f8c0fe812303b20284199406783024e04303816702aa019c0d08df91b5a3a3c1a48493038506060b3815500ce06840c0887b095617cc0d3c1df1da50606747812d03ce37e46d68e6306923f9c156415580ce0684016865900fe03fc37c8c310be638e408780bf0c3e22444c94067834217b4033812d02aa52d43f18861117606040d3887b0df2291a0c0caaf025a17b40e581812702181c30e41cbad4604b42fb8276830317dc6e58aab1af505562f6819502aa30dc60b969b091e019c09681a108ce0c142f6898282ab019c0d0802d155e22ec46287e310d22f545208aab17d1019e2f681a10cb21be40aa818100ce072cb4b94b48303055432c86f901fe01fc2f681a1034e07ac0c081f515fe52d20fac02d099e35a20f5ceb7030317b455788bb0fc65bf408741558bda06040aa41e3805a2fea0d0c1a102ce08dc0f18e8f10f63b4a0f1c167046e068493a81df8c123ac47478dad1d8a152c76f8481276a3b740228d40834349d40b38237034e019c0e5887b0df236d475b81a12661072e43d802d1c75019e0e5887b0df2019a0e5c87b0df204b456d880d02ca186445c88a519ce00b41df41a7805a39f46c88e23266213040d0c7e30d81059e93a8167032b0c146128bd51856152c6218481276a31040228bbc83030c1443d8adb101a059461b8619117222946738743180d059e93a815502ce4e04303802d17f605de5ea8c1717d205d630c88c510d2117a0b3d27502aa0c14016816717f505be304816797aa301c60b8be907d20a120aac02d17f6203418292750c3223144348bd5180e305c62083e9092218ea03bc3ef00ed052e3a68ed31cc63b1476e8d410e861bac49d40c580aa39b2033c619098622ea02ac36707de18f201bc223077500b601685f30bda17bc01b801f15ce23545b14037805a17ac9c585ef10f900b602a80b7003e0ddc14f8067006e00b40628afb15ea2c145808afd15d60d5c30486190d9222cc02288bf160e2bcc47586050e0e08243718324818b01541bb829f00ce00b40628195028f007c4818b5e818b019c3c98055016e007c06288d5043a2dfa062c0670f26015405b802d028e22c450b80c4828f285c74a88030439031637c8619117607ac6c8823717a901561bb80c5025a00b4253969b09fa173c37c80ff0242019c02a814b028e22cc0a7ce7d046e30920a3cd91046e051c5e3414b9d4208dc6214147846e07ec5e8412599be32bc36484ac818b03140929675006e338c65f80371a0d04d65cd8237194d04a65cc823719490496016803700ce03d622b8cb0813b052c04e81e281cf11a4276406786ee11ec033829f208e039c010948515b6445c00f81530e9a2d4c5c48b2b162e2dfc3a183550ce1039e033803705a9038e00f88b315f9019e23d8377083e038c03340d787ee41ba033c03701ae0ddcb2a852700cd035e20f847b06ee035c071d4850259035e06b80372cea338a06bd08f01ae00dc6708037174a0ddcb2a8067006e27c465f40d786ee0314b2a812c818b00dc63840c1970e2ca458a804516d100de0168037018208c47508d911cfa152c74240c1806e030401688d5045e08341bb9727053e031405b85b1062e0b0a062c49f082205dc1ad40c1805a08bc1158af12e4e00de01b802d046208bc060967516bd030601b84d1005900de243802d045e08341bb8037053e411c057860511aa521488b83c504125bbc0d3874d08c216c407e91af0182525c903820f236503065bd86a3161d02be1178cc4806f00dc1bb965500ce00b4b3a83a880fb183461280450c322ef445c9541114a1fcc60340458d920cec30c4037805a08bc115820d006e2b8488b83c511aa069c3a68b19164616c41724037805a08acb3a8bd4805b011403e80c106ee00b409680af006e11341de806722be22ec46287e310d22aac06296df194503161bb802d025a00dc5d2837700a2107c23d802d077a04b40578037089a457c45d93b30e6a338a060c03701ad02be1bb802d025a00dc028804506be0ef42c0895680fb189c028403780a2011431380af0be617c403e803706ee00b40338a4307aa2aac42f9375276e30a2057c04500a2189c1bb802d077a182430e88c510d222ec3f1806709360e6c0ba88b9200603a407180ed00fa00dc022855900a2) (q (ReplayFast.packedGroup 6 0x1b1c9824125824a32f209cc2310042062c4f78139121e22840c2418b839600220c2d7170c3105de016817682fb53b46b2416187d6557209ccce1058e338a094c1551d1d018624d8de080130184004812880c301841158021001232c207ac1e102c20762030c009182d01760f4817d00c1002607a8009027201720bbca471acd04e607085f30f75017607a81b1004208dc016805d019232fa09ac185038903d600480f5031603843068495042e4dd442f802d29da2fea098c60d130504be18f8dde8253067c73e8b3b1d0900f601e8bfa81e317bc18f405d80ba2e94b7d87e310c222ec09480f1074e53b2094cc8715be322203fc34913490106235886c807b093c5de4009808201fc01e80091b2218342678e7c82271a8c201875f0ec21d042e086290d7a1c12075c0eb02f6084a03fc03d045601060048c16807b00240108cb0806f11ac24a83ff10d900ae43993691b25002607a8129005a00ac00485f30bde308401b8bec801300ac24a860d0c3a22ec46287e310d2002401e94ed005a08bc6b6403d82ee063a004c02b0c1a1874462886911761f8c24a839b02ca1eec2ac81af2e560024233817710b64d9c1f3812309fd00ae010803d005631b40208cba80bb17cc2f78b9680570084015812f18c500ae01e802d004204d4015802119660ffc03f403d805a00840988134806f18842338495117223149ba886926ca17dc00d80370969002602e802d007a27549b396fb0066044c09c80ab001106c60108c708337091418f8e18831f00b45fb8289178100de0b28036826b324462e8c8700562e4a098c0211742063c310409980420262094c021005a49d40cd8129026a06c4306861d11761f8c09841b1990a05546534135833649d40948021172a183430e88bb0fc600b452041318262361ca5a8d60826323d408d8e73026e385a094c19b004200b426a813109ae25e493a8b95026a4cc43f188bb0251066e93a80f50336183424a861d118a21a4a7692750c1a187445d87e3005a078c6b888f51c5d066e07a8021013249d4010818b02aa18cc65a861d118a1fac47a8c66825304a40cac60b0c31063e0108b8f06ae268a0c5c021174903d601080f482ef12543068467121218741cd885b118a05941f483fb10d200da04cc02d192900de24a803702ee175404c8e6c82ef073c5d340f5846203d20b3c0bf132504c60988c8504562faa098c231046e2e4a08ccc8904562fba04ac02d1ae101fe2f9823702cd019e30486a71809018624b83670c120fbc3a1819b0796171c9ec402180ce05bc010807f02ee01fc010806100ce05bc21b81192d3e20340d8818b0df203dc4b481c5004602542cc83e702622ae208cce531af6300411b839e80ff018403f812d0c12202203fc02100c200b440686090be21a9c70a402180fe0184033816f086e00b461b80211b6a3adc3d58ec680ff0184016807f023201dc6b841198c1222ca03fc0771c5d0186033816f00fe018408c81779cca063c74a411980ce10dc0b78061134e01fc01689b902325a7c40681b103161be407b8969038a008c04a859907ce216c098c237186d04660168e531c1e35ec600897b07fe08dc41a406180fe019c0b78119026201840bb818f1cae360c6e989f11cd9063eb4f81b10316106407b81c507ca16620bbc11900ce05bc03f813100c204b423885f30c12393c6c88e7d1bc2106c06482e11a4a0d1c127861927be0c0a030c80d1cde018472741318232182403f8067046e04c4b4f880d0362062c07b81c5004602542cc83e714621bb42498319149d04c62f98e571b0624f48af41198c1201fc0338437005a30945fd8c07032a17bc40684ab02ed01fe03f83b500ce05bc098818f1dd236d475b8e9500c2047477381eb023223c419f416fad3a03ec07b814d02dd063e03f83b500ce00b40108131046e088c43088670fc622849b3812302de1be44398eb682df063410c4131886e07b461b8c430c2a5a6c0c685532d3a1da430085a9088e17a407b818f2d1a1e2203fc16f0b020ed4016819500fe35c46e08d9108e20184098407f82de0654016806700fe07d4064812d06ce11d42f981e7076a16043a6860903f604c4704849705c20fbc3a18619041222e2098c12d02de06542f981e7076a16043a68067086e00b43008481276a1bdc0ef891d2c6204c20fdc3670c1229d47428de107de1d0c28e849705c2186445c88bb117a211442888830f5255f41e487650a6e1d7c13986c283eb04b40b781950be6079c1da85810e9a3b0c73e8deb09020c249da8ec10dee3aa448e81f480ff17cc3048581076a2b6c03f816503f6032410e80611c8a3b3c1f787430c3222e445d88bd114a220c3d48591286e1d7c27584dd0d3a16bc28d406195b6060c0c4807f00c108762f986091d0a186445d8883043907ee56d8183031201fc7618e7d00c31204a4293b503a601820cac067086e309460b85ef032905be1da85810e9a07ec2558609076a019c21b802d184a2fec2f7874302de17bc56d8165115e08e6ab2884a804304b40108e3a845f08dcb9588f51c55088e11b85f6843b39f474f80c90d925882107c0771ba50826422885113c2426c2118d4e83f708dc1e1413186ce125c3a181fb03ea36fc0988d4c83f7125c1b38da31a6e04c6170824f206604c20fac49706ce1824375861922424b3c45d82712b2a) (ReplayFast.packedGroup 6 0x1b24022848118622ef4394932308465504b348c0717d20fbc1a5965a80fb018c033813100c6019c004848100fa039c603407d98621ca403e8bbd2cd2037203ec08b2c365ca2033c063005a019c717406380760134024c0090076012420c8193020501260168021087e32546698ca107de0d9c5d285571082228403e403b801200b40248063007618340928f43027622cc77481359dbe04d4737413b8c1a22cc722412580c6012401d80930c1a22cc621403b80c601242f78021007601f60ca8cc880cf024c5fd4063801212040248021005a018cb1e93cf2e2e048c05f806700fa049477380092c7a048c2f78edd0e5204d44708e6d1146238c42196591a99049623785ef0d9201144c486191aa622ec4258883113614dc2e28125154e34e4b348df2824b238409288e31a8101f672185ef008a186445c88a51c76342c71c88e30fe63852033d3cf017e58f4091971709023254670846f0bde1b2402289890c3222ec441889b0a6e1714553806680c700240248063012630dc0498c410902024c2f7807d1861024e30685ef019212f2033cc792cd23142024c009004200b402480671e8638bc65f8eb7012606847574093826a395a033c009009258f4091802100ce32fc75b8eb10bda1ca409a88e11146210cb2c8e5711c634ba033c02d1c5d012601680492da20024010809302761834033822b0c3a22ec3f18907275628fa033c02100120124016809302761834b6880670d4e30ba033c021001201240168093027618340338abb1869019e0108009009200b4049813b0dc204d403384190e521e2c991932908062ef2033d6d100cd04ee09d8cd1199e284436f8c5082772e5c65b8137123232f2049d6d10126183409d84750456187445d89071c8a4df44568e3682775b445fc8bf108ee4df448788a1032a2fba049cc931726323464586090a7501260248063012604c611581551d6104965e78e628127018c02480090902024c073c419290a03761b68be8812730c461b8135180d018e0248009090200845d280632a82334c66c8729026e23b445188432cb23162031c02119a6008466c8055194101260048481004200b464a860d17f617cc115861d11761f8c08d812300c610640244063a90a091424d80a304410126016822b1c76075470a400980c636440318009005a03743b781250d9e039c02486e1144a024a073c02100c6037409280e71165049606e802d00c600846518e170be2183435340dd80c600b4092813b027a1b743ca80dd268216ac098413d824a0134004413b824a018c004804d1cf504d639483ef02e1049601680210012018c092818f0dba1e5406e93410b5e04c63708a2526b504966518e171cf639d402596252c7a4f3cb7b8e730246190439488e11132228c4228843179e596472383451a31039e304860d1951037636784de811711bc127816080c704940318009005a04c409d85ef046218342ef80e7005a46ec24a82310c1a35bc40386311ace4dd40a494fb26ca059406e8d6903aa357c55c813507ce0df4045813c8277358c4608d9c8263002409280632c4a04ec2f7815b08ce04c20adc063024a0024b12813b0bde58f49e780bf02461254118860d005a05dc6b388bb118a0134441889b10d235a49ce871b08ca1ae43f4817c827700b40ce8d631b2a17b4098412580c606c2073c495046253b203dc1932709018e0e28125005a063c031807b0bde11a4098407b8bde08c43068811092a08c4306846900f6342407387bb1212216c070834907ce0fd412294ef1c25039e0b28193101e0fd4709407b88d20942031c18f001207140928021005a026403d9627121620fc03180a10276037407387250b5a0f6c0ed89c11935039e0c7802d0012049409d80dd0dc2071403d86cf01cd04ee0168021001204940e2818f013201ecb13891110d2242c41f86cf08d2061c0c9819106fa5a0437080e719361c9424883670272197417a82fb1ec5039e39180938dba5a1a031d627121620fc367809301ba039c62883ff0e4a0d4c127806281cf589c485883f033e15a46274093ac4e2444434818703260644b52842506fa5a04370809318a2326c24880e681271c8c2d6931480f702640c78009038a0494010802d012601ec06ec1490b56154c10394fb03ba076c22480d10116056a049c021031e026400481c5024a00b40c3819106fa5a0403dccd10dc21ca40c2404dac7a4f3c320808b2d56034406e813b2c4a01342d689e9012613e428d81090b1a0b2403d41c5824a0024024802d0042063c65f82310c1a11a4b3c81c5026312541188130838b38b44038e26809305242d58c2d29f6012406880dd0ef9067e396846906a6093c1fd83870872202a0c7c0092c4a072a0c5c6091305061636e8cdf0f2a1b249ad413989225842092c139004200240929625029253ec0c29717005a27fc0c585cd092a589423489831c89062eb128ec3118238ba09cc12500120084234802d0272063c4dd818b0f1e1b84936898f05063b920c7c02d00420024092813903161e3c0c793f682735c5c4f7861d117604e444d963d0246336464a88e119a5063eb3c8469031e0a0c60e418f831e2abc758418f918a21a437d8ec0830b02fc6718cbf2c4e1b3c48688870fd2332209cc8bb120e338cb13895513c6321a092c2310012008409c96250f221b740928ce106ae)))) (q (q (ReplayFast.packedGroup 6 0x159c0cb40c780125644612409580c609140048019004a5644b928bfb2766107c22881170ac5018e00c8025012a002423e9669041a5644b9280f3009f0b9c24f847d2cd2565cb2a97250c02031c35c877b000e1bcc491806301f203f4027814d0af2185a079c60d1862301c5de87292c6623f4b94409580125954ac88bfa804b0024ac88c41001200640129591184a2e9400480192b220c147798be9185600ac070808ba9a2055c0c48183016500ae37581d127ce18fc5de4025ab225c941608ba480330024015802501aa036c46e879d040a1224ac8820327fa17ac0918019011618340798e8b1c3e025474e40f38c1a066c0c88943025e3a0a045cc85195a32bc651969112850066012800901b623742f580190f7603840ab4019804a002406d84890406048c46e85eb2b221e7406a802b003232444688cde8033002446e85eb2b2208143ce80d50116119c0b880f309260d443ad86a5003103ce00493fd091205da045c245192606a46434025982e31040158025011603cc24a860d140d022e04580f38bde3092045c02b004a119c04583050eb62fa2045c009085e2e92012cc410056022c0128c250c1a21cc45d8907146e310a012c02b011630940128245113e30aa012c08b184a2fec00485ef0f760384008802b092a1e4c45880f30c1a21cc4628869001230dc32b8bbd004a301a045c00900422e92015c0090056053cac880db11ba1e74102848904064ff42f5812302c205f40c2808b1d163a743968919031e3a42045c60d0012564406d879d040a4ff446e85eb0912080c0be81230322022c0ca956b2a6906563068e831d1a223425c408b9bbe022c6ec41919cf639cc39689191cea063e2d687950dc24d220c2c02b0012053cac893fd091205846578ca30a6232b20bece17190a388470f8e1b048a3864362860d03d2147425c888f1106241c2ad8b0c82c3053c00480db0912080c09193fd040a1e74ac8802b046205840be8cdf0116333a0bec0092b221e7410293fd0912058411888dd0bd605c40bb8ce306a2138a0bbcc790b7e32020b8ccbd18ea2b0c1a886ae82c308c46438c91192609144948c8882bb183411c8bce82b711b4afe414f829e305a0abc0a3021d053e195802b80120354620800901aa053c2f7800901aa0c1430c800901aa0c142178021117200ac9f3969f01c230ac0e88be8829312540ab4117822e21e20a2d1ab056d037e23d80de8077005401d413d88ce179a09dc233070104e60a28198826308a4a254061892a0182092c6471709047e00f8338800b1604002411b901a0a8208cc1ef05e1040e4cd8b8481cf09146e2409986ee0a7a034c3770779018e08f8374803f06bc00f404f8ed21b4a01ec1ef138d00ee00e8644805723144348c1708ce2fa4603835102710086217812c8013013c306803b004200f4004855d00c600b4015809901ce11e422d80691ad9039e5e0894317a10266015804f0c1a00ec2d780a30042002404c803d0aba018c0168bd31ade21cc45d87e32bc2048c3eb81db08320594b978d808057013c306803b0042026401e80090aba018c0168d9d1ac621ac48788a10055026602780210012120401d803d005a028c2d78d71001200f401d855d00c62f546d18d9f15be22ec3f195e12a7a048c6c18a7d03b5018e2f985ef178d013e01e81b0804300f4010804f045631c2027c03d001200ec026c55d17a900f6026803d04561834267804d007a00b4073822b0be618340278e2b00d23afa027c009009a00ec2d7803d005a039c1158103009e2b34508872500c6349a027c02d001200ec07386dd0146013401e822b0be63a9c9b488bb0fc60264b8e8423009e3c22081ce2d159a3892073c009007600b4026803d0456183407384cf09023aa476088291bd659a4027859b1a5d039e2678e2e807b039c3b7878b007616bc004855d005a4c8c29a86dd007a2fdc6108bb918463dd201ec6c7007a4a9a073c03b0012157462180090902002401d804d005a15745fd8c41184a30ac21886c917d259a40278bbd279611841ca4099845617cc306861f11761f8c08d971d024602fc0ec8a93021d013e13292090b5e013a026c04d00423382026c04d00121b7c02680990042338c5088c5881bb1e2c9aa404d8042338406e803b0012120404c846f0aba00845d28c8303ce0b841a5804d084655040dc8ca1091e0fbc1b3905d0f7e207c19f8cbe809b0084004803b0c02120404c802d0099037601d86010012120404c8021005a59a4026d63119c231649e58cbf08c21b241ca403b807601346d6409588e6201a026c04d005a1b8404a803b0e521b743c5821b26b5013606e963d0246025401d8175009a36d204ac03b0129037601d80dd012a01f401d8bd481bb00ec0d8408b91e62aea031cfa908462642024c60d04560cdc30e403b80c600ec0048021005a012423f89990dba1e2c99187b902ba037430680e70206022c12785ad2535040e237878b014616b49a0902f25360a741808d2d1a96262467d40e78f161b7401688cf0b5a4d0206ec78b192a32fc67186cf1eea3162045c8b31a5d012601680210076018c3c5804901161b8431787250e523b7a045c60d2da2391472182c7121e22840ca81190c3901f6115815480cf1b24131406380760134031806700fa310411581551db901f603380630c1a002403e85ef0126) (q (ReplayFast.packedGroup 6 0x38c5834055800a007cb0a8af5016e2c043048afd0bde4f3cb1e80d10286044403380450dc609b4579403b800a00ec003961500971b743c8801f17162cac5c486c7260a0d5c5af403b89fa176c2e78adb01fe129c0f68005016e0094003803b2c7a044403787932bd9012600282d5000a007c00480490956128402a81f32c2a180c75681c71ee6574c11d94d701f61fe43fd94d1282a1edc03a878b021a0b8c2ee81b708fe12840f68005013202dc00f804b016210a43a68463052e0b5c18580010a1a0184a4b8b7e80c302a48a491650cb645ca02ac0490033001400c801f0942026405b848103720f9c123804f16fe007c4ae80b705362dac5b88d23114222e4477884b27ce15b4ab7827901c25504a688b53292e05941b3816c809f007c5c44049800a001cb0a8049003e2dac5c48b390a662e2a024c0052c2a0e240db80b7003e4f3cb1e80bf024601245998b2303022d32024c005036e026405b801f00831e4c213864d292e504a01bc01f050e2d7a015c00505a90096173801107a5006608f80b7003e0a6c00f86a71715002604c812d15f1001e00281468007162cb7d800304a500160048005000e11f406e8009000a001cb2a80a3129e5c9400c8025045610bc2f9804f0056385424c81d51c7616b48018ffb01c2248a015c60d045617cc03e8e6303aa3ac476988730b5a5cbc45d81650fc61cec0ed4007801201042418007005600dc00c8025045600142f98ea1011e3a12020c007005600dc012860d0092006201bc019004a00240028495006e01041fa84091c2a024468b402b800e1e3c00c802504560024002809b00d200ac30680498456292a015c495006e01042048d0a800f0024002800700aa00ac04887930e62009400c822b0be6012472781d52e5e3a540b28e9f1a4a16b427b86a3267501260048005000e01540158091004a012400c402b803200ac0124055800e009400c8009000a17cc0ac801101c21eec7114049892a01041fa8a508057388c24a804107ea3852003c019004a08ac01b8129003200240028025006e0b9c24586010f261e1c3c286b90e36001c01584710c1a08ac2f9861f11761f8c41e81ff017e0c4412696371c9d00ae2d780a300910096004800500565954217871907ce253c23e93552e4a00643c5804f192a02e402a8367004a334a02acc9b1932312464f872913b2275a015c009000a10bc6588061003208dc0158009000a10bc3c78c9500aa01a620a90130705018600c802b00120014217806114a608dc05c8ca107ea28c2030c42f02b2325202ac0550aea328202ac09510c100ae0158009000a10bc658404985ce128c00886f301f203f40a683d0805700240028019046e10bc0158cbf017221cc45c88c527ce21a4a7686831992294c4248c5880570024002842f19c10096b198a590aad0086249818a800b00642f9800900565c940128245000a08ac0108069063e38ca010c49b003208ac2f981d5200603b472f4005804a0914004802100565c9464a8ce119420ef49d9841f000a131c3a6878b0a9a31641a780d6804b00ac0128049003208ac0049725014617cc37b8055063e3b1c72f85ad0936400cb9788cd02ca297cae1902e80ab08ac2f98df11ba64da424c9003117603843f18167021d012601584ab004a0124004972508fa1bdc02a8ce1194233641f785ad0a3e4bbc989834f0846316202ac6f710f64ed448e8ee7023a39941e38d42809307ac6414025803211c4004802b2e4a028c2f98581004a08ac03e81d500920cc47318123093616bcafa839a804b002401597250b021d3425580190dee01840128ca10a3e1d0c02a93430b5e334a012c6f70b020024015972508fa0064250950f276a24740dc878b07ce0314012814b026e05d2012c009011603ec07b950f0c12028c00c85f30b5e00940a6824909ce15ec38d877b0c3209a445e869d23d503162c0874d1a9a39b406282710e86052c2d792c480c300640f98c83041e077c704402b8032031c0308245005601a4711860d045617cc235875b1c8500ae00c822b041a17cc8af88bb118a1f8c434802b025d01860638061003208ac2f9812f022e0062063c009018e008407981e5029e2b04658414f818e09140048021003232c4304823704f6070a063c0c7091e053c0aa8cb12d363a520aac48f15825a6c4b4414f818e055c00c81550f26053c249825f1bf1031e3c9815702c200640b88cb1018e04a20b8c01908e2028c2f981f329da218443387e3114207f40918171034e16b4569818d03b505c66f88adf1bd5058600c84710be6062c0a741578f26055c00c82370f261bdc6f08e851d3e3a5437585ad2689055e00c8237029f18242f986f70c3222ec44d8e8511da37847478e9f0dd6237a097c061200612346f0411787fe0102079c0211929023e9de808e818f05bc74a402b803217cc004846b158200ac25984b52df64d9c122840906a202fc0918d4d0aca390a04acce31fae3252015cac129d900962d7867e8033002400c8025012a31040128019001200ac04ac78b00c74c8c9f58453130100ae00480192e4a301c01580250032018c392966f12161ea4b94878b26462ef2031c025188500ae01280190f16131c20f8bfa804b0024ac88c41012a018c01280090032564406385ef0c1a5c945f48c071856057407684b9186e00ac44a84230fee) (ReplayFast.packedGroup 6 0x145fa40a9800a34ea052c005176d027e0028d28813300146a24095800a3b22049c0051cb5023e0028d32811700146f34087800a2f8a042c0051bfd01f60028dda80f7001461c4077800a330a03ac0051c6101ce0028cda80e3001475e406faaae01d403b806f00e62b2caab827f00ea022c038807b08fa112414b82e7061a01f416684a3010a0ac43ca925f238644ec91c92650dde493a042c2ab019501f625183b529560f8427d878d28c616049278fcd245101beaab827f00ea022c038807b091211f422482e72746128c0378517062a0b3ca5583e10f1a021a039d55704fe01d404580710912112417393a3094601cc0378315059e52ac1f0807d0e7101ce565955700ea01c413f807b08fa0c7408580730f2a0c3492f913b247248a4932864b0e060212045c25b013e01ca043c07d000a2e1439c81bf247d01ce039831480f701d4aab807109120b9c9d1808700de0c5412d82cf05a2128c13f844907c252ac002851328c601ec5c287390355021e03a955700e2122423e8acb0d5a03fc575407da786064ca9340779d720c5203ac109159501cea96865f05ad01c61739583275d01be32f952c804f1dac3b6802680d711b41a68407029101a6332836080cf096424193a30d6a54da030c4472a9d01764de82fd05fe461a02ac00f0021012611485ff08da1d8c09890af1266017c42f88610e421cac35d86c5104a09043f190a9024e04cc1bd8851015a033c3e087970f32231c07483510dd209d2023c0710429003e002800f00921e3c023802907fe01544068adb00421d3499581d32695015600283ff001e3bbc70185391d79011e002800f005230f400295ef1dde011c66e4049800a01147778005009600a4024805127562444434813d1b7610bc7014049800a0ffc0248051800a30f2027c0051dc5012e0028eec80934eac488886902623372023c22927710116002800e808300146b58db92a92369a01ecf1d1e3d004e00286e1002500ee00295d0806f00147774033800a3522016c00519b900ae0028dba8053001471f4025800a39a2010c0052889007e0028e02803300147654011800a3a6a004c0051d01001e9d5933f1209001600280b7003e2dfc002800700a2007c5a480070022001400f81bd1715001e00280b7003e2dfc008878b000a007c0048007015e0ecc04c8b49000e0014008878b00120ecc23f80192a8205fc00f81030c1a1a9c0604019800a007c0038011013202dc00c96151672008403b8b5280432d4402e8b288033525c3a686e10b6204d439293468023001405b801f16fe0094003801f000a00440fb85ef06d22d4a008c009000e183400f800516d62e242f78019000a007c5b58025000e18345c48873117a1ea445f88eb11761f8c45c93e70bde01445a4894500425644008811915e22dc406595e1132621240758029024e030c58b87a50225009600280b7003e2dfc0048007003e00140579591005a00944718b6b16922d4c2f7815c804b001400380af2b22183400f8b6b17122cac58b85ef00890086010800503ed00860108007003e001459c80f116e100665958019008a143a010c005003e2dac0028007015e564400f8247009e2dc42188b2a8033007c5b58af101262caa004c005003e00245af8005003e001c05b8b7f00a22d242338b6b0bde12540c54009800a007c0398007800a007c5848021000a001c02880b7003e07b4250829b001203fc56d8067024a00f430f804911762b8c0128b3f168a241c3ac8b46801300640028021003e002405b829b000e00ac01d8b6a80570c6c1a04019800a007c00480190043001416a802b0042001400380b7003e04e41a04021800a007c5af8005003e2dac002801f016e2dfc2f78005003e00240038467000a007c0108b388057001400f8b09000a001c028801f00662d24002801f16be001405b801f005600dc5748b7b06520c1a01bc005005600dc00f8b6b000a047c00f915f11761f8c05d4037803e2b845768357066900ae00280b7003e2dfc002867b0dc6119c01b802a80772e244a18b8a806f03fc0028051016e007c00880408067001400f8037167100ae08f801f15e202dc00f829b0c3e22e445d8b6b16fe25145c58b7127ce1f8c483851d145607fc0fe8777270615140558033024e1afc3658721008d001e01d8007009600ac01ec005016e00f427e8adb0272173c160837329ae00b4a51403d800a128404c869b08fe1da4b1e95911dd6299c01e86b3144d012e002801f1612001c00280b703da1284024812d01fe2b6c01280608093001405b80550031001e015803b000a02dc02484fd01fe2b6c2e78007100a23741b9802d294658f402540498076001c0028099003e002402480b7003e16c43c786e126921c945c54049800a0264ac8843c80770014024803b05aa019e00280b709fa2b6c2e7837f00ce585475681c708fe1c341d994d700de01d403593c1010e0a942a34067800a02dc03380618f1625bc030406780ce2b6c07f81ed093e009600280b7003e00940168b4880cf001405b805586ee0154030cadb01fe127c3c581b92b2e4d5475d806080ab0ddc002801f09fa173c56d80ff03da127c05b8481004a06e402a80612a8258c40a98b1727962caa030c3731e9202942144055800a013a01dc049000a02dc00f803b16022c145758afb0c12585457a835700aa))) (q (ReplayFast.packedGroup 6 0x144c94486a30095041e0228795252103360ab93f6809b021491f40418ede00fc08693ab009a0102007c4ab001d01a63468068812f11cc3bc408d88de1a7a040c227025605ac04085b326d90206202823480bb054c093804b01c601cc456890b107e243c3d6805d023a11ec486881f0d8e01ec208836b029a113c12681070756048c38d8fa926de051406f86a30102103498d856b0d6623fa02ec0730bfe038c23b804b06ee1c942028a11025603341c783a3017602fc17d824d023e105c295805c8047025c0468022816702cc54840e581ca298204ac187012a20a40a440ed81da066408b40fd8026012a02ec0e3023a101402e40e5892a039442f886126ea011e3098495008e3c7a077c413110103b631c8407080203f2055c611092a07a42368763032e12d442f886126ea09043f18215076e05ec10f408580262baa031c11d0156049a030c47d29ba22d432f80ee807f01143c5803e809f02140a4403f80c611f49aa801f08fa1ee4012847d098a131c20f83e726aa543c99187b908a611440228051005a00a40b68019006e11e42ff83670e4a54fc07695f1025a013c2d5813f205e469c229803f02365774030411b817e02cc7f5812327a20802083c47b02d1023e2ff81b880ef002403b813d012a023c114811a81b30d0c06c40af822602bc088839f01a1040e0b5802481ff3c7436d40f382ae06ca077c83112d9039e211862281330434b13810a80f7011424f899700f603cc0df407b856a00cc15a81bf008a445c3c595db00f606dc0df9117008a1e2caed80ef0096039c014407b808a026403d8bd481ab03542028403018d0356062840d020503360f9820101aa07fa010c021218a0a6406640f38ede5512077c10301e628440a740e783e6530c50880ee81ab04ac05240ad844e530a055c0732986054a02ec05d2315029608e82270155026604c80a503160512053c4a32bcd029605880c1018e029406294650131021e07d810d01560e7c085407986ce0892036c763006d008608392b68027062c0368013008a0082032c04500f100863c881750dee06aa009c06d037e062c009802100ca004400780e701ed019601081bf0026062c036806501ee039c0084065808a1e440b781750dee059c370935e80430084032828101ed01960c58011002601b40df80a7010e08cc03240a7837e01b400980a708da0084572849301aa08ccb5180ad033a04da06ac493037e1e7c0384065810e021403240a786a2021407f40218026062c022879100da05d437b81bd261200840d4401381aa0aec46e80db0b9e004c1378151210a050441980a7079d004e0c5806d01aa58540228791030a004c21396a30b6205d437b934481ff06bc1a8814b00ca021a073cae501ce08cc03280850d8a0d440e240e788da2b9404380ad01560d4424986c507fa57ea032c5ff08da1ddc26580e71222048c434806502761a2c09c80c308261172073c5ff08da1ddc2658911025621a403280e680db048401581c7094e03fc0df81ed0cf610bc0cf82e727824f0c4b988d90d262a0c0368acb272a01440aa80f68333040c1fd80c682ab17fc01481710ecd01b602885ff004a055403680bf01ee08cc4d5406d80da0c52090c18b002206fc363847705e603fc1ab81c300a2072c3bb891110d20664b4f812102aa00142584199831606fc0cc819a839717ec03841c3838606fa0e3c18b002107163b3810a837f011401b418b808a00dc0c58051037e070e00c8071019317fc06481b8837f00ac0228d1a823711b408d41bd8dee1e4493441b98d8a23ec3ac411b93d62982010c0450f2a046c3a681750dee00849b040bd85d2034c05e8525057d050e0a1835906aa03420dbcadb01fe1284022878b03723aec26241b182260d440a4419b81ee00ac008819b004906ae98481a7834e00aa0d4c01102970d4404382330295069e1a5835700f906861a7834b0181067e27e85cf11b9066e363847709220d5c0cd419d8d8a066e1f995fa832f12547c34187808a03a209fc187027e59b203dc07b142202aa0cac8e912a506469028770831f475491881bb22c1063639180e883173dcc0c4c0450f15041603a811d01da039a033c10500cd061607b8183881600420bec0450f29050e05b80c106ae026206cc48308c627342a080d902f9022e03981130452050a042c0850d8a022a0c0c26b13f105f6224906282ef2b0423695fa800b00142b84175800a43d205ac005016905c6002821082db00149c94167800a38d20b0c0052bdd057600295ca82b30014acc4157800a36da0aac0052a11054e0028b02829f0014592414d800a31f20a5c005166905260028e00828f00145624143800a30ea09ec0051d4504e60028dcc826f00146014135800a3842099c0051ca904c60028e66825f001476b412d800a3b62094c0051b5d049e0028b9e824b001465c411f800a327208ec005191d04660028caa822f00145ac4113800a3a62088c0051ced04360028d6a821700147144103800a2d0a07ec0051c3903ee0028e3c81ef00145c240f3800a2e02078c005170503ae0028d7c81d300146dc40e3800a31aa06ec0051b41035e0028d9881a300146c540cf800a369a063c005162103160028d048187001467c40c1800a33ba05dc00518a502e60028d10816f001468f40b1800a351a057c005182102b60028c1e8157) (q (ReplayFast.packedGroup 6 0x4ada004c69d009603f40228021001200bc01c801f009e11fc03182cf082e1074211811d01ee055c36e806b00e6061c023813101f604840f4849b031e41c41b3846f23fa045411294c1017e045a035c04502ae107420b804b01fa1d8c03585eb0b7617ec9eb80d7024a042c09980bf08ee126c03c406b883a0f9c0228157009606440a08167021a0264756834b05c211dc469406387ce1a7402580450162027c36285fb00c62354054819080c70114058869d02820312027c03900420024017804f007e014407e805908f2018c05d8145018e02b40629117017201ac482890f26ea1eb40cb83b701c256ea035c04b1e1a027a031c03900420024017804f007e105c20e82cf00a201641f380fd008a01b403580630b42530c3f78135020a065a036c03f01ed0166022806c809f014400f869d008a0164027805f00db02c407e804500e6105c20e8423026203ec04080f080bf012c3638194809f03f402280c1009e03a202cc04b01fa011c0d0834b009f107421180e3021a02b40a74047809601140c3834b029100e6017804502fa04e4004817d005e0f9c010804b01fa011401c80b103623a8491c808b008e58540ce4039801200bc1f380390d72013c02880110bfe012c07e8ac100be05dc1a8814c809f197c24480db009e020a01cc0390912036c18a804fab16080a01cc17d07ce014402580fd00b22b040278039029a0d440ad404f8096499491c8351009d0166028804b01fa01f408c8113022100be0048021008a024403682cf005e3be4037847d000500be010809100960114017818700b23a841ab817d024d016607e8045005e01cc0368009208e01ec21180fb026203c4040805103120eca017c02b001201b416780210122012c3638189254e4604966831d00b24c1401787b326fe08fc999850926810246019865f008a02449e486d90d6659cc04e4091808a0244aa28002812350ecaab4009801201b4169804300c20244052830f061a096c087800301960dc412a40a5808a44449f486b3013b2674001409180c2000c1da800912ea01143c88021003e1414048818302ea4b448c19335075e0002048d32725c60c8c95f4083808a1b5c17584f080ff01142f080b080db00840194009808a5994036869d008a055c0be80cd033e4b349829181034a060c750811101a217ecb13890d110e23ac004804b2bee00c41ae870480db0084025804500c205f4038806d016e02c4362843a80db0184038817d0096011400181bf00de1b1400f930506a20042030c0452cc90086036807f0042012c1a78297008a020c030878b23010186041804b01fa01140ab804f0caa018403886c501150186173847d00c225b4189826128a5013e022804e804301fc14b806d0096011415c82af0546020c04886ff02ae0274010927b062a05f4a2981090cea529204ec297008a1994a29878b25a1024604192cd257a49e40be958b239a06ec07b803f083e1f4a03fc07f0a26247a041c04514d607e203fc513008a0a5c33286ab14d6514c036807f01ee020c3e987c702ae0274982841f02f901fe025807f02a5020e01f817d25e501fe04181bb2b164742036c0450f161552035c0510bfe03f411380a52a0e047a003c47903ce1d8c003404981fa04ac056818a808f03f40228073045a03c201ec0f70032012400f80fd005a08b40a381bf08da0584001806b0066101c259885f10c24dd401e80e100da0bcc12b8051008e012a036c16101ee03f4016822d037e11b40358033080e01b2035c00301ee0064024801f094603f40168f1d045a06fc236827f00d6104c8498165030a203a035c46d00d603f401680f7045a05840b4806d89662184483817a80d70114037404981fa00b411681bf08da000c9db937510be01ac01980490056057c014813b036a0142024c07f037d001607e802c80070044022804b0f22052c0228791037e004407f816b01fa0094002802d20fe0c74025804500060144102802b0d8e1b7498240039e3a012c236804500da03f42ff8229020204fcb6e817902e6217c430937504821f8c023800300790016025801101fe05ac0df80fd06ae00b40b8802b03d20814048805100520014024414b82960d4400f4199808a1e440cc41a9830a4b8a07fc1bf01fa0044016802501fe03da0cfc0450dba055c992415b8bf6056c025417b82f600aa0cec04525c6108401d416b81fa05aa07fc46d01fd058607e8160833756dc18a86692a59064e3c585ad2bb6064c1ed8199816a052e37b814a826f1e440a18136832f126478d418b824a038c392865082bf124c1fe815e82f7589c038414d80fa08a40a6416f844e00b20b5c15902c204620b4c0f707fa00a20afc22d10c902a639180a881074b5c0e0915c805f00bc15780828287050c02541558e4a061a0a9d15d22ee1bfc8bc4035805e00d4ac041518696007a0a5c175261105063928b2c827f3edc1ec413d90e201445759239036203bc0d341398272012a09dc02901de00ca09cc1570dba069c9824113808a044c3ac890527ce186c00440ab88d608a4b6e810110c202ac7e88128826f1b74093c1572609040e04292388027004c081802c824301cc0b58130823b036c4e5411b86aa093c0794117ae723ab40af40f3a50e045c0838045007e03ca08bc5132512145489f850b2506140c942805b022e00c433c81cc822f) (ReplayFast.packedGroup 6 0x228037001e001c000800500a205fcb0a8003004a24e40964003800600a2002c0030052001405680008007000c00080fd008a00241d0911700c212ec005805102de000401a804a8017018402283a108a6001c24180db04060e7427840098012002c02283a1222e591c03084bb004200ca004c00d000e120c0048259129210748128022800700440058007000206bc02580fd008a000c3c881b5027900460058199222e03f4006800b002206b4b2380450dee1e2c01083210185004602280110f1621c2008c00b002500360058007090600040d780fd001a005400e81f105d202cc02180110ad6068c009c6f702ea000402580450f16004c9064011800e0ba406993a30332002e0038483008a002c07c80bc80170044005800705ce000c25180a7203e0362005c007000206bc0258011010a058c00140078016001c03d8016800f00640038001035e012c0228085015d005e00c805100020014113804b003200040098051002e011478e8159042a1fbc4838953006d0066022800f1332002a00bc04502ad004624f80450741003e0038010801700ac00581510095002e02286dd02ae1bdc0ba92fe800f12ac00081af0079000607b80070012012c022800b0002055c36e817d260a4d5c380934e8003002c00080070f3a5854004804b008a05f40b386e100764d4c380935e801700040048045001608143ce848901b6585437a894b131a5294101819b0c6a1a4c34881810a36075c16d400b808a1b740ab800700ca001c0258143034e001c00486ad0005001e07b80452e4e011400080f7007e1b740ab855d0dc2059cb2e400181ee0114005972700a203f40ae800b007e0114003807b093e000407480e3281603ac086876308f20104392849906ce0fbc48295f310a252a49ba884502460b7c0678bcf02524fec2d580e70efa0594b3d93d48003000402280fb00a2012c03a80c902150006028800b000e01ec0258045000204c404980c902650006028800b0012012c1b383ef000217fc3638725012e093400780a108460b72007c04b142200ca000c00b00a20004004804b008a046c05880592cfd0006005800700f6014401f80090096011400080b104ce552c8c684da8003002c01f88b7049a03f40228073093201440ae83ef052e02842118001001e04bc00b8009008a055c36e931a802f012c02287030b5e1b74988400f87de0d9c23a85590e520f34370909705ee205a000c3ef06ce0024025915b25b24b54350803100021ed49f285d9011a1382003c0510016011400786df008a007c01f80090096068400380eb0182043413886a302aa4abc97c827d051d001e022801f007e012c0d0800905c2001c351922f00be463407d4007808a031405c80070161003e005841900c1002e0018051009603f40df800b001e0ddc008802d028e006411480e50275003e0288055037e012c0228193013601c43ac8911002200a4019886902c2006a005c009008a002c02a81930d5a04da005c045082a002c0c9825d026d002e0df8051009603f4008802d001e040411480ab005600e40b840098012002c00140098012005c16480608017009c88b8027002e002413f800b009603f4022817d027a00bc0da81a6805f002400b82c9001606a2013c017001209fc013802f008a05f409c402f802e0024162804f004e005c00482c50592002c0258051010a05f40df8f6f0051009e00b89c9005e005c00480450d1a238c24e86a9004e002c07e805d001603dc0288045044e0124043402f802e002413f804511c6014400580fd00e603c4113802f1392005a01ac01323e9005e022878b00121a340fc8069002e2a2c004868d03f2011409380090d1a002c00b8069284607e401a804b0342011c06f847b26aa4b2a023c42900f6007a01ad7091e7e03540cf4017801600243468017006a03b402386ab02fa4b8c026820b02850136026804a808f002c01a80ed002e02d40be92e2806b005c00580090d1a0614355817d25c60f040a14017806a005c1bb80090a7e05f4022800b006e1a3403486ab03f2198c0238f0b0285011e025804502064c2c079930525ca072436286c7031a139201ac0090d1a570429f817d008a00dc02582910ea202d4a92805325d24c2c900930d00d21aac0fc86810e1e16240798649260a13d411e86bb10b1005e216800b80121a3402580fd008a018c005807b04fe1aac0fc8017040a2a1402880bf00e201dc04781be802f05f40228143024d002e051806300121a3402b95b51e86106401a82911f42005c00580f4806b018c02b95b5001201a4051804701e601140c995b50832011c14b803f035e547c0ab86dd25b64584973805b006a4c04370803f008a16bc0ab86dd25d9011e00f803f009603f4023834b01c6010448293e701ae186c06e4057808a018c0c9800900d2012c02b82c900d6069c28983db009e019c02a406b8012015c14b817d00d2028c0d7810722ce00043da941500d64b9428892f280d7011404482f30271015e0be800900d2028c03181af0d1a1d447d086ab03f202d49008663260a041c8b392e925ca01fc159805725c60f5c98640638312000c01f800905961a3499192cb1eb60a4c1d98ad8809f0114244811c8013145c0044039837e014402280ef0136064c02a402f8096011404a4021803e0a5c025834f02da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38610 : (runProg 6 (evenMask 217) (s38610,get4 s38610 0) p38610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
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
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u100 (R u72 Z2069 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2074 72) 100) 104)
  have u120 := (R u104 (R u100 (R u72 Z2075 72) 100) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38610 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z6328 u80 80),(R u1 Z3 1)⟩,⟨Z696,Z4364,(R (R Z7342 u64 64) u88 88),Z696⟩,⟨Z1427,Z5132,Z1427,Z1427⟩,⟨(R u109 Z2361 109),(R Z5579 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3671,(R (R Z6490 u64 64) u88 88),(R (R Z163 u8 8) u36 36)⟩,⟨Z968,(R Z4596 u102 102),(R Z7501 u88 88),Z968⟩,⟨(R u93 Z1530 93),Z5233,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2589 49),(R (R Z5727 u103 103) u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,Z3866,Z6658,Z340⟩,⟨Z1114,Z4931,(R Z7679 u88 88),Z1114⟩,⟨(R u100 Z1847 100),(R Z5344 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2847,Z5954,Z2847,Z2847⟩⟩,⟨⟨Z536,(R (R Z4188 u63 63) u127 127),(R Z6877 u64 64),Z536⟩,⟨Z1323,(R (R Z5047 u112 112) u120 120),Z1323,Z1323⟩,⟨Z2189,Z5452,Z2189,Z2189⟩,⟨Z3201,Z6134,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3533,Z6366,(R u65 Z30 65)⟩,⟨(R Z773 u80 80),(R (R Z4417 u63 63) u127 127),(R (R Z7416 u44 44) u80 80),(R Z773 u80 80)⟩,⟨Z1453,(R (R Z5161 u102 102) u120 120),Z1453,Z1453⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z5606,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z184 72),Z3713,Z6534,(R u72 Z184 72)⟩,⟨Z994,(R Z4643 u103 103),(R Z7556 u64 64),Z994⟩,⟨(R u93 Z1582 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 Z2639 60),(R (R Z5752 u63 63) u127 127),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z455,Z4058,Z6695,Z455⟩,⟨Z1154,Z4959,Z7724,Z1154⟩,⟨(R u45 Z1885 45),(R Z5369 u120 120),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2953,Z5996,Z2953,Z2953⟩⟩,⟨⟨Z558,(R Z4235 u112 112),(R Z7080 u80 80),Z558⟩,⟨Z1349,(R Z5069 u120 120),Z1349,Z1349⟩,⟨Z2238,(R (R Z5483 u103 103) u112 112),Z2238,Z2238⟩,⟨Z3323,(R Z6186 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,Z6412,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4464,(R Z7444 u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1477 29),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2517 113),(R Z5648 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z255,Z3762,Z6563,Z255⟩,⟨Z1017,(R Z4702 u112 112),Z7599,Z1017⟩,⟨(R Z1654 u88 88),(R Z5285 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2743,(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),Z2743,Z2743⟩⟩,⟨⟨Z491,(R Z4106 u120 120),(R Z6799 u44 44),Z491⟩,⟨(R Z1197 u88 88),Z4984,(R (R Z7826 u44 44) u64 64),(R Z1197 u88 88)⟩,⟨Z1995,(R (R Z5402 u63 63) u127 127),Z1995,Z1995⟩,⟨(R u60 Z3007 60),Z6034,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z582,(R Z4294 u112 112),(R Z7200 u80 80),Z582⟩,⟨Z1374,Z5089,Z1374,Z1374⟩,⟨(R u45 Z2304 45),(R (R Z5508 u63 63) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3372,(R Z6235 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R Z6454 u88 88),(R u1 Z101 1)⟩,⟨Z927,(R (R Z4512 u63 63) u127 127),(R Z7480 u80 80),Z927⟩,⟨(R u93 Z1497 93),Z5211,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2550 113),(R Z5688 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3818,Z6596,Z300⟩,⟨(R u29 Z1044 29),Z4906,(R Z7641 u88 88),(R u29 Z1044 29)⟩,⟨(R Z1735 u36 36),(R (R (R Z5309 u63 63) u120 120) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z5853 u112 112) u120 120),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z510,Z4146,(R Z6824 u88 88),Z510⟩,⟨(R Z1226 u8 8),(R (R Z5021 u102 102) u103 103),(R Z7851 u64 64),(R Z1226 u8 8)⟩,⟨Z2156,Z5432,Z2156,Z2156⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6088,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4326,(R Z7256 u64 64),(R Z616 u80 80)⟩,⟨Z1408,Z5109,Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R (R Z5541 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,Z6280,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z6341 u80 80),(R u1 Z18 1)⟩,⟨(R Z721 u80 80),(R (R Z4368 u63 63) u127 127),Z7390,(R Z721 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5139 u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2383 45),(R (R Z5586 u63 63) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3677,Z6498,(R (R Z167 u8 8) u36 36)⟩,⟨Z979,(R (R Z4604 u102 102) u112 112),(R Z7506 u88 88),Z979⟩,⟨(R u93 Z1534 93),(R Z5239 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2603 113),(R Z5733 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3875,Z6666,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1128,(R (R Z4936 u63 63) u127 127),(R (R Z7684 u64 64) u88 88),Z1128⟩,⟨(R u100 Z1852 100),Z5350,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2865 u40 40) u64 64),Z5968,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z543,Z4196,Z6956,Z543⟩,⟨Z1330,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1330,Z1330⟩,⟨Z2209,Z5458,Z2209,Z2209⟩,⟨Z3209,Z6148,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z6380,Z35⟩,⟨Z780,Z4421,(R (R Z7422 u64 64) u80 80),Z780⟩,⟨(R Z1463 u124 124),(R Z5170 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2505 49),(R (R Z5620 u102 102) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3719,(R Z6542 u44 44),Z194⟩,⟨Z998,(R Z4655 u112 112),(R Z7565 u64 64),Z998⟩,⟨(R Z1604 u127 127),Z5262,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u100 Z2670 100),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z466,Z4066,(R Z6708 u64 64),Z466⟩,⟨Z1161,Z4964,(R Z7731 u64 64),Z1161⟩,⟨Z1930,(R (R Z5385 u102 102) u112 112),Z1930,Z1930⟩,⟨(R u60 Z2962 60),Z6008,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z562,(R (R Z4250 u63 63) u127 127),(R Z7107 u88 88),Z562⟩,⟨Z1354,Z5074,Z1354,Z1354⟩,⟨(R u100 Z2270 100),(R Z5490 u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3333,Z6194,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z6424 u44 44),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4469,(R (R Z7454 u44 44) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1485 93),Z5196,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,(R Z5658 u112 112),Z2522,Z2522⟩⟩,⟨⟨Z267,Z3771,(R Z6574 u44 44),Z267⟩,⟨Z1024,(R (R (R Z4707 u63 63) u112 112) u127 127),(R Z7622 u64 64),Z1024⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5291 u63 63) u103 103) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2750,(R (R Z5830 u103 103) u112 112),Z2750,Z2750⟩⟩,⟨⟨Z498,(R (R Z4119 u63 63) u127 127),Z6804,Z498⟩,⟨Z1203,(R (R Z4990 u63 63) u127 127),(R (R Z7831 u44 44) u64 64),Z1203⟩,⟨(R Z2001 u40 40),(R (R (R Z5411 u63 63) u112 112) u127 127),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6046,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4308,Z7209,(R Z591 u44 44)⟩,⟨Z1382,(R Z5094 u103 103),Z1382,Z1382⟩,⟨(R u45 Z2308 45),(R (R Z5520 u63 63) u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3378,(R Z6246 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R (R Z6468 u44 44) u88 88),(R u65 Z115 65)⟩,⟨Z932,Z4529,(R (R Z7485 u64 64) u80 80),Z932⟩,⟨(R u29 Z1502 29),Z5216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z5701 u63 63) u112 112) u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z317,Z3827,(R Z6634 u44 44),Z317⟩,⟨(R u93 Z1076 93),Z4915,(R (R Z7659 u64 64) u88 88),(R u93 Z1076 93)⟩,⟨(R Z1763 u102 102),Z5315,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2794,(R (R Z5862 u63 63) u127 127),Z2794,Z2794⟩⟩,⟨⟨Z517,(R Z4156 u102 102),(R Z6832 u44 44),Z517⟩,⟨Z1278,(R Z5027 u102 102),Z1278,Z1278⟩,⟨(R Z2160 u44 44),Z5437,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6094,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4334 u102 102),Z7280,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,(R (R Z5114 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R Z5557 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,(R (R Z6304 u80 80) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R (R Z6347 u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z745,(R Z4388 u102 102),(R (R Z7399 u80 80) u88 88),Z745⟩,⟨Z1440,(R Z5143 u112 112),Z1440,Z1440⟩,⟨(R u45 Z2395 45),(R Z5593 u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z175,Z3684,Z6512,Z175⟩,⟨Z985,(R Z4615 u102 102),(R (R Z7511 u64 64) u88 88),Z985⟩,⟨(R u29 Z1554 29),(R Z5243 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2613 113),(R Z5739 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z3879,Z6674,Z406⟩,⟨(R Z1142 u88 88),(R Z4947 u112 112),(R Z7713 u44 44),(R Z1142 u88 88)⟩,⟨(R u100 Z1858 100),(R Z5358 u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2901 49),Z5980,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z547,Z4210,Z6987,Z547⟩,⟨Z1335,Z5059,Z1335,Z1335⟩,⟨(R Z2214 u44 44),(R (R Z5463 u63 63) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u127 127),Z6156,(R (R (R Z3314 u112 112) u120 120) u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,Z6394,(R u1 Z39 1)⟩,⟨Z787,(R Z4435 u102 102),(R (R Z7429 u80 80) u88 88),Z787⟩,⟨(R u29 Z1469 29),(R (R Z5177 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),(R (R Z5627 u103 103) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z218,Z3737,Z6548,Z218⟩,⟨Z1002,(R (R Z4670 u63 63) u127 127),(R Z7574 u88 88),Z1002⟩,⟨(R Z1628 u64 64),(R (R Z5267 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2713 113),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z4080,(R Z6780 u80 80),Z475⟩,⟨Z1170,Z4972,Z7789,Z1170⟩,⟨Z1943,(R Z5390 u103 103),Z1943,Z1943⟩,⟨Z2990,Z6016,Z2990,Z2990⟩⟩,⟨⟨Z566,Z4256,(R Z7154 u44 44),Z566⟩,⟨Z1358,(R Z5079 u102 102),Z1358,Z1358⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5495 u120 120),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3341,(R Z6208 u44 44),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z87,Z3589,Z6434,Z87⟩,⟨Z900,Z4487,(R (R Z7468 u44 44) u80 80),Z900⟩,⟨(R u93 Z1489 93),Z5201,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),(R Z5673 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3794,Z6582,(R u72 Z275 72)⟩,⟨Z1031,(R (R (R Z4718 u63 63) u120 120) u127 127),(R Z7629 u64 64),Z1031⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5296,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2757,Z5841,Z2757,Z2757⟩⟩,⟨⟨Z502,Z4126,(R Z6811 u44 44),Z502⟩,⟨Z1210,Z5000,(R Z7839 u64 64),Z1210⟩,⟨Z2107,Z5420,Z2107,Z2107⟩,⟨(R (R Z3050 u124 124) u127 127),Z6062,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4314,(R (R Z7231 u44 44) u88 88),Z599⟩,⟨Z1389,(R Z5098 u120 120),Z1389,Z1389⟩,⟨(R u109 Z2314 109),Z5530,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z6254,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z6475 u88 88),(R u65 Z126 65)⟩,⟨Z941,Z4546,(R Z7489 u88 88),Z941⟩,⟨(R u29 Z1506 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2558 113),(R (R Z5717 u102 102) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3832,(R Z6642 u44 44),(R Z323 u8 8)⟩,⟨Z1091,(R (R Z4920 u63 63) u127 127),(R (R Z7671 u44 44) u88 88),Z1091⟩,⟨(R Z1786 u36 36),(R Z5323 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z5871 u63 63) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,Z4166,Z6839,Z522⟩,⟨(R u93 Z1292 93),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R (R Z5442 u63 63) u127 127),Z2178,Z2178⟩,⟨(R Z3179 u64 64),Z6114,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4350 u112 112),(R (R Z7295 u80 80) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1418,Z5120,Z1418,Z1418⟩,⟨(R u45 Z2332 45),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,(R Z6311 u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,(R Z6354 u88 88),(R u65 Z26 65)⟩,⟨Z750,(R Z4405 u120 120),(R Z7408 u80 80),Z750⟩,⟨Z1445,(R (R Z5157 u102 102) u103 103),Z1445,Z1445⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z5600 u103 103),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3707,Z6524,(R u100 (R u72 Z180 72) 100)⟩,⟨Z990,(R (R (R Z4620 u63 63) u102 102) u127 127),(R Z7530 u64 64),Z990⟩,⟨(R u29 Z1565 29),(R Z5250 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2617 113),(R Z5745 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4052,Z6683,(R u65 Z441 65)⟩,⟨Z1146,Z4954,(R (R Z7717 u44 44) u64 64),Z1146⟩,⟨(R u100 Z1864 100),(R Z5364 u102 102),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2942,Z5988,Z2942,Z2942⟩⟩,⟨⟨Z554,(R Z4222 u103 103),(R Z7069 u80 80),Z554⟩,⟨Z1343,(R Z5065 u103 103),Z1343,Z1343⟩,⟨Z2224,(R (R Z5476 u102 102) u112 112),Z2224,Z2224⟩,⟨Z3318,Z6172,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,(R Z6403 u88 88),(R u1 Z43 1)⟩,⟨Z796,(R Z4450 u112 112),(R (R (R Z7433 u64 64) u80 80) u88 88),Z796⟩,⟨(R u29 Z1473 29),(R (R Z5183 u112 112) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),(R (R Z5637 u63 63) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z6556,(R u65 Z232 65)⟩,⟨Z1006,(R (R Z4691 u63 63) u127 127),(R Z7581 u44 44),Z1006⟩,⟨(R Z1632 u64 64),(R (R Z5280 u102 102) u112 112),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2734,(R (R (R Z5807 u102 102) u112 112) u120 120),Z2734,Z2734⟩⟩,⟨⟨Z483,(R Z4092 u103 103),(R Z6791 u80 80),Z483⟩,⟨Z1187,(R (R Z4978 u63 63) u127 127),(R Z7819 u44 44),Z1187⟩,⟨Z1949,Z5397,Z1949,Z1949⟩,⟨(R Z2995 u124 124),Z6024,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z573,Z4262,(R (R Z7190 u80 80) u88 88),Z573⟩,⟨Z1363,(R Z5084 u120 120),Z1363,Z1363⟩,⟨(R u45 Z2300 45),(R Z5501 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3355,Z6222,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z6448 u64 64),(R u1 Z91 1)⟩,⟨Z920,Z4506,(R (R (R Z7473 u44 44) u64 64) u80 80),Z920⟩,⟨(R u93 Z1493 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),(R Z5680 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3811,Z6590,(R u72 Z285 72)⟩,⟨Z1039,(R (R Z4731 u63 63) u127 127),(R Z7637 u88 88),Z1039⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5302 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2782 u120 120),(R (R (R Z5846 u63 63) u112 112) u127 127),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z506,Z4134,(R Z6817 u64 64),Z506⟩,⟨Z1219,(R Z5007 u112 112),Z7846,Z1219⟩,⟨Z2136,(R Z5426 u112 112),Z2136,Z2136⟩,⟨(R u60 Z3061 60),(R Z6076 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4319,(R (R Z7237 u64 64) u88 88),(R Z612 u80 80)⟩,⟨Z1396,Z5104,Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z5535,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3432,Z6270,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z6484 u88 88),(R u65 Z130 65)⟩,⟨Z959,(R (R Z4551 u63 63) u127 127),Z7496,Z959⟩,⟨(R u29 Z1510 29),Z5228,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2578 49),(R (R Z5721 u102 102) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3860,(R Z6648 u44 44),(R u72 Z329 72)⟩,⟨Z1099,Z4924,(R Z7675 u88 88),Z1099⟩,⟨(R u100 Z1800 100),(R Z5335 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z5903,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z529,(R Z4176 u120 120),(R Z6865 u44 44),Z529⟩,⟨Z1311,(R (R Z5041 u63 63) u127 127),Z1311,Z1311⟩,⟨Z2185,Z5447,Z2185,Z2185⟩,⟨Z3183,Z6126,Z3183,Z3183⟩⟩,⟨⟨Z686,(R Z4356 u120 120),(R Z7332 u88 88),Z686⟩,⟨(R u60 Z1423 60),Z5125,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2336 45),(R (R Z5571 u63 63) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3470,(R (R Z6321 u44 44) u80 80),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z6330 u80 80),(R u1 Z4 1)⟩,⟨(R Z718 u80 80),(R (R Z4365 u63 63) u127 127),(R Z7352 u64 64),(R Z718 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5133 u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2362 109),(R (R (R Z5580 u63 63) u112 112) u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3672,(R (R Z6492 u64 64) u88 88),(R (R Z164 u8 8) u36 36)⟩,⟨Z970,(R Z4600 u102 102),(R Z7502 u88 88),Z970⟩,⟨(R u93 Z1531 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),(R Z5730 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,Z3868,Z6660,Z343⟩,⟨Z1116,(R Z4932 u112 112),(R Z7680 u88 88),Z1116⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5345,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2853,Z5958,Z2853,Z2853⟩⟩,⟨⟨Z539,Z4190,(R Z6880 u64 64),Z539⟩,⟨Z1327,(R Z5049 u112 112),Z1327,Z1327⟩,⟨Z2203,(R (R Z5453 u63 63) u127 127),Z2203,Z2203⟩,⟨Z3206,Z6136,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,Z6368,(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R (R Z4418 u63 63) u127 127),(R Z7417 u80 80),(R Z774 u80 80)⟩,⟨Z1456,(R Z5163 u102 102),Z1456,Z1456⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R Z5607 u63 63) u127 127),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3715,Z6535,(R u100 (R u72 Z185 72) 100)⟩,⟨Z995,(R (R (R Z4646 u63 63) u103 103) u127 127),Z7558,Z995⟩,⟨(R u93 Z1590 93),(R Z5259 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2646 60),(R (R (R Z5791 u102 102) u103 103) u112 112),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z459,Z4060,Z6696,Z459⟩,⟨Z1155,Z4960,Z7725,Z1155⟩,⟨(R u45 Z1886 45),Z5371,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u60 Z2958 60),(R Z6002 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z559,(R Z4236 u112 112),(R (R Z7081 u64 64) u80 80),Z559⟩,⟨Z1350,Z5071,Z1350,Z1350⟩,⟨Z2239,(R (R (R Z5487 u63 63) u103 103) u127 127),Z2239,Z2239⟩,⟨Z3325,(R Z6188 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,Z6414,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4466 u63 63) u127 127),(R Z7449 u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1479 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z256,Z3763,Z6564,Z256⟩,⟨Z1018,(R Z4703 u112 112),(R Z7614 u44 44),Z1018⟩,⟨(R Z1655 u80 80),(R (R Z5287 u103 103) u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2744,(R (R (R Z5816 u63 63) u102 102) u127 127),Z2744,Z2744⟩⟩,⟨⟨Z492,Z4114,Z6800,Z492⟩,⟨(R Z1198 u88 88),(R Z4986 u112 112),(R Z7828 u44 44),(R Z1198 u88 88)⟩,⟨Z1996,(R (R Z5407 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u60 Z3009 60),Z6036,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4296 u112 112),(R (R Z7201 u64 64) u80 80),(R Z588 u44 44)⟩,⟨Z1378,Z5090,Z1378,Z1378⟩,⟨(R u45 Z2305 45),Z5509,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3373,Z6238,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R Z6458 u88 88),(R u1 Z102 1)⟩,⟨Z928,(R Z4519 u102 102),(R Z7481 u80 80),Z928⟩,⟨(R u93 Z1499 93),(R Z5213 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2551 113),(R (R Z5692 u63 63) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3821,(R Z6600 u64 64),Z314⟩,⟨(R u29 Z1056 29),Z4908,(R (R Z7642 u64 64) u88 88),(R u29 Z1056 29)⟩,⟨(R Z1736 u36 36),(R (R Z5312 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2787,(R (R (R Z5856 u63 63) u112 112) u127 127),Z2787,Z2787⟩⟩,⟨⟨Z511,Z4147,(R Z6826 u88 88),Z511⟩,⟨(R Z1227 u8 8),(R Z5022 u102 102),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2157 u44 44),(R Z5434 u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6089,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z617 u80 80),Z4327,(R Z7273 u44 44),(R Z617 u80 80)⟩,⟨Z1409,(R Z5110 u112 112),Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R Z5552 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z6294 u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z6343 u80 80),(R u65 Z19 65)⟩,⟨Z722,Z4374,Z7393,Z722⟩,⟨(R u60 Z1432 60),(R Z5140 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2384 45),Z5587,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3679,Z6500,(R u72 Z172 72)⟩,⟨Z980,(R (R Z4606 u102 102) u120 120),(R Z7507 u88 88),Z980⟩,⟨(R u93 Z1535 93),Z5240,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2604 113),(R Z5734 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3876,Z6668,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1131,Z4939,(R (R Z7686 u64 64) u88 88),Z1131⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5351 u63 63) u127 127),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z5970 u80 80),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z544,Z4198,(R Z6971 u88 88),Z544⟩,⟨Z1331,(R (R Z5056 u63 63) u127 127),Z1331,Z1331⟩,⟨(R Z2210 u44 44),(R Z5459 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127),Z6150,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,Z6382,(R u1 Z36 1)⟩,⟨Z781,Z4422,(R (R Z7423 u80 80) u88 88),Z781⟩,⟨(R Z1464 u124 124),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2506 113),(R (R Z5621 u102 102) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R Z6543 u44 44),(R u1 Z195 1)⟩,⟨Z999,Z4666,(R Z7567 u88 88),Z999⟩,⟨Z1606,(R Z5263 u112 112),Z1606,Z1606⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z5796 u102 102),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z471,Z4070,(R Z6712 u64 64),Z471⟩,⟨Z1165,(R (R Z4965 u63 63) u127 127),(R Z7732 u64 64),Z1165⟩,⟨Z1931,(R (R Z5386 u102 102) u120 120),Z1931,Z1931⟩,⟨Z2964,Z6010,Z2964,Z2964⟩⟩,⟨⟨Z563,(R (R Z4251 u63 63) u127 127),(R (R Z7111 u44 44) u88 88),Z563⟩,⟨Z1355,Z5075,Z1355,Z1355⟩,⟨Z2272,Z5492,Z2272,Z2272⟩,⟨Z3335,Z6196,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,Z6426,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4470,(R Z7457 u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1486 93),Z5197,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),(R Z5659 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3773,(R Z6576 u44 44),(R Z268 u8 8)⟩,⟨Z1025,(R (R (R Z4708 u63 63) u112 112) u127 127),Z7625,Z1025⟩,⟨Z1659,Z5292,Z1659,Z1659⟩,⟨Z2751,(R (R (R (R Z5831 u63 63) u103 103) u112 112) u127 127),Z2751,Z2751⟩⟩,⟨⟨Z499,(R (R Z4120 u63 63) u127 127),(R Z6805 u64 64),Z499⟩,⟨Z1205,Z4991,(R (R Z7832 u44 44) u64 64),Z1205⟩,⟨Z2003,(R Z5413 u120 120),Z2003,Z2003⟩,⟨(R (R Z3047 u124 124) u127 127),Z6050,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z593,(R (R Z4310 u63 63) u127 127),(R Z7214 u64 64),Z593⟩,⟨Z1383,Z5095,Z1383,Z1383⟩,⟨(R u45 Z2310 45),Z5526,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3382,(R Z6247 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z6470 u88 88),(R u65 Z116 65)⟩,⟨Z933,(R Z4534 u112 112),(R Z7486 u80 80),Z933⟩,⟨(R u29 Z1503 29),(R Z5217 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2555 113),(R Z5703 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z318,Z3829,(R Z6636 u44 44),Z318⟩,⟨(R u93 Z1077 93),(R Z4916 u112 112),(R (R Z7667 u44 44) u88 88),(R u93 Z1077 93)⟩,⟨Z1765,Z5316,Z1765,Z1765⟩,⟨Z2797,(R (R Z5864 u112 112) u120 120),Z2797,Z2797⟩⟩,⟨⟨Z518,(R Z4158 u103 103),Z6833,Z518⟩,⟨(R u93 Z1281 93),(R (R (R Z5028 u63 63) u102 102) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2162 u44 44),(R Z5438 u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6096,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4336 u102 102),Z7285,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1415,Z5116,Z1415,Z1415⟩,⟨Z2329,(R (R (R Z5558 u63 63) u102 102) u127 127),Z2329,Z2329⟩,⟨Z3458,(R Z6306 u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z6348 u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z746,Z4396,(R (R Z7404 u44 44) u80 80),Z746⟩,⟨Z1441,(R Z5144 u120 120),Z1441,Z1441⟩,⟨(R u45 Z2397 45),Z5596,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u100 Z176 100),Z3686,Z6518,(R u100 Z176 100)⟩,⟨Z986,(R Z4616 u102 102),Z7516,Z986⟩,⟨(R u29 Z1555 29),Z5245,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2614 113),Z5741,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,Z6676,(R u1 Z408 1)⟩,⟨(R Z1143 u88 88),(R Z4948 u120 120),(R Z7714 u44 44),(R Z1143 u88 88)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5359 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2921 113),(R Z5982 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z4212,(R Z6991 u64 64),Z548⟩,⟨Z1337,Z5060,Z1337,Z1337⟩,⟨Z2219,(R (R Z5473 u102 102) u103 103),Z2219,Z2219⟩,⟨(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),Z6158,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z6395,(R u1 Z40 1)⟩,⟨Z789,(R Z4436 u102 102),(R (R Z7430 u80 80) u88 88),Z789⟩,⟨(R u29 Z1470 29),(R Z5179 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,Z6550,(R u65 Z221 65)⟩,⟨Z1003,(R (R Z4671 u63 63) u127 127),(R Z7575 u88 88),Z1003⟩,⟨(R Z1629 u64 64),(R (R Z5277 u102 102) u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2714 113),(R (R Z5803 u102 102) u120 120),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,(R Z4086 u102 102),(R (R Z6781 u80 80) u88 88),Z476⟩,⟨Z1171,Z4973,(R Z7790 u64 64),Z1171⟩,⟨(R Z1945 u40 40),(R (R Z5392 u103 103) u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2991,Z6018,Z2991,Z2991⟩⟩,⟨⟨Z567,Z4257,(R Z7156 u44 44),Z567⟩,⟨Z1359,(R Z5080 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2297 45),Z5497,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,Z6210,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z6438,Z88⟩,⟨Z906,Z4490,(R (R Z7469 u44 44) u80 80),Z906⟩,⟨(R u93 Z1490 93),(R Z5203 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2527 49),(R Z5674 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3799,Z6584,(R u72 Z276 72)⟩,⟨(R Z1036 u88 88),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z7631 u64 64),(R Z1036 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5297 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2769,(R (R Z5842 u63 63) u127 127),Z2769,Z2769⟩⟩,⟨⟨Z503,Z4128,Z6812,Z503⟩,⟨Z1212,(R (R Z5001 u63 63) u127 127),(R Z7841 u64 64),Z1212⟩,⟨(R u109 Z2110 109),(R Z5423 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3051 u127 127),Z6066,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z601,Z4316,(R Z7232 u88 88),Z601⟩,⟨Z1391,Z5100,Z1391,Z1391⟩,⟨(R u109 Z2315 109),(R (R Z5531 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,Z6255,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z6478 u88 88),(R u65 Z127 65)⟩,⟨Z954,Z4547,Z7490,Z954⟩,⟨(R u29 Z1507 29),Z5224,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2575,(R Z5718 u102 102),Z2575,Z2575⟩⟩,⟨⟨(R Z324 u8 8),Z3854,(R Z6644 u44 44),(R Z324 u8 8)⟩,⟨Z1095,Z4921,(R (R (R Z7672 u44 44) u64 64) u88 88),Z1095⟩,⟨(R Z1788 u36 36),Z5325,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2835 u120 120) u127 127),Z5875,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z524,(R Z4170 u112 112),Z6846,Z524⟩,⟨(R u93 Z1293 93),Z5036,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z5443,Z2182,Z2182⟩,⟨(R Z3180 u64 64),Z6118,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,(R Z4351 u112 112),(R (R Z7300 u44 44) u80 80),Z671⟩,⟨Z1419,Z5121,Z1419,Z1419⟩,⟨(R u45 Z2333 45),Z5566,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,(R Z6313 u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R Z6356 u88 88),(R u65 Z27 65)⟩,⟨Z767,(R Z4406 u120 120),(R (R Z7410 u64 64) u80 80),Z767⟩,⟨Z1447,(R Z5158 u102 102),Z1447,Z1447⟩,⟨(R (R Z2457 u40 40) u44 44),Z5601,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩⟩,⟨⟨Z181,Z3708,Z6527,Z181⟩,⟨Z991,(R Z4627 u103 103),(R (R Z7551 u44 44) u64 64),Z991⟩,⟨(R u29 Z1567 29),Z5251,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2626,(R (R (R Z5746 u63 63) u112 112) u127 127),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z4054,Z6690,(R u65 Z446 65)⟩,⟨(R Z1147 u88 88),Z4955,Z7718,(R Z1147 u88 88)⟩,⟨(R u100 Z1868 100),(R Z5365 u103 103),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2946,Z5990,Z2946,Z2946⟩⟩,⟨⟨Z555,(R Z4224 u103 103),(R (R Z7070 u80 80) u88 88),Z555⟩,⟨Z1344,Z5066,Z1344,Z1344⟩,⟨Z2225,(R (R Z5477 u102 102) u120 120),Z2225,Z2225⟩,⟨Z3319,Z6178,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R Z6404 u88 88),(R u1 Z44 1)⟩,⟨(R Z798 u8 8),(R Z4451 u112 112),(R Z7438 u80 80),(R Z798 u8 8)⟩,⟨(R u29 Z1474 29),(R Z5185 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),(R (R Z5642 u63 63) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,Z6558,(R u65 Z233 65)⟩,⟨Z1007,(R (R Z4692 u63 63) u127 127),Z7582,Z1007⟩,⟨Z1639,(R (R Z5281 u102 102) u120 120),Z1639,Z1639⟩,⟨Z2736,(R (R Z5809 u102 102) u112 112),Z2736,Z2736⟩⟩,⟨⟨Z486,(R Z4102 u112 112),(R (R Z6792 u64 64) u80 80),Z486⟩,⟨Z1193,Z4979,(R (R Z7822 u44 44) u64 64),Z1193⟩,⟨Z1989,(R Z5398 u112 112),Z1989,Z1989⟩,⟨(R Z2996 u124 124),(R Z6026 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z576,Z4266,(R (R Z7195 u44 44) u80 80),Z576⟩,⟨Z1368,Z5086,Z1368,Z1368⟩,⟨(R u45 Z2301 45),(R (R (R Z5502 u63 63) u112 112) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,Z6228,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R Z6450 u88 88),(R u1 Z92 1)⟩,⟨Z921,Z4507,(R Z7475 u80 80),Z921⟩,⟨(R u93 Z1494 93),Z5208,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2531 49),(R (R Z5682 u103 103) u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3813,Z6592,(R u72 Z287 72)⟩,⟨(R Z1040 u88 88),(R (R Z4732 u63 63) u127 127),(R Z7638 u88 88),(R Z1040 u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5305 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z5848 u120 120),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z507,Z4136,(R Z6818 u88 88),Z507⟩,⟨(R Z1222 u8 8),(R Z5008 u120 120),(R Z7847 u64 64),(R Z1222 u8 8)⟩,⟨Z2144,Z5429,Z2144,Z2144⟩,⟨(R u60 Z3067 60),Z6078,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4321,(R Z7241 u44 44),(R Z613 u80 80)⟩,⟨Z1400,(R Z5106 u102 102),Z1400,Z1400⟩,⟨(R u109 Z2319 109),(R Z5537 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,Z6272,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3645,(R Z6486 u88 88),Z139⟩,⟨Z960,(R (R Z4552 u63 63) u127 127),Z7497,Z960⟩,⟨(R u93 Z1527 93),Z5229,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),(R Z5723 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3861,(R (R Z6652 u44 44) u64 64),(R u72 Z331 72)⟩,⟨Z1107,Z4926,(R Z7676 u88 88),Z1107⟩,⟨(R Z1817 u103 103),Z5338,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z5935,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z530,Z4182,(R (R Z6868 u44 44) u64 64),Z530⟩,⟨Z1317,(R Z5043 u120 120),Z1317,Z1317⟩,⟨Z2186,Z5448,Z2186,Z2186⟩,⟨Z3195,Z6130,Z3195,Z3195⟩⟩,⟨⟨Z693,Z4361,(R Z7337 u88 88),Z693⟩,⟨Z1424,(R (R Z5126 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z5575,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3471,(R (R Z6322 u44 44) u80 80),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z6334 u80 80),(R u1 Z8 1)⟩,⟨(R Z719 u80 80),(R (R Z4366 u63 63) u127 127),(R Z7377 u44 44),(R Z719 u80 80)⟩,⟨(R u60 Z1429 60),Z5136,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2365 109),(R Z5582 u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z165 u36 36),Z3674,Z6494,(R Z165 u36 36)⟩,⟨Z971,(R (R Z4602 u102 102) u112 112),(R Z7503 u88 88),Z971⟩,⟨(R u93 Z1532 93),Z5236,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3873,Z6662,(R Z352 u103 103)⟩,⟨Z1117,(R Z4933 u120 120),(R (R Z7681 u64 64) u88 88),Z1117⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5347 u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z5962,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z541,Z4192,(R (R Z6945 u64 64) u80 80),Z541⟩,⟨Z1328,(R (R (R Z5050 u63 63) u112 112) u127 127),Z1328,Z1328⟩,⟨Z2204,(R Z5455 u102 102),Z2204,Z2204⟩,⟨Z3207,(R Z6142 u44 44),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R Z6374 u44 44),(R u65 Z32 65)⟩,⟨Z776,(R (R Z4419 u63 63) u127 127),(R Z7419 u80 80),Z776⟩,⟨(R Z1461 u124 124),(R (R (R Z5164 u63 63) u102 102) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2490 49),(R (R Z5617 u102 102) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3716,Z6536,(R u100 (R u72 Z186 72) 100)⟩,⟨Z996,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7559,Z996⟩,⟨(R u93 Z1591 93),(R Z5260 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2651 u36 36),(R (R (R Z5792 u102 102) u103 103) u120 120),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z460,Z4062,(R Z6700 u64 64),Z460⟩,⟨Z1158,(R Z4961 u112 112),(R Z7726 u64 64),Z1158⟩,⟨(R u109 Z1917 109),(R (R Z5372 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2959 60),(R Z6004 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z560,Z4246,(R Z7100 u44 44),Z560⟩,⟨Z1351,(R (R Z5072 u63 63) u127 127),Z1351,Z1351⟩,⟨Z2240,Z5488,Z2240,Z2240⟩,⟨Z3327,Z6190,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z6416,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4467 u63 63) u127 127),(R Z7451 u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1483 29),Z5193,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2519 113),(R (R Z5652 u63 63) u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z264,Z3764,(R Z6566 u64 64),Z264⟩,⟨Z1019,(R (R (R Z4705 u63 63) u112 112) u127 127),(R Z7616 u44 44),Z1019⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5288 u103 103) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2748,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2748,Z2748⟩⟩,⟨⟨Z496,(R (R Z4117 u63 63) u127 127),Z6801,Z496⟩,⟨(R Z1199 u88 88),(R Z4987 u120 120),(R (R Z7829 u44 44) u64 64),(R Z1199 u88 88)⟩,⟨(R Z1998 u40 40),(R (R Z5408 u112 112) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3025 u63 63),Z6038,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4298 u120 120),Z7202,(R Z589 u44 44)⟩,⟨Z1380,Z5091,Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R Z5516 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,Z6242,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,(R Z6460 u88 88),(R u1 Z103 1)⟩,⟨Z930,(R Z4521 u103 103),(R (R Z7482 u64 64) u80 80),Z930⟩,⟨Z1500,(R Z5214 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2552 113),(R (R Z5697 u63 63) u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z315,Z3823,(R Z6630 u44 44),Z315⟩,⟨Z1065,Z4910,(R (R Z7651 u64 64) u88 88),Z1065⟩,⟨Z1737,Z5313,Z1737,Z1737⟩,⟨Z2790,(R Z5858 u120 120),Z2790,Z2790⟩⟩,⟨⟨Z512,Z4148,(R Z6827 u88 88),Z512⟩,⟨Z1254,(R Z5023 u102 102),Z1254,Z1254⟩,⟨(R Z2158 u44 44),(R Z5435 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6090,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z618,Z4328,(R Z7274 u44 44),Z618⟩,⟨Z1412,(R Z5111 u120 120),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z5553 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,(R (R Z6302 u80 80) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R (R Z6345 u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z724,Z4378,(R Z7394 u64 64),Z724⟩,⟨(R u60 Z1433 60),Z5141,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2386 45),(R Z5590 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z173 72),Z3680,(R Z6508 u44 44),(R u72 Z173 72)⟩,⟨Z983,(R (R Z4608 u102 102) u120 120),(R Z7508 u88 88),Z983⟩,⟨(R u93 Z1536 93),Z5241,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2605 113),Z5736,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3877,(R Z6670 u64 64),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1139,Z4941,(R (R Z7687 u64 64) u88 88),Z1139⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5352,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2893,Z5974,Z2893,Z2893⟩⟩,⟨⟨Z545,Z4203,(R Z6976 u88 88),Z545⟩,⟨Z1332,Z5057,Z1332,Z1332⟩,⟨(R Z2211 u44 44),(R Z5460 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6154,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,Z6386,(R u1 Z37 1)⟩,⟨Z783,Z4427,(R (R (R Z7427 u44 44) u80 80) u88 88),Z783⟩,⟨(R Z1465 u124 124),(R Z5174 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2507 113),(R Z5623 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R Z6544 u44 44),(R u1 Z200 1)⟩,⟨Z1000,Z4667,(R (R Z7571 u44 44) u88 88),Z1000⟩,⟨Z1623,(R Z5264 u120 120),Z1623,Z1623⟩,⟨(R u49 Z2682 49),(R (R Z5798 u102 102) u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z4078,(R Z6747 u64 64),Z472⟩,⟨Z1167,Z4966,Z7761,Z1167⟩,⟨Z1934,(R Z5388 u102 102),Z1934,Z1934⟩,⟨Z2965,Z6012,Z2965,Z2965⟩⟩,⟨⟨Z564,(R (R Z4252 u63 63) u127 127),(R (R Z7117 u64 64) u88 88),Z564⟩,⟨Z1356,Z5076,Z1356,Z1356⟩,⟨(R u100 Z2277 100),(R (R Z5493 u63 63) u127 127),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3337,Z6198,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,Z6428,(R u65 Z70 65)⟩,⟨Z883,(R Z4478 u102 102),(R Z7459 u80 80),Z883⟩,⟨(R u93 Z1487 93),(R Z5199 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2524 49),Z5661,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3774,Z6578,(R Z269 u8 8)⟩,⟨Z1029,(R Z4714 u120 120),(R Z7626 u64 64),Z1029⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5293 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2753,Z2753⟩⟩,⟨⟨Z500,Z4122,(R Z6806 u88 88),Z500⟩,⟨Z1206,Z4996,Z7835,Z1206⟩,⟨Z2083,(R (R (R Z5414 u63 63) u120 120) u127 127),Z2083,Z2083⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6054 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z594,(R (R Z4312 u63 63) u127 127),Z7222,Z594⟩,⟨Z1384,Z5096,Z1384,Z1384⟩,⟨(R u45 Z2312 45),(R Z5527 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,(R Z6248 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z6472 u88 88),(R u65 Z117 65)⟩,⟨Z934,(R Z4535 u112 112),(R (R Z7487 u64 64) u80 80),Z934⟩,⟨(R u29 Z1504 29),(R Z5218 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3830,(R Z6638 u44 44),Z320⟩,⟨(R u93 Z1082 93),(R Z4917 u120 120),(R (R Z7668 u44 44) u88 88),(R u93 Z1082 93)⟩,⟨Z1782,(R Z5318 u102 102),Z1782,Z1782⟩,⟨(R Z2809 u63 63),(R (R (R (R Z5865 u63 63) u112 112) u120 120) u127 127),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z519,(R Z4160 u103 103),Z6834,Z519⟩,⟨(R u93 Z1286 93),(R Z5030 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,(R Z5439 u120 120),Z2176,Z2176⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6098 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4340 u103 103),Z7288,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,(R Z5118 u102 102),Z1416,Z1416⟩,⟨(R u45 Z2330 45),(R Z5560 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,(R Z6309 u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z6350,(R u65 Z24 65)⟩,⟨Z747,(R Z4402 u112 112),(R Z7405 u80 80),Z747⟩,⟨Z1442,Z5146,Z1442,Z1442⟩,⟨(R u109 Z2421 109),(R (R Z5597 u63 63) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3688,Z6520,(R u72 Z178 72)⟩,⟨Z988,(R (R (R Z4618 u63 63) u102 102) u127 127),Z7517,Z988⟩,⟨(R u29 Z1556 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2615 113),(R (R Z5742 u63 63) u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3938 u102 102),Z6680,(R u65 Z434 65)⟩,⟨(R Z1144 u88 88),Z4950,(R Z7715 u44 44),(R Z1144 u88 88)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5361,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2928 113),(R Z5984 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R Z4218 u102 102),(R Z7000 u64 64),Z550⟩,⟨Z1341,Z5062,Z1341,Z1341⟩,⟨Z2222,(R Z5474 u102 102),Z2222,Z2222⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z6162,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R Z6398 u64 64),(R u1 Z41 1)⟩,⟨Z790,Z4442,(R (R Z7431 u80 80) u88 88),Z790⟩,⟨(R u29 Z1471 29),Z5181,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2511 113),(R Z5633 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,Z6552,(R u65 Z226 65)⟩,⟨Z1004,(R (R Z4672 u63 63) u127 127),(R Z7576 u88 88),Z1004⟩,⟨(R Z1630 u64 64),(R Z5278 u102 102),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2720 113),(R Z5805 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z477,(R Z4087 u102 102),(R Z6787 u80 80),Z477⟩,⟨Z1172,(R Z4974 u112 112),(R Z7793 u64 64),Z1172⟩,⟨(R Z1946 u40 40),(R (R Z5393 u103 103) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2993 u124 124),Z6020,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z568,Z4258,Z7165,Z568⟩,⟨Z1360,Z5081,Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R (R Z5498 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,Z6212,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,Z6442,(R u1 Z89 1)⟩,⟨Z907,(R Z4494 u112 112),(R (R Z7470 u44 44) u80 80),Z907⟩,⟨(R u93 Z1491 93),(R Z5204 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2528 49),(R (R Z5675 u102 102) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3800,Z6586,Z281⟩,⟨(R Z1037 u88 88),(R (R (R Z4720 u63 63) u120 120) u127 127),(R Z7633 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5299 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2778,(R (R Z5843 u112 112) u120 120),Z2778,Z2778⟩⟩,⟨⟨Z504,Z4130,Z6813,Z504⟩,⟨Z1214,(R Z5004 u103 103),Z7844,Z1214⟩,⟨(R u109 Z2116 109),Z5424,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3054 60),Z6068,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z605,Z4317,(R Z7233 u88 88),Z605⟩,⟨Z1394,(R (R Z5101 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R Z5533 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3424,Z6256,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z6479 u88 88),(R u65 Z128 65)⟩,⟨Z955,(R (R Z4549 u63 63) u127 127),(R Z7494 u44 44),Z955⟩,⟨(R u29 Z1508 29),(R Z5226 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2576 49),(R Z5719 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3855,(R Z6646 u44 44),(R Z325 u8 8)⟩,⟨Z1096,Z4922,(R Z7673 u88 88),Z1096⟩,⟨(R Z1789 u36 36),(R (R Z5326 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2836 u103 103) u120 120),Z5879,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z525,(R Z4172 u112 112),(R Z6849 u44 44),Z525⟩,⟨Z1304,(R Z5038 u120 120),Z1304,Z1304⟩,⟨Z2183,(R Z5445 u102 102),Z2183,Z2183⟩,⟨(R Z3181 u64 64),Z6120,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z682,(R Z4353 u120 120),(R (R Z7306 u64 64) u80 80),Z682⟩,⟨(R u60 Z1420 60),(R Z5122 u112 112),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2334 45),(R Z5567 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R Z6315 u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3530,Z6358,(R u65 Z28 65)⟩,⟨(R Z771 u80 80),(R Z4408 u120 120),(R (R Z7411 u80 80) u88 88),(R Z771 u80 80)⟩,⟨Z1450,(R Z5159 u102 102),Z1450,Z1450⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z5603 u112 112),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u100 Z182 100),Z3710,Z6528,(R u100 Z182 100)⟩,⟨Z992,(R Z4628 u103 103),Z7553,Z992⟩,⟨(R u93 Z1580 93),(R Z5253 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,(R Z5748 u120 120),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z4055,Z6692,(R u65 Z447 65)⟩,⟨Z1148,(R Z4957 u102 102),Z7719,Z1148⟩,⟨(R u45 Z1873 45),Z5366,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2947 60),Z5992,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z556,Z4227,(R (R Z7075 u44 44) u80 80),Z556⟩,⟨Z1347,Z5067,Z1347,Z1347⟩,⟨Z2235,(R Z5479 u102 102),Z2235,Z2235⟩,⟨Z3320,Z6182,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z6408,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4462,(R Z7442 u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1475 29),(R (R (R Z5186 u63 63) u112 112) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2515 113),(R Z5645 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3760,Z6560,Z244⟩,⟨Z1008,(R (R Z4694 u112 112) u120 120),Z7583,Z1008⟩,⟨Z1645,(R Z5283 u102 102),Z1645,Z1645⟩,⟨Z2737,(R (R (R (R Z5810 u63 63) u102 102) u112 112) u127 127),Z2737,Z2737⟩⟩,⟨⟨Z488,(R Z4104 u112 112),Z6793,Z488⟩,⟨(R Z1195 u88 88),Z4980,(R Z7823 u44 44),(R Z1195 u88 88)⟩,⟨Z1990,(R Z5399 u120 120),Z1990,Z1990⟩,⟨(R Z2998 u124 124),(R Z6028 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z577,(R Z4278 u102 102),(R Z7197 u80 80),Z577⟩,⟨Z1369,(R (R Z5087 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u45 Z2302 45),(R Z5504 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3359,(R Z6232 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R Z6451 u88 88),(R u1 Z99 1)⟩,⟨Z923,(R (R Z4510 u63 63) u127 127),(R Z7477 u80 80),Z923⟩,⟨(R u93 Z1495 93),Z5209,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2532 49),(R (R Z5683 u103 103) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3816,Z6594,Z290⟩,⟨(R Z1041 u88 88),Z4904,(R Z7639 u88 88),(R Z1041 u88 88)⟩,⟨Z1712,(R (R (R Z5306 u63 63) u112 112) u127 127),Z1712,Z1712⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R (R Z5849 u63 63) u120 120) u127 127),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z508,Z4138,(R (R Z6822 u44 44) u88 88),Z508⟩,⟨(R Z1224 u8 8),Z5010,(R Z7848 u64 64),(R Z1224 u8 8)⟩,⟨Z2145,(R (R Z5430 u63 63) u127 127),Z2145,Z2145⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6082,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4322,Z7243,(R Z614 u80 80)⟩,⟨Z1406,(R Z5107 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R Z5538 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,Z6274,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z6488 u88 88),Z141⟩,⟨Z962,(R (R Z4592 u102 102) u103 103),Z7498,Z962⟩,⟨(R u93 Z1528 93),(R Z5230 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3863,Z6654,(R u72 Z332 72)⟩,⟨Z1108,(R Z4928 u102 102),(R (R Z7677 u64 64) u88 88),Z1108⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5339 u63 63) u127 127),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2841,Z5939,Z2841,Z2841⟩⟩,⟨⟨Z531,(R (R Z4186 u63 63) u127 127),(R Z6873 u64 64),Z531⟩,⟨Z1321,Z5045,Z1321,Z1321⟩,⟨Z2187,(R Z5449 u112 112),Z2187,Z2187⟩,⟨Z3197,Z6131,Z3197,Z3197⟩⟩,⟨⟨Z694,Z4362,(R Z7338 u88 88),Z694⟩,⟨Z1425,Z5127,Z1425,Z1425⟩,⟨(R u45 Z2338 45),(R (R Z5576 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3472,(R (R Z6323 u44 44) u80 80),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R Z6335 u80 80),(R u1 Z11 1)⟩,⟨(R Z720 u80 80),(R (R Z4367 u63 63) u127 127),(R Z7381 u44 44),(R Z720 u80 80)⟩,⟨Z1430,(R (R Z5137 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2382,(R (R (R Z5583 u63 63) u120 120) u127 127),Z2382,Z2382⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3675,Z6496,(R (R Z166 u8 8) u36 36)⟩,⟨Z972,(R (R Z4603 u102 102) u112 112),(R (R Z7505 u44 44) u88 88),Z972⟩,⟨(R u93 Z1533 93),(R Z5238 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),Z5732,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3874,Z6664,(R u72 Z380 72)⟩,⟨Z1119,Z4935,(R Z7683 u88 88),Z1119⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5348 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z5966,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z542,Z4194,Z6948,Z542⟩,⟨Z1329,(R Z5052 u120 120),Z1329,Z1329⟩,⟨Z2207,Z5457,Z2207,Z2207⟩,⟨Z3208,Z6146,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z6378,(R u65 Z34 65)⟩,⟨Z778,(R (R Z4420 u63 63) u127 127),(R Z7421 u80 80),Z778⟩,⟨(R Z1462 u124 124),(R (R Z5168 u103 103) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2493 49),(R Z5618 u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3718,(R Z6541 u44 44),(R u100 Z187 100)⟩,⟨Z997,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7560 u64 64),Z997⟩,⟨(R u93 Z1593 93),Z5261,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u100 Z2664 100),(R (R Z5794 u102 102) u103 103),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z465,Z4065,Z6704,Z465⟩,⟨Z1160,(R Z4962 u120 120),(R Z7729 u64 64),Z1160⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5382 u102 102) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u60 Z2961 60),Z6006,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z561,Z4247,(R Z7106 u64 64),Z561⟩,⟨Z1353,Z5073,Z1353,Z1353⟩,⟨Z2241,(R Z5489 u112 112),Z2241,Z2241⟩,⟨Z3328,Z6192,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R Z6422 u44 44),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4468 u63 63) u127 127),(R (R Z7452 u64 64) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1484 93),Z5194,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),(R Z5654 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z265,Z3765,(R Z6568 u64 64),Z265⟩,⟨Z1023,(R (R (R Z4706 u63 63) u112 112) u127 127),(R (R Z7617 u44 44) u64 64),Z1023⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5290 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2749,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2749,Z2749⟩⟩,⟨⟨Z497,(R (R Z4118 u63 63) u127 127),Z6803,Z497⟩,⟨Z1202,Z4989,(R Z7830 u44 44),Z1202⟩,⟨(R Z1999 u40 40),(R Z5410 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3045,(R Z6042 u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z590 u44 44),Z4306,(R Z7203 u88 88),(R Z590 u44 44)⟩,⟨Z1381,(R Z5093 u102 102),Z1381,Z1381⟩,⟨(R u45 Z2307 45),Z5519,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3376,Z6244,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R (R Z6466 u44 44) u88 88),(R u1 Z104 1)⟩,⟨Z931,Z4527,(R Z7484 u80 80),Z931⟩,⟨(R u29 Z1501 29),Z5215,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2553 113),(R Z5700 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z316,Z3826,(R Z6632 u44 44),Z316⟩,⟨(R u93 Z1070 93),(R Z4912 u102 102),(R Z7655 u88 88),(R u93 Z1070 93)⟩,⟨(R u100 Z1753 100),Z5314,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2793,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2793,Z2793⟩⟩,⟨⟨Z513,(R Z4154 u102 102),(R (R Z6828 u64 64) u88 88),Z513⟩,⟨(R u29 Z1255 29),(R (R Z5025 u102 102) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),Z5436,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6092,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4333 u102 102),(R (R Z7277 u44 44) u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,Z5113,Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R Z5554 u102 102) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R (R Z6303 u80 80) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R (R Z6346 u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z729,(R Z4386 u102 102),(R Z7398 u80 80),Z729⟩,⟨Z1434,Z5142,Z1434,Z1434⟩,⟨(R u45 Z2393 45),Z5592,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3682,Z6510,(R u100 (R u72 Z174 72) 100)⟩,⟨Z984,(R Z4614 u102 102),(R Z7509 u88 88),Z984⟩,⟨Z1553,(R Z5242 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2612 113),(R (R Z5737 u63 63) u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3878,(R Z6672 u64 64),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1140,Z4946,(R Z7698 u44 44),Z1140⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5355 u103 103),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2895 49),Z5978,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z546,Z4206,(R Z6979 u88 88),Z546⟩,⟨Z1333,Z5058,Z1333,Z1333⟩,⟨(R Z2212 u44 44),Z5462,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u127 127),Z6155,(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,Z6390,(R u1 Z38 1)⟩,⟨Z784,(R Z4434 u102 102),(R (R Z7428 u80 80) u88 88),Z784⟩,⟨(R u29 Z1468 29),Z5176,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,Z6546,(R u1 Z201 1)⟩,⟨Z1001,Z4668,(R Z7572 u88 88),Z1001⟩,⟨Z1627,Z5266,Z1627,Z1627⟩,⟨(R u113 Z2708 113),(R Z5800 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z473,Z4079,(R Z6757 u44 44),Z473⟩,⟨Z1169,Z4967,(R Z7765 u64 64),Z1169⟩,⟨Z1942,(R (R (R Z5389 u63 63) u102 102) u127 127),Z1942,Z1942⟩,⟨Z2979,Z6014,Z2979,Z2979⟩⟩,⟨⟨Z565,Z4254,(R Z7152 u44 44),Z565⟩,⟨Z1357,Z5077,Z1357,Z1357⟩,⟨(R u100 Z2283 100),(R Z5494 u112 112),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3339,(R Z6206 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z6430,(R u65 Z71 65)⟩,⟨Z894,(R Z4479 u102 102),(R (R Z7460 u64 64) u80 80),Z894⟩,⟨(R u93 Z1488 93),(R Z5200 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2525 49),(R (R Z5662 u63 63) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3793,Z6580,(R Z270 u8 8)⟩,⟨Z1030,(R Z4716 u120 120),Z7628,Z1030⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5294 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2754,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2754,Z2754⟩⟩,⟨⟨Z501,Z4124,Z6807,Z501⟩,⟨Z1208,(R Z4997 u112 112),(R Z7836 u64 64),Z1208⟩,⟨(R u45 Z2084 45),(R (R Z5417 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3049 u124 124),Z6058,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z595,Z4313,Z7224,Z595⟩,⟨Z1385,(R Z5097 u112 112),Z1385,Z1385⟩,⟨(R u109 Z2313 109),(R Z5528 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,Z6252,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z6474 u88 88),(R u65 Z125 65)⟩,⟨Z936,(R Z4538 u120 120),(R (R Z7488 u64 64) u80 80),Z936⟩,⟨(R u29 Z1505 29),Z5220,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),(R (R Z5707 u63 63) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3831,(R Z6640 u44 44),(R Z321 u8 8)⟩,⟨(R u93 Z1083 93),Z4919,(R (R Z7669 u44 44) u88 88),(R u93 Z1083 93)⟩,⟨Z1783,(R Z5322 u112 112),Z1783,Z1783⟩,⟨Z2810,(R (R (R Z5868 u63 63) u112 112) u127 127),Z2810,Z2810⟩⟩,⟨⟨Z521,Z4164,(R Z6838 u64 64),Z521⟩,⟨(R u93 Z1287 93),(R Z5034 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,Z5441,Z2177,Z2177⟩,⟨Z3158,Z6102,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4343,(R Z7291 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1417 60),(R Z5119 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),(R Z5564 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,(R Z6310 u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,Z6352,(R u65 Z25 65)⟩,⟨Z748,(R Z4403 u112 112),(R Z7406 u80 80),Z748⟩,⟨Z1444,(R (R Z5147 u63 63) u127 127),Z1444,Z1444⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),(R Z5599 u102 102),(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩⟩,⟨⟨(R u72 Z179 72),Z3704,Z6523,(R u72 Z179 72)⟩,⟨Z989,(R (R (R Z4619 u63 63) u102 102) u127 127),Z7518,Z989⟩,⟨(R u29 Z1564 29),Z5247,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2616 113),(R (R Z5743 u112 112) u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4050,Z6681,(R u65 Z440 65)⟩,⟨(R Z1145 u88 88),(R (R Z4951 u63 63) u127 127),(R Z7716 u44 44),(R Z1145 u88 88)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5362 u63 63) u127 127),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2939 113),Z5986,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,(R Z4219 u102 102),Z7029,Z551⟩,⟨Z1342,(R Z5064 u102 102),Z1342,Z1342⟩,⟨Z2223,(R Z5475 u102 102),Z2223,Z2223⟩,⟨Z3317,Z6170,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R Z6402 u88 88),(R u1 Z42 1)⟩,⟨Z793,Z4444,(R (R Z7432 u80 80) u88 88),Z793⟩,⟨(R u29 Z1472 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2512 113),(R Z5634 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z6554,(R u65 Z227 65)⟩,⟨Z1005,(R (R Z4690 u63 63) u127 127),(R (R Z7577 u64 64) u88 88),Z1005⟩,⟨(R Z1631 u64 64),(R Z5279 u102 102),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2731,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2731,Z2731⟩⟩,⟨⟨Z478,(R Z4088 u102 102),(R Z6789 u80 80),Z478⟩,⟨Z1173,Z4977,(R Z7818 u44 44),Z1173⟩,⟨(R Z1948 u40 40),(R (R (R Z5396 u63 63) u103 103) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2994 u124 124),Z6022,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z570,Z4260,(R Z7169 u64 64),Z570⟩,⟨Z1362,(R Z5083 u112 112),Z1362,Z1362⟩,⟨(R u45 Z2299 45),(R (R Z5499 u112 112) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,Z6218,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,Z6444,(R u1 Z90 1)⟩,⟨Z908,(R Z4498 u120 120),(R (R Z7472 u44 44) u80 80),Z908⟩,⟨(R u93 Z1492 93),Z5206,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z5679 u63 63) u102 102) u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3810,Z6588,(R u72 Z284 72)⟩,⟨(R Z1038 u88 88),(R (R Z4730 u63 63) u127 127),(R (R Z7636 u44 44) u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5301,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z5845 u112 112),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z505,Z4132,Z6815,Z505⟩,⟨Z1216,Z5006,(R Z7845 u64 64),Z1216⟩,⟨(R u109 Z2122 109),Z5425,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3056 60),(R Z6074 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z607,Z4318,(R Z7235 u88 88),Z607⟩,⟨Z1395,Z5103,Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R Z5534 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,Z6258,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R Z6482 u88 88),(R u65 Z129 65)⟩,⟨Z957,(R (R Z4550 u63 63) u127 127),Z7495,Z957⟩,⟨(R u29 Z1509 29),(R Z5227 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2577 49),(R (R Z5720 u102 102) u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3858,(R Z6647 u44 44),(R u72 Z328 72)⟩,⟨Z1098,Z4923,(R Z7674 u88 88),Z1098⟩,⟨(R u100 Z1799 100),Z5334,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z5899,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z528,(R Z4174 u120 120),(R Z6864 u44 44),Z528⟩,⟨Z1307,Z5040,Z1307,Z1307⟩,⟨Z2184,(R Z5446 u103 103),Z2184,Z2184⟩,⟨(R Z3182 u64 64),(R Z6122 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z685,(R Z4354 u120 120),(R Z7320 u88 88),Z685⟩,⟨(R u60 Z1422 60),(R Z5123 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2335 45),Z5570,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3467,(R Z6316 u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,Z6362,(R u65 Z29 65)⟩,⟨(R Z772 u80 80),Z4414,(R Z7412 u80 80),(R Z772 u80 80)⟩,⟨Z1451,(R (R Z5160 u102 102) u112 112),Z1451,Z1451⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z5604 u120 120),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩⟩,⟨⟨(R u100 Z183 100),Z3712,(R Z6532 u64 64),(R u100 Z183 100)⟩,⟨Z993,(R (R Z4636 u103 103) u120 120),Z7554,Z993⟩,⟨(R u93 Z1581 93),(R Z5254 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2637 60),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4056,Z6694,(R u65 Z452 65)⟩,⟨Z1149,(R Z4958 u103 103),(R Z7722 u64 64),Z1149⟩,⟨(R u45 Z1880 45),(R Z5368 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u60 Z2950 60),Z5994,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z557,(R Z4234 u112 112),(R Z7078 u80 80),Z557⟩,⟨Z1348,(R Z5068 u112 112),Z1348,Z1348⟩,⟨Z2237,(R (R (R Z5480 u63 63) u102 102) u127 127),Z2237,Z2237⟩,⟨Z3321,Z6184,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z6410,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4463,(R (R Z7443 u64 64) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1476 29),(R Z5188 u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z5646 u63 63) u112 112) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3761,Z6562,Z247⟩,⟨Z1009,(R (R Z4696 u112 112) u120 120),(R Z7587 u64 64),Z1009⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5284 u63 63) u102 102) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2742,(R (R Z5812 u102 102) u120 120),Z2742,Z2742⟩⟩,⟨⟨Z489,(R Z4105 u120 120),(R Z6794 u88 88),Z489⟩,⟨(R Z1196 u88 88),(R Z4982 u102 102),(R Z7825 u44 44),(R Z1196 u88 88)⟩,⟨Z1994,Z5401,Z1994,Z1994⟩,⟨Z2999,Z6030,Z2999,Z2999⟩⟩,⟨⟨Z579,(R Z4280 u102 102),(R Z7199 u80 80),Z579⟩,⟨Z1370,Z5088,Z1370,Z1370⟩,⟨(R u45 Z2303 45),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3370,(R Z6234 u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R Z6452 u88 88),(R u1 Z100 1)⟩,⟨Z926,(R (R Z4511 u63 63) u127 127),(R (R Z7478 u64 64) u80 80),Z926⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3817,Z6595,(R Z298 u102 102)⟩,⟨Z1042,Z4905,(R Z7640 u88 88),Z1042⟩,⟨Z1729,(R Z5308 u120 120),Z1729,Z1729⟩,⟨(R Z2785 u102 102),(R (R Z5852 u63 63) u127 127),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z509,Z4142,(R Z6823 u88 88),Z509⟩,⟨(R Z1225 u8 8),(R (R Z5011 u63 63) u127 127),(R Z7850 u64 64),(R Z1225 u8 8)⟩,⟨Z2146,Z5431,Z2146,Z2146⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6086,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z615,Z4323,(R Z7247 u64 64),Z615⟩,⟨Z1407,Z5108,Z1407,Z1407⟩,⟨(R u109 Z2321 109),Z5540,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,Z6278,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3651,(R (R Z6489 u64 64) u88 88),(R Z162 u8 8)⟩,⟨Z967,(R Z4595 u102 102),(R Z7500 u64 64),Z967⟩,⟨(R u93 Z1529 93),(R Z5231 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2588 49),(R Z5726 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3864,Z6656,(R u72 Z334 72)⟩,⟨Z1111,Z4930,(R Z7678 u88 88),Z1111⟩,⟨(R u100 Z1846 100),Z5341,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2844,Z5947,Z2844,Z2844⟩⟩,⟨⟨Z533,(R (R Z4187 u63 63) u127 127),Z6876,Z533⟩,⟨Z1322,(R (R Z5046 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2188,(R Z5450 u120 120),Z2188,Z2188⟩,⟨Z3198,Z6132,Z3198,Z3198⟩⟩,⟨⟨Z695,Z4363,(R Z7341 u88 88),Z695⟩,⟨(R u60 Z1426 60),Z5131,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2339 45),(R (R Z5577 u112 112) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3488,(R Z6326 u80 80),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38610 ok38610)
