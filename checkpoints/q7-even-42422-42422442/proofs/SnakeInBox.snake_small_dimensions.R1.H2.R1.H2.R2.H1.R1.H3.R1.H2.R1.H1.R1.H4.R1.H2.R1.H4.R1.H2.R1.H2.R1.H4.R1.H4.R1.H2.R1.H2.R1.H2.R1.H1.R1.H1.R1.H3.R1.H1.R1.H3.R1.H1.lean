import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s14718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 118756383326216) (lf 57349) (lf 57349)) (lf 62126769446957) (lf 1728667) (lf 3244399)) (node (node (lf 909820593553113227) (lf 129755660517446) (lf 909820593553113227) (lf 909820593553113227)) (lf 1564827) (lf 16443547813) (lf 105563585773596)) (node (lf 100615985504407) (lf 14430036103) (lf 7584194665) (lf 116561655005256)) (node (lf 99517413499013) (lf 102762089264516544363790356) (lf 3424537) (lf 972858891627593748))) (node (node (node (lf 4630618117) (lf 1044942872669356046) (lf 4630618117) (lf 4630618117)) (lf 101716973740181) (lf 6510338079) (lf 6346382602065745772560)) (node (node (lf 9961448974183116652550) (lf 8560172045895129923620) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12685058205) (lf 16040911015) (lf 117658348077086)) (node (lf 48929945346057) (lf 57729259970569) (lf 16577880243) (lf 10402881584)) (node (lf 12416508041) (lf 1761367) (lf 3227943) (lf 13288824902))) (node (node (node (lf 1006706695) (lf 7305793441184017317910) (lf 1006706695) (lf 1006706695)) (lf 65424767508519) (lf 123709958095064) (lf 105562780467216)) (node (lf 9731932296) (lf 12819292319) (lf 16175145161) (lf 105564793733166)) (node (lf 237595) (lf 1663051) (lf 135805995245751) (lf 698140415009931276)) (node (lf 11745452171) (lf 53332287348809) (lf 3440961) (lf 882796796832153638))) (node (node (node (lf 9739988966106397196292) (lf 15838576688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1405158271937314840) (lf 7315726437) (lf 100065759117336)) (node (lf 117110136316053) (lf 5704851525) (lf 1648379043718709294) (lf 8855401025763917086774)) (node (lf 10551960965571011592206) (lf 925769) (lf 141303352131776) (lf 90170355646478)) (node (lf 1433647) (lf 1008925627905638552) (lf 3424599) (lf 891820488761327684)))) (node (node (node (node (lf 1138821) (lf 9395634188) (lf 1138821) (lf 1138821)) (lf 3691421747) (lf 794717) (lf 3178869)) (node (node (lf 95117487743115) (lf 130856380121176) (lf 95117487743115) (lf 95117487743115)) (lf 855787295240175770) (lf 7986815079) (lf 131951865233436)) (node (lf 100615985488007) (lf 57729259987013) (lf 132507192107241) (lf 1638472)) (node (lf 1324087980348203014) (lf 119311307530389) (lf 3522845) (lf 738675561106538518))) (node (node (node (lf 9463472261) (lf 118757188632596) (lf 9463472261) (lf 9463472261)) (lf 101716973625493) (lf 15101321375) (lf 86871082516496)) (node (node (lf 1140973581) (lf 882806686598234160) (lf 1140973581) (lf 1140973581)) (lf 1548445) (lf 1908841) (lf 98967589650476)) (node (lf 48932092846089) (lf 57730333745161) (lf 1675403390463279156) (lf 10402988040)) (node (lf 15637880997) (lf 119311441748167) (lf 3457327) (lf 747687708499165220))) (node (node (node (lf 2617368583) (lf 134151425392676) (lf 2617368583) (lf 2617368583)) (lf 101717107859607) (lf 140752589652184) (lf 116557896908816)) (node (lf 7748434236364146507923) (lf 70922862534705) (lf 15906726059) (lf 1425454)) (node (lf 1269907) (lf 892997) (lf 135805122822326) (lf 85221546786828)) (node (lf 1417261) (lf 48933972287513) (lf 3195205) (lf 1071947981182058534))) (node (node (node (lf 9740205143287027277828) (lf 118759604551736) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 12953526455) (lf 7315693605) (lf 109961363914776)) (node (lf 6641530511650192507012) (lf 116561655931012) (lf 16175194343) (lf 1490998)) (node (lf 122056462254230) (lf 925713) (lf 3547567) (lf 108862053597198)) (node (lf 25841409253391) (lf 761939) (lf 3375457) (lf 1098986071620747332)))) (node (node (node (node (lf 1204363) (lf 393230) (lf 1204363) (lf 1204363)) (lf 12282388627) (lf 761885) (lf 3342711)) (node (node (lf 95118293049477) (lf 130857453863016) (lf 95118293049477) (lf 95118293049477)) (lf 4094074925) (lf 7986798663) (lf 95668115193886)) (node (lf 7895918115861830975622) (lf 4899528713) (lf 1153054011731837160) (lf 131955623329876)) (node (lf 12282290311) (lf 119311307415701) (lf 3178789) (lf 891797948437413910))) (node (node (node (lf 10000375941) (lf 8560172037099036901396) (lf 10000375941) (lf 10000375941)) (lf 6936804533563976614036) (lf 1843297) (lf 7822194185559232315408)) (node (node (lf 26939175837705) (lf 1071984262045827120) (lf 26939175837705) (lf 26939175837705)) (lf 4362592287) (lf 1621353597059760200) (lf 116559775957036)) (node (lf 84122774184073) (lf 128107668906183) (lf 16443662549) (lf 882790748243132424)) (node (lf 127555698213028) (lf 135804116066455) (lf 3359031) (lf 891802896575283236))) (node (node (node (lf 4765048839) (lf 108862791794726) (lf 4765048839) (lf 4765048839)) (lf 7010591510958326464662) (lf 876647) (lf 131951059927056)) (node (lf 46732801155093) (lf 11806492703664705568816) (lf 132507057873069) (lf 117659824472116)) (node (lf 10478164998020038606868) (lf 16040681671) (lf 140753864720572) (lf 972862741059141644)) (node (lf 130303739125901) (lf 119311441764505) (lf 3211591) (lf 108862053597232))) (node (node (node (lf 10268778629) (lf 108864805060676) (lf 10268778629) (lf 10268778629)) (lf 516157) (lf 15906709733) (lf 131951596797976)) (node (lf 7822230220957683957892) (lf 1630279) (lf 16040911023) (lf 8855392024062220468288)) (node (lf 1315079681447600132) (lf 16309199059) (lf 3260681) (lf 134150821412878)) (node (lf 131404458746023) (lf 1827037) (lf 3514795) (lf 1107994370387132486)))) (node (node (node (node (lf 1409359877) (lf 15972810766) (lf 1409359877) (lf 1409359877)) (lf 31339638464533) (lf 1810645) (lf 3416479)) (node (node (lf 774704907479523466) (lf 135256305746036) (lf 774704907479523466) (lf 774704907479523466)) (lf 12953559213) (lf 16577798375) (lf 100066161770526)) (node (lf 1253401) (lf 7047028805) (lf 1990771) (lf 131956428636256)) (node (lf 1035927981531652230) (lf 9003002018649834406084) (lf 3309861) (lf 11141341222))) (node (node (node (lf 13221666949) (lf 118757322850326) (lf 13221666949) (lf 13221666949)) (lf 9002857884217955877012) (lf 12987084341976450695256) (lf 7822203192758487072784)) (node (node (lf 9731932296) (lf 9002902928456405270596) (lf 9731932296) (lf 9731932296)) (lf 12953575607) (lf 16175145191) (lf 98967723868206)) (node (lf 828746454143238280) (lf 119310502109321) (lf 16443547829) (lf 1098963530357309448)) (node (lf 3154485291) (lf 9076798001593970114710) (lf 3473723) (lf 1098968479434702884))) (node (node (node (lf 11208417415) (lf 135251071254566) (lf 11208417415) (lf 11208417415)) (lf 31339772813337) (lf 1925351) (lf 8855211858086892765208)) (node (lf 117108525670547) (lf 140750441922748) (lf 16175177901) (lf 1474612)) (node (lf 990878240020267148) (lf 15973564614) (lf 70926084087873) (lf 1098963530625744908)) (node (lf 1062944631225090188) (lf 123709622493337) (lf 3244369) (lf 135250333057072))) (node (node (node (lf 13490069641) (lf 134153572876356) (lf 13490069641) (lf 13490069641)) (lf 1548467) (lf 16443613413) (lf 95667980976156)) (node (lf 47830836387863) (lf 14430052551) (lf 7584211049) (lf 117660629778496)) (node (lf 12148121765) (lf 1744981) (lf 3244303) (lf 747682760227078164)) (node (lf 130854635823274) (lf 1827027) (lf 3228009) (lf 9126920200))))) (node (node (node (node (node (lf 90117) (lf 127552476479496) (lf 90117) (lf 90117)) (lf 62125695672337) (lf 1663131) (lf 3285391)) (node (node (lf 1155085) (lf 135253218738246) (lf 1155085) (lf 1155085)) (lf 1466539) (lf 15369543845) (lf 117658213859356)) (node (lf 118208171548823) (lf 1035945575462789254) (lf 62129722695729) (lf 117661166649416)) (node (lf 125906229502117) (lf 102762974726248130400632852) (lf 3375389) (lf 1044920335634071572))) (node (node (node (lf 2483200005) (lf 1044943972181000206) (lf 2483200005) (lf 2483200005)) (lf 134702322573477) (lf 6376054815) (lf 7379400270195359711248)) (node (node (lf 1187857) (lf 8560181053094384680996) (lf 1187857) (lf 1187857)) (lf 1548469) (lf 16577781959) (lf 131951999451166)) (node (lf 31337759285257) (lf 7047159881) (lf 1108019665060905138) (lf 698134917183275016)) (node (lf 15637880999) (lf 48934106488855) (lf 3309863) (lf 15570526312))) (node (node (node (lf 1543577607) (lf 8560172038198548529174) (lf 1543577607) (lf 1543577607)) (lf 65424767508503) (lf 1153045214564942040) (lf 7822320286348798918672)) (node (lf 1543675923) (lf 12819226783) (lf 1080992019110461640) (lf 116559910174766)) (node (lf 253979) (lf 1925323) (lf 135805928259798) (lf 10403020812)) (node (lf 15772016811) (lf 53332287348761) (lf 3506497) (lf 891803996086911014))) (node (node (node (lf 9740205138888510980100) (lf 15972810800) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106115288719541) (lf 7852597349) (lf 100065759117336)) (node (lf 99516339626117) (lf 11953940565910847266820) (lf 1648379043718676526) (lf 117659958689846)) (node (lf 10551960982613777399830) (lf 598033) (lf 3162371) (lf 91269867290638)) (node (lf 26941189316623) (lf 977398781112287384) (lf 3359067) (lf 972885282054144068)))) (node (node (node (node (lf 1204357) (lf 118756651761676) (lf 1204357) (lf 1204357)) (lf 12282405043) (lf 6510321693) (lf 3277173)) (node (node (lf 86321394720901) (lf 134154915053656) (lf 86321394720901) (lf 86321394720901)) (lf 4362575925) (lf 7047274567) (lf 1277980)) (node (lf 118208171532423) (lf 40136939708425) (lf 141303419363565) (lf 117661971955796)) (node (lf 1324114368627269638) (lf 117112149942421) (lf 3359007) (lf 747682760361295894))) (node (node (node (lf 10000343173) (lf 127553281785876) (lf 10000343173) (lf 10000343173)) (lf 134702591025317) (lf 1827031) (lf 6420241635954756255760)) (node (node (lf 26939175854089) (lf 1062957271447273520) (lf 26939175854089) (lf 26939175854089)) (lf 1564735) (lf 13282160193960349040712) (lf 100067101294636)) (node (lf 10330573028832560988180) (lf 119310502125765) (lf 1675403390463148084) (lf 738675560167014408)) (node (lf 15637717129) (lf 122610110881991) (lf 3178801) (lf 90170355744804))) (node (node (node (lf 4764852231) (lf 135250937036836) (lf 4764852231) (lf 4764852231)) (lf 135802102669479) (lf 843877) (lf 8855401004873196158992)) (node (lf 1220629) (lf 11806208975238779568176) (lf 1071986469458493610) (lf 100067638165556)) (node (lf 1269899) (lf 565261) (lf 17248985325) (lf 828747552983023628)) (node (lf 26941055082509) (lf 53332287234073) (lf 3293509) (lf 1098969578946330662))) (node (node (node (lf 9731907719) (lf 127555697705016) (lf 9731907719) (lf 9731907719)) (lf 12953526453) (lf 7852564549) (lf 116558433779736)) (node (lf 7822122132367603810436) (lf 125357748953220) (lf 132507192058031) (lf 109964048269376)) (node (lf 999903581552459926) (lf 1513271053890682896) (lf 3178761) (lf 118757658394638)) (node (lf 34637770711055) (lf 761931) (lf 3408225) (lf 1107993270875504708)))) (node (node (node (node (lf 80273610948740) (lf 13153894414) (lf 80273610948740) (lf 80273610948740)) (lf 16308953267) (lf 15101305045) (lf 3449251)) (node (node (lf 6346382602072256233604) (lf 135255500439656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4094074909) (lf 7986798631) (lf 98966650126366)) (node (lf 7896026205551489900690) (lf 48933166964745) (lf 132507124990184) (lf 1736788)) (node (lf 15503515783) (lf 134704738771093) (lf 3195173) (lf 1044920335768289302))) (node (node (node (lf 11074117765) (lf 8560181044298291658772) (lf 11074117765) (lf 11074117765)) (lf 9002857885867424759972) (lf 8657838175) (lf 94567664025616)) (node (node (lf 1140957193) (lf 8707746009480191049784) (lf 1140957193) (lf 1140957193)) (lf 4228309039) (lf 1621357445551800392) (lf 131952938975276)) (node (lf 101715094462613) (lf 119310502125705) (lf 16443662517) (lf 891797947497889800)) (node (lf 127554490237064) (lf 9076798002144061571270) (lf 3211577) (lf 972867689868099620))) (node (node (node (lf 10134560903) (lf 118758396592166) (lf 10134560903) (lf 10134560903)) (lf 9076653868811560468630) (lf 942183) (lf 1179664)) (node (lf 46732801187861) (lf 11806492703664571351088) (lf 15906726061) (lf 117659824472116)) (node (lf 10478164998020038606860) (lf 16040845511) (lf 140753327849660) (lf 972854493581082636)) (node (lf 130303739076749) (lf 123709622509769) (lf 3293511) (lf 127553751547952))) (node (node (node (lf 13490004101) (lf 118760409858116) (lf 13490004101) (lf 13490004101)) (lf 499763) (lf 16443580645) (lf 1245208)) (node (lf 7822230220957885309060) (lf 1468229558448218118) (lf 1080995317913796782) (lf 116561118134336)) (node (lf 1315106070263595045) (lf 16309215443) (lf 3293449) (lf 135250333057038)) (node (lf 104465350082726) (lf 1810643) (lf 3539297) (lf 1044953871208480856)))) (node (node (node (node (lf 2483101701) (lf 16509747214) (lf 2483101701) (lf 2483101701)) (lf 64325255864357) (lf 14832803997) (lf 3383707)) (node (node (lf 774704907278172292) (lf 140753998184566) (lf 774704907278172292) (lf 774704907278172292)) (lf 12953559197) (lf 15638257863) (lf 105563719991326)) (node (lf 13745439023113) (lf 4899512329) (lf 7986913395) (lf 1835104)) (node (lf 12416508069) (lf 8117540287063797563540) (lf 3326245) (lf 1269808))) (node (node (node (lf 13221798021) (lf 127553416003606) (lf 13221798021) (lf 13221798021)) (lf 9002857885867424645268) (lf 141302345490649) (lf 95667175669776)) (node (node (lf 9731932296) (lf 9003056050843736145988) (lf 9731932296) (lf 9731932296)) (lf 12953575599) (lf 15638257865) (lf 7379517380278345973806)) (node (lf 972878684850667656) (lf 1044945627757707400) (lf 16443416757) (lf 1107970729612066824)) (node (lf 11745468587) (lf 1777753) (lf 3350935) (lf 1107975678689460260))) (node (node (node (lf 13355901063) (lf 13153894448) (lf 13355901063) (lf 13355901063)) (lf 35737953558553) (lf 1990887) (lf 94568200896536)) (node (lf 117110136283283) (lf 140750441922744) (lf 15906676909) (lf 105565330604086)) (node (lf 990895282651873428) (lf 15973728458) (lf 17248952545) (lf 1107970729880502284)) (node (lf 1062952877763674252) (lf 119311307448473) (lf 3391829) (lf 882806692436803640))) (node (node (node (lf 13490135177) (lf 135253084520516) (lf 13490135177) (lf 13490135177)) (lf 1548459) (lf 15906676933) (lf 98966515908636)) (node (lf 47832447000599) (lf 15503794375) (lf 62129856913457) (lf 123158187999296)) (node (lf 11611185285) (lf 64327403610181) (lf 3162391) (lf 85222083657748)) (node (lf 130854635823270) (lf 1827019) (lf 3309929) (lf 9127198728))))) (node (node (node (node (node (lf 1161938600137375748) (lf 135249057988616) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 11216124826914795126800) (lf 999920077649821850) (lf 3342703)) (node (node (lf 3020136461) (lf 127557845188696) (lf 3020136461) (lf 3020136461)) (lf 1466523) (lf 1892455) (lf 117658213859356)) (node (lf 100615985488019) (lf 1646665) (lf 7584194609) (lf 117661166649416)) (node (lf 1026919682631049348) (lf 102762974708232082422267924) (lf 3391773) (lf 1071941933398343700))) (node (node (node (lf 4630683653) (lf 107762072190996) (lf 4630683653) (lf 4630683653)) (lf 134702322573461) (lf 15101321431) (lf 85771570872336)) (node (node (lf 9346855575561) (lf 882796790993518630) (lf 9346855575561) (lf 9346855575561)) (lf 12684992669) (lf 16577781927) (lf 131951999451166)) (node (lf 48929945329673) (lf 5973286921) (lf 2007157) (lf 85221278072840)) (node (lf 15637733513) (lf 65426780905495) (lf 3326247) (lf 15838961772))) (node (node (node (lf 2617319431) (lf 8560181045397803286550) (lf 2617319431) (lf 2617319431)) (lf 65424633159703) (lf 140752589668572) (lf 109960827043856)) (node (lf 10134659219) (lf 864796144030826654) (lf 7449976939) (lf 117659421818926)) (node (lf 1286299) (lf 1663115) (lf 135805928259766) (lf 738675560435449868)) (node (lf 15771984011) (lf 53332287332425) (lf 3522881) (lf 972868789379727398))) (node (node (node (lf 9740205143286557491204) (lf 16509747248) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12416639157) (lf 7047258181) (lf 105563317338136)) (node (lf 117108525670533) (lf 125908377215173) (lf 16175194347) (lf 117659958689846)) (node (lf 10551960982613777399822) (lf 925793) (lf 3187075) (lf 10402267150)) (node (lf 61026184060967) (lf 1008925627905540248) (lf 3440987) (lf 1044942876092203076)))) (node (node (node (node (lf 1138823) (lf 135249326424076) (lf 1138823) (lf 1138823)) (lf 12148170899) (lf 761941) (lf 3162487)) (node (node (lf 95117487743109) (lf 135254426697816) (lf 95117487743109) (lf 95117487743109)) (lf 4362575917) (lf 7047274535) (lf 94568603549726)) (node (lf 118209782210711) (lf 5973286983) (lf 141303419363561) (lf 117661971955796)) (node (lf 1324114369164140550) (lf 121510599237781) (lf 3408159) (lf 85222217875478))) (node (node (node (lf 11074084997) (lf 135249863294996) (lf 11074084997) (lf 11074084997)) (lf 134702591025301) (lf 14967038111) (lf 6641602564839673528336)) (node (node (lf 1140973577) (lf 1071964470836232240) (lf 1140973577) (lf 1140973577)) (lf 4362592311) (lf 1621357445551800420) (lf 105564659515436)) (node (lf 10330573028832560988168) (lf 128106595147973) (lf 13724904574675183108148) (lf 747682759421771784)) (node (lf 15637880969) (lf 135804250415303) (lf 3211569) (lf 828752501791981604))) (node (node (node (lf 2617434119) (lf 11140464678) (lf 2617434119) (lf 2617434119)) (lf 135802505322647) (lf 876645) (lf 117657408552976)) (node (lf 29139004497941) (lf 11806492703664705601592) (lf 1941613) (lf 105565196386356)) (node (lf 1286173) (lf 892941) (lf 140753864851676) (lf 882790748511567884)) (node (lf 59926672416805) (lf 123709622509781) (lf 3342661) (lf 1107976778201088038))) (node (node (node (lf 110510650499207) (lf 129754720993336) (lf 110510650499207) (lf 110510650499207)) (lf 12416622745) (lf 7852564517) (lf 116558433779736)) (node (lf 7822230220957885309074) (lf 1026937276696404100) (lf 16175194287) (lf 109964048269376)) (node (lf 122058542669978) (lf 5839167571) (lf 3211529) (lf 127553751547918)) (node (lf 61026049777679) (lf 680011) (lf 3440993) (lf 1153029267149291588)))) (node (node (node (node (lf 1089541) (lf 14496235534) (lf 1089541) (lf 1089541)) (lf 16308920467) (lf 1843421) (lf 3187075)) (node (node (lf 702640716170477700) (lf 135255768875116) (lf 702640716170477700) (lf 702640716170477700)) (lf 4094009373) (lf 6912794663) (lf 8855256897381701435422)) (node (lf 7896026202252887867526) (lf 57729259986953) (lf 140753663541484) (lf 131955757547606)) (node (lf 100617059360903) (lf 121510330671253) (lf 3227941) (lf 1098963531296833558))) (node (node (node (lf 13221601413) (lf 8707836061681529323540) (lf 13221601413) (lf 13221601413)) (lf 9002857885867424759956) (lf 8657838173) (lf 94567664025616)) (node (node (lf 3288473613) (lf 8781532985775163473976) (lf 3288473613) (lf 3288473613)) (lf 4228309023) (lf 1621357445551784008) (lf 1409068)) (node (lf 119307280490633) (lf 128106595147913) (lf 134706483601589) (lf 972862740790706184)) (node (lf 127555698213000) (lf 8191327264458147414166) (lf 3277113) (lf 1044925283906158628))) (node (node (node (lf 11208302727) (lf 127554489745446) (lf 11208302727) (lf 11208302727)) (lf 1515577) (lf 1892581) (lf 8855139800492854706200)) (node (lf 99516071190675) (lf 106115624304824) (lf 16175177957) (lf 131953475846196)) (node (lf 103914386137229) (lf 130856783528134) (lf 134156258083004) (lf 1044920335097200652)) (node (lf 846771849111306380) (lf 123709622509721) (lf 3342663) (lf 130852286480432))) (node (node (node (lf 10268844169) (lf 127556503011396) (lf 10268844169) (lf 10268844169)) (lf 94905178124558540946620442) (lf 15638241477) (lf 86871887822876)) (node (lf 1237015) (lf 12027736550504451858438) (lf 1974385) (lf 116561118134336)) (node (lf 1315106069726666756) (lf 14430134419) (lf 3326217) (lf 10403086356)) (node (lf 1071961176664260774) (lf 1810635) (lf 3178857) (lf 1071975468972752984)))) (node (node (node (node (lf 4630585349) (lf 107756703318030) (lf 4630585349) (lf 4630585349)) (lf 64324987297813) (lf 1810589) (lf 6346364587667236257808)) (node (node (lf 774704907479523460) (lf 7231952429390097743908) (lf 774704907479523460) (lf 774704907479523460)) (lf 1581245) (lf 16577847527) (lf 109961766567966)) (node (lf 31337759301653) (lf 57730333745221) (lf 16577896691) (lf 1966192)) (node (lf 11208532105) (lf 9003002018649834406036) (lf 3162407) (lf 12349300792))) (node (node (node (lf 7231862348606289805445) (lf 135249997512726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1499191) (lf 141302345474265) (lf 95667175669776)) (node (node (lf 1187980) (lf 9003056051943247773766) (lf 1187980) (lf 1187980)) (lf 12953575583) (lf 16175145189) (lf 100067235512366)) (node (lf 972878684850651272) (lf 1044953874296258696) (lf 1103514964915290292) (lf 85221546508300)) (node (lf 11611234443) (lf 53332287348821) (lf 3375425) (lf 1153011674963247140))) (node (node (node (lf 13356032135) (lf 14496235568) (lf 13356032135) (lf 13356032135)) (lf 35737953542169) (lf 1990891) (lf 98966247473176)) (node (lf 99516339658901) (lf 140750441906360) (lf 1080994218402152620) (lf 105565330604086)) (node (lf 990895282651873420) (lf 15973728454) (lf 17248952513) (lf 85222217662478)) (node (lf 8707709974640019669132) (lf 123709622395033) (lf 3424597) (lf 891813891691561016))) (node (node (node (lf 1138699) (lf 118760544075846) (lf 1138699) (lf 1138699)) (lf 1548443) (lf 15906676901) (lf 100066027552796)) (node (lf 30238650327059) (lf 13490512007) (lf 70926084202545) (lf 131954281152576)) (node (lf 12148056197) (lf 48933972254741) (lf 3375385) (lf 882790749048438804)) (node (lf 35737416622125) (lf 1826971) (lf 3342697) (lf 107761266884616))))) (node (node (node (node (node (lf 1106053) (lf 9395355660) (lf 1106053) (lf 1106053)) (lf 11216124835161333678096) (lf 6510321749) (lf 3482023)) (node (node (lf 86321394720907) (lf 129756868477016) (lf 86321394720907) (lf 86321394720907)) (lf 1400987) (lf 7449944167) (lf 131951865233436)) (node (lf 118208171532435) (lf 4899528773) (lf 7584161841) (lf 131954818023496)) (node (lf 1368103) (lf 102762974726248130400518164) (lf 3440925) (lf 10403102742))) (node (node (node (lf 4630814725) (lf 108861583835156) (lf 4630814725) (lf 4630814725)) (lf 103916265447589) (lf 1843423) (lf 86871082516496)) (node (node (lf 26939175854093) (lf 7231952430489609371686) (lf 26939175854093) (lf 26939175854093)) (lf 1548461) (lf 15503777959) (lf 1294366)) (node (lf 48932092846101) (lf 7047028745) (lf 1675403390463279188) (lf 698139315229851656)) (node (lf 12416491657) (lf 103367511432038939215151174) (lf 3375405) (lf 16510050422))) (node (node (node (lf 4764803079) (lf 107763145932836) (lf 4764803079) (lf 4764803079)) (lf 93694038668630720082395158) (lf 140752589668568) (lf 116557896908816)) (node (lf 12013707411) (lf 1581121) (lf 16040960235) (lf 131953073193006)) (node (lf 1302683) (lf 614469) (lf 135805928128694) (lf 747682759690207244)) (node (lf 1053937981860438154) (lf 53332287332377) (lf 3547567) (lf 1044926383417786406))) (node (node (node (lf 9740205143287027277830) (lf 107764488110136) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 101717107974297) (lf 7047258149) (lf 109961363914776)) (node (lf 117110136348821) (lf 125358554284229) (lf 132507192090799) (lf 131953610063926)) (node (lf 104464276209814) (lf 794641) (lf 3350935) (lf 107762541953038)) (node (lf 61026184060943) (lf 1008925627771322520) (lf 3318163) (lf 1071964473856475204)))) (node (node (node (node (lf 1204359) (lf 11140382734) (lf 1204359) (lf 1204359)) (lf 16308936883) (lf 6241820701) (lf 3252619)) (node (node (lf 95118293082253) (lf 129757942218856) (lf 95118293082253) (lf 95118293082253)) (lf 4362575901) (lf 7449927719) (lf 95668115193886)) (node (lf 6715326495144419672198) (lf 7047028807) (lf 141303419347177) (lf 131955623329876)) (node (lf 12282355879) (lf 134704738771141) (lf 3440927) (lf 882790749182656534))) (node (node (node (lf 13221568645) (lf 7305793440084505690132) (lf 13221568645) (lf 13221568645)) (lf 134702322458773) (lf 1826975) (lf 7379472327789397770256)) (node (node (lf 3288473615) (lf 1062977062656868400) (lf 3288473615) (lf 3288473615)) (lf 4362592303) (lf 13282160193960349040712) (lf 105564659515436)) (node (lf 10330573028832560971784) (lf 110514274869385) (lf 1675403389523623988) (lf 828747552714588168)) (node (lf 101166211170440) (lf 119311441649815) (lf 3244337) (lf 882795697320525860))) (node (node (node (lf 4764917767) (lf 107763280150566) (lf 4764917767) (lf 4764917767)) (lf 135801968320663) (lf 942181) (lf 123154966773776)) (node (lf 46731190542357) (lf 11806492703664705601584) (lf 16175177963) (lf 105565196386356)) (node (lf 10478020865789331144716) (lf 12249124504285399777292) (lf 140753864851644) (lf 891797947766325260)) (node (lf 90673421238059478307651596) (lf 119311441764553) (lf 3162439) (lf 107762541953072))) (node (node (node (lf 9731907717) (lf 135252279214136) (lf 9731907717) (lf 9731907717)) (lf 864792845495992472) (lf 6778560549) (lf 117657945423896)) (node (lf 7822230218758660702340) (lf 125358554259588) (lf 16040943791) (lf 8265096213702441074752)) (node (lf 1351717) (lf 14430150867) (lf 3227913) (lf 130852286480398)) (node (lf 91277957943850287122169870) (lf 104576584825608356753915930) (lf 3490145) (lf 1098987171132375110)))) (node (node (node (node (lf 872488965) (lf 15570108430) (lf 872488965) (lf 872488965)) (lf 1482805) (lf 15101304989) (lf 3219847)) (node (node (lf 774698310208405636) (lf 135255903092846) (lf 774698310208405636) (lf 774698310208405636)) (lf 12953559221) (lf 16040927463) (lf 100066161770526)) (node (lf 7896026205551489900678) (lf 5973286981) (lf 140753663541480) (lf 1753174)) (node (lf 127005875364007) (lf 134704470204565) (lf 3260709) (lf 11007123492))) (node (node (node (lf 11074183301) (lf 108861718052886) (lf 11074183301) (lf 11074183301)) (lf 9002839869819446395028) (lf 8657838169) (lf 7379481334988652527632)) (node (node (lf 3288473609) (lf 9445615772429915291704) (lf 3288473609) (lf 3288473609)) (lf 4228243487) (lf 132506789404873) (lf 98967723868206)) (node (lf 119309428007061) (lf 128107668906181) (lf 16443547861) (lf 1071941932593037320)) (node (lf 127555698196616) (lf 9076798002144061571222) (lf 3359035) (lf 1071946881670430756))) (node (node (node (lf 13355786375) (lf 130853024677926) (lf 13355786375) (lf 13355786375)) (lf 35737953558581) (lf 1925349) (lf 85772107743256)) (node (lf 99516339626131) (lf 1153027620231151800) (lf 132507057823917) (lf 131953475846196)) (node (lf 121506572181645) (lf 14899822790) (lf 2105473) (lf 1071941932861472780)) (node (lf 1062952877763674276) (lf 123709622493385) (lf 3391821) (lf 134150821412912))) (node (node (node (lf 110511187435657) (lf 129755526299716) (lf 110511187435657) (lf 110511187435657)) (lf 1564861) (lf 15638241445) (lf 95667980976156)) (node (lf 30238650343447) (lf 1468229559387742214) (lf 7584211053) (lf 117660629778496)) (node (lf 1315106070263537668) (lf 16309182611) (lf 3162383) (lf 738675560972320788)) (node (lf 130853629149350) (lf 1810587) (lf 3211625) (lf 76974940848136)))) (node (node (node (node (lf 2483134469) (lf 891820483057057806) (lf 2483134469) (lf 2483134469)) (lf 101716973740197) (lf 6510338135) (lf 83572547584016)) (node (node (lf 81604190059559036492267526) (lf 7305793448880598712356) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 12685058221) (lf 16040911047) (lf 8855401012569777553438)) (node (lf 31337759301641) (lf 48933166948361) (lf 16443662547) (lf 85221547401228)) (node (lf 15637733541) (lf 9003002017000365523092) (lf 3211559) (lf 13154607172))) (node (node (node (lf 1105927) (lf 7231952421693516349462) (lf 1105927) (lf 1105927)) (lf 31339772698647) (lf 1153045214564942040) (lf 98965710602256)) (node (node (lf 1187976) (lf 8781713156148537688168) (lf 1187976) (lf 1187976)) (lf 12819292335) (lf 15638241481) (lf 105564793733166)) (node (lf 1269787) (lf 1044953874296242312) (lf 13798700558169410289718) (lf 698139315498287116)) (node (lf 15772000427) (lf 48934106603545) (lf 3408193) (lf 91269867372582))) (node (node (node (lf 1122313) (lf 15570108464) (lf 1122313) (lf 1122313)) (lf 1405154423445291032) (lf 133056612319460) (lf 98966247473176)) (node (lf 99516071190661) (lf 1613893) (lf 13503521126143666995246) (lf 116560447045686)) (node (lf 8117414155484147122316) (lf 794697) (lf 17248821441) (lf 1269774)) (node (lf 1062952877763625100) (lf 1008925627905638600) (lf 3539285) (lf 972878684984377400))) (node (node (node (lf 1006739467) (lf 127556637229126) (lf 1006739467) (lf 1006739467)) (lf 1564843) (lf 16443547845) (lf 105563585773596)) (node (lf 84023517546404981246148614) (lf 15503909063) (lf 7584210993) (lf 1572928)) (node (lf 15369412773) (lf 64327135043605) (lf 3408153) (lf 891797948303196180)) (node (lf 35737416605713) (lf 1728715) (lf 3162479) (lf 108860778528776))))))
set_option maxRecDepth 524288 in
private def p14718 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfe41ff835a86af0ff4201835689bf079c26f49b3872e0bba4d8c507096526be15e82d8935b0af4476454d882a15324d5c27b02b912ae23184aa9143261c28388a0896b261c28385c50969258624582f308ca25824d4c46b05c5269e1c882ec934b13b41ac457983c615e24d1c29b02b5268628684c2896b17d4259c4b5089612ca214c42902d1232e1cb88ca933f015c2f7499d805e266a491c7b10809228e21781689143248c4cb489f9142228c18c889e933711d417549878092261a4ccc48d0315265e23284ae9323127c18148a1861e0c1c450461b8096186a4c7c47b05d526361fc83ff06ad25fe1a2801292f7021c009497988522322467c41702b115e605085790315186e46e849503c617542ce818a8c33104c08b461582220454307c2c111d917c625383028bdf126c18145e7865e26322f1c145119d1766230897e8baf051c4c74395893a0e522e3c041130d089602289648443031c1104165818e08920a8c14102a1050e0a1816482a705040a9414f8282053a0b1c14302c505860a18160863b0c744bc45898b8e16222ddc5f10bdd15d62dd85748ba7179c2e945b98c32175a1f7c61b07dd16c630d85b08ac7183c2ec40058c2a00121f7c5e307dd09d62dc8274800b158c002494b828a25ea496c3cd12952376028892c89470aec46e40c9829203220acc14502b1057e0a2815e82d3051c0b44167828e059a1aec4a306b923ae02e88ea83bf0c744c841d983b209ec0ef499587ea0d6a4c6c02f08fe0baa4bcc025131924061f883f506ad0bd624582f51202251246ac47b12f1173e15f88d48b4b085c077459d8b76169217ac59d0b9e063417a823d074204524c9c923095d2646012891111c226324c7c94302cd176e30c85da931b11944ac454391b20b2a1cac9630a850e2e1ca838a931707b40c5498988c612c2309c2a30511029605280628893016412784488bcb122c17945e18032049403243a387460bd21d3c3a707de178430985e4930f12344b2498588ca121c27d84ae930702c403145fd8aea17f425749818bfa15d24bfc503095d254649380608763016c4a84389871210121aec05b07620c0a1acc35907f60d722bbc6150aed180630786008b5716ac102460589be16942dd860492cf11d41c889668b6f186c2db82749207126c481497d88e2131c28484dc92f7106c0ac45ab8b5616722bdc6150af525e601a82ea92ef08b4076495189360cc44a8497586ea0eda4b9c471006a25c619682ea920711d44b8449989320cc4481460d8c2a1832498c011013501a6249893080cf019c000806892e30cb4261496f803a0b8a4b6c495124125ae2c2858c8c2f070c14445c98c2e17224b4c15501e1259e01c833705d925960f1818a92c7117427949618962257e48c85f492bb07940c5437b88d60dec171495b8a3a11fc22f495986fa0b8a4abc3e705f20f8248ec47f071e24724aac245047515ce2f3857292a7015c18145798b42183c2bc4951875e0c0a4a7c00b000e043a4a6c007022108ee246804d031908de11d8279046d0ece21582f90765252e20984250881045e21384448227045c00781129293031407443d788260f5c2204947882a156c2224945891612c21c5c38b080905b613e8277085205b24a1c2c105860662128c2bf04a125060628110927f115422b84f28bfb16ec2fe4225844a03a22b2c48d00a212c42b285f4927b03140774549885610122a3c54708b61522252c0d9127911262528198888f11241f88446927b106c0ad493b83ae077c0de809492730b0c476415d828a057249bc14b028a025249ac3710a45088611080e8926706f40094921808e2482498c241031924be15d82d48acb15942e782f2925b1254179460b8b2e180e301860a925709f414381d49253128422f49278b8a15aa492c0630b27164c30bc6170ad917e62fc85af8c1e16ba491c5c50be916ae30a85aa92430bcc03185cf0c2a15aa48fc1bb03e5177630985dc923b0ce401782ec9237164448cc6150b9d245e24b84c2922b109c22049138432119c01181769223119418e84b0921f02d40578806813b14ec2a84099818a03aa004c09900120272486c143056a03dc0b145378a6e14c422f42dd8bde17c42e1416b828e05aa079c5510aa6147423c845e81db03b400580f285b70b7413b82da921700e417445818c261602484c47505cd241e2338174920b0e4c1f04903875a0c0a109c213051116ce47b85b2920318542fa45b58c0616d247fc03b002523f623d82e691f723ec25845ff8c2a17fa3b7c76f080923ee47b85f691f3120c01d82ea91ef185c2c948f3818e0a222cdc037045e03ba2b3c5670b3502060a580808b1723cc2c548f5818a043a479c61b0bd123c607280d9002523be0dd81f891db10bc46448eb894e0662474c29b05b1239e14e82d891cb185c2e448e38b0a17aa46fc14511bd172e2e585e70b31237e20e88de91c3172430b85f691bf0aa40ae48dd85320b5246dc1bb03b523662df85858c32161246bc179053e075246ac20b11a706ec14f828891a30a8406e815a919f05740ac82a101dd2336070813c919711fc17646078b22171630a859c8ad315a42e245a98c0e16a2464c14702d9231e1b7839c8b7b16f4462c61b0b150b4e14b82d482b705140ad42d185a609c416848c38282102c14781509183050c21082b102c5) (q (ReplayFast.packedGroup 6 0x1d643cb87270e7112c63cd872900420d3405b84b1002e17e439f8a3b0eb3100c1fe83f70802248c10480410ed11d3e3f081df0f5d1cfe00b80b70292052c47f834b14761f822fcc729069a1e6c01084b10292052c2fc87390f6623fc39dc34b0fc51ce610480410ed517e61a6879b0e5200842fc84b083df005c2fd857303de018408c872f82221cba2fcc4f5016e26f42fc472f8292052c3c488ff0e5b0d2c3c745f9802e07bc05280630232010c2fc472793ae08242cc8041008615cc0f781190bf304443ae44b1816e13d43a8824b063a1d1400d83550ae617ec27a84b286ab169c031811900860d5218ec24b0292052c23e88ff00261d3400a80370e7e0c742d3806102320d560888740863b15b42b988e50bf607ac4c289970eb21d5c244848d098e1d6c3a3851d1251092e0a4814b0e9e092c245804711fe1d3400e8a41132d0b7e00b8a3a84971d143a781df808e274a087c0630163011c3d0403d88060ff41aa40218f3605240a58021007a1c8c39888ff03be1caa01ec79f0f3605240a2814b11fe00f43a28467003626c42fb85fb11ee15cc0bb85a7042e046409081250e821cfc01c8948807b077c058814b029223fc01e80170292051c0f78063023204a409080450f5a1e2408787a883bf275c47b8a5281e31d6c3dd820900821dca010c79b004200f62b985fb136100860108a51007a2394529403d803a119416f831d05c60dec1bc879d03be02c40f78063023200f402281450f9625dc3bc403d83be07bc09081190292052c0cd80f1007a004a078c145028e03c20efc1450e7e1d6411680ed023204cc03280430e8103c647a80ed045a1e52010ca510e461cbc01084850912123439d872d049606640cd81e10e4a1cac05381cb0a0e17e2010c02108ca05240a284b103be17dc39388e511ee0b8c1bd89a906f21ce4395822d006e03c2528ca5114a717dc4d84a518292052c47288f7063a141c25985fb0ae62944391872713521cac01b801294a304a42d34a4f898e24a2088c149028e0ebc0884a4d88ca119c3e7803b0f55292e0238a4982520192523c471148b1424261434d869a1e92030c043023601821a6c34d0e8516b647b85ac948709244a7410f8492043a0a1c421028529064c08062947f079c05382048edf1dbc0f381e30f911dbe20183fd07ee10043b181e50edd28f63e081e30ecd28ee2458920947305240a5801282c303e40b0409d88320a8c04e4a37810a054a31cc3c50c8918de31c83c50c6d269617c89a48817102c4f84a3591be00c44684a33820e042c00943ed845e0fb2518c1c103f128be26a84cf08bd28b6299853908bd0436160842d021a05aa515c45b08aa14f2080c2c10202059a081c42d020605a2514c2c10212059a471c8e30871289e1ff83fb076d050e0a1858b8b1610e2512c45b0a7a12940094a23831e07da510c30106b1287e03580be94370aa42a843bf86da0efc1c14a0f883a283a468c41d14350fb624081848703107446841fb87da0d1c1c041f783f609fc0fb4a1d89da07e250dc2a902b5282620a8a0894330dd40644a17853a154a50ac415022d258e22d896291eb092402c88f4942710542af8116942309cc12344438826110a507c2a90aa52836276835a941710942224a098ab6045a26bc3450101134626b84d108bd27a615389e8940b02345024a0782f208c2502c089002506be0bc81ae9407082c11a4a0188f60bb24ffc0e1073927a620a89fe8bbf0a944f445898b12177a4ffc55b13e5111e2ad844693d3105c4f449fd8a96075a4fdc179046527e604788de93ef0bfc22f49f587aa24524f9c4d90aa527ae14e89ea93e303340a849ef847227b614181d68e0f039c0ad43c98e0e0f2438749eb85760b62221c425079a110a4f4c08f02b9279e1ce89e5873200e44c742d38572098c16949e3831e07ca4d4c46f138525060988940933f0cd44cf461389c6086c12f45cb808202ac03045b7824627042c980668b53009c27185cb06f5169e05b8066856714f4105861284eb15cc0334209803602c449289d683df02cc033418d891a01144cc818d04120acc0f785a904e90dfe24684670a0e12ba0f5c37f135107a624684b0839f119c00d848d008215b42b588f70b8a241c0bb85c713320634104829103d207ac2db85a7039d0c7e00c831f12b1278610c8170939b120c4e649df88da087403089dd8b2605da2d2c46f0b49276e21688c884c30b241304969806225a21d3c41f06da0e9a4ecc03505d1269e19589a693af119c4e149d5890600ec17749bd8ae626f24e9c48b062a006c1d5c4670755071e0e3828893a3117422b853c814b005c02080a4939f0ebc19585f0939b00ec17645fd802e121c05984f9075717f403143a987560ea420249cb8722242a4e4c46f12b1232e01c88ca92bb11d44b845b3891e2572271c21b0b65138623984c288a3138422884e28b6711b40bb425f8b66097a4e3c48f008a02b40f68063124e062a4e2c507061e12ba4e1c01f039605d24e0c025137f08640bb45f9840a17e425949bd8bf612ca2a4c36f0a9126ee1fc84408acf009c2378959043217342b381769343125c4d048fb9226119c47d45a5804e0b8c0bb83790b49228624688a08c9f193432783bd0c8d14862508198871b0ddc29080c887130e341c443a3809e0e8a4dcc2b905ad26de1e1864c936b) (ReplayFast.packedGroup 6 0x5bc3d140a38232046c2fc407180e21e8a04ac0ab00c501c600280b1014601c43cd8507006a025401980310f4a04443d7877d0ece119c02080630ada15cc47b85fb02ee12bc10e8489090e1fa43f5810f0fcd04462838095006600c402f87a5028a04fc05f8009039206342b6857311ee17ec4838985132e1ddc24481eb0221063603180410ebd04fe0a385cd11ca15d42fb806300ce265c0208043023212243ae8773049e253a088c7b70f761ee4087c4c70a3a11e4494407180e2025605b80ad0ec901c600280a30062001c058809500e2018c0338045008604643bc878b022204943e24071800a028c0198031006a02c404a80830ae617ec0878071008a04fa038c5730bf615b447287a50f7e1f0403887790a0e131c24f81eb132e1f2c24484790f9a147422f413f88ce15b447b8177120e0a442b985fb0ad6171409f837f0756266439084f90372073c0c6410f8f5e1eac3d484650a0e123425740a3812a03f40588005028a052c04d89370392028c08789070b3215cc03180450f31043e49b80a30f4a052c0a2809b03a603f43d587a9008a018c2b585c50b8e0d32058c095000a1e940a2814b002a006c11f80fd0136074c3d484b506990256002805f0f4a00f426380950162005400e801b003205140a5809b03a61ebc3bb847b11aa0bbc1c8833c816302c405b82f30ada043a179c0b70f4a100c0a283fd07ee10040a588f7013607240e989071476248a058c7a5098e0bcc01981c9016223dc4838796816302c42e885e50f410bce0198031006a05140a3800901460bcc2b6806300ce011c022804302321f843bf87b10f861e4423285b714861f72179c7a511ee0bcc3be874f0f5e13d4233817709ba087423c87e885e723dc47287a508ca0b8c1bc8a3b0efe1ec40f581770fde085c068847900ce14f426e85730a3a13d42fd87f10912265a04ac7a5028a052c3e880470916025411f80630ada15cc47288f70bf60bcc04d8035006229343e7877b095e07ac27a87d70a9616aa179c7a50392074c48387aa847f05140a5823e812b011c0a2814b01460bcc00a809485e7028c0a2814b012a028c245814500661eac00481c9120e246c17945bd8392026a1a6c145029603a43b0423f802a006c3d580e983a6026a03fc495044900161ab802100be017400281b280e31f1c3e489850f81001602f802100ba06d402d803f00e216f411f8005064e1db2002c3270eaa1e4c3e3834d002e01fc19280050fe615ac07480610f0508fe02d805d007e17243aa87930eda1f1c1a6823e8b93100c1fe835b0f4a131c23e849f08be016c02e803f0a0e17243b1875d0e7a123400b80630ad615cc2e285fb12aa12bc3b984630a3a1dc22e4c05d0b9215ac2e289870f31172605287428b7b0a04010828700ba07cc02d87a50f7e1d943e987490f1a123400b8327138e02943ea856b0ae6131c24f85c50bf60d2c4aa87cf0fb2256c3eb8463095e13d427945ad800e00a401045ab84fa0fdc26e84790aa115e62e485e0847f005c052807f000a15aa0c4c1e3023e08fc2e58927031103f60a4814b00ba004a04fc46f004e24940ba40058aee17140c4809f01fa00121d5c327091a0eaa258c5bd05990e9e4eb83558b5a08120bdc9810bb101ce0f285ab0b6501c63cd8743014e1d7a016c0490af10086010802d09621e6c143814904fa0514142814b0e8602d40d281a1033a0754009802b00de01cc0388231068e0d5418c817b0efa188430e80cd0c590d561a587e482f705ec3a6402d80421e6c1aa802d09620d2c51e434d8eda078c3e3402d8f360d5405a8281050e07cc13e802d03aa00841a68149029612c41d380130c4618ac0e587af06321ed2315c06f0c55188e20183fd07d912c60a4814b005e004a1d3c79b06aa02d4143827d005a07540108149028a052c1d3801287db25f41ad43a780e601bc1a34355850e09f401681d500421e6c1a6840302920ff40a587470e7a0d6c009802f0e9a0d544be88a10ea90d563a6897d06321d521a3c623010a18ba0bdc1cb0f5d00b60a58149004200b4009413788e2142448b402180421e8c09b834d050e09f423882f1098e14240cf817a863b0c9418d87e285e3100c1fe835a82f7075426e4137826e100c1fe817b06b50b7e02289510b6505ee1a68471050e052413e814b098e142426e81d502f6004a125c34b0f8104de010814902961d541a587e511fe06ca074c149028a00dc114813701d107be00b801d0e9903c601b83ec80430d3407884c700420c14142840102de11ec0f7830f06461ccc39a849f13220eb422f82e70a62148a0f7c327004103c60108149029603c447f816f864e0c6439840f180421e6c19387230e6e1cac27d81cb13ae16542d78a3f0e490086258879b0e5200841a6813f016e05bc38f87510a0e092c18e82f10e8a119c00d83550ada15bc2b988e50ac617ec257848709121d5c07883ad13220cac3a6836b01760b8c2038347074e192a0b7c79b0e520b7c39f814b02920b7c1a6847d0962004c0b784c702f613720b7c14b02920b7c47f80210e761e6c39480b705be141c0a58149002600dc47f816f09620d340a2834b0efa1f9c0f78487095e118c3f487270caa11f40be817b09ba117422c853d07b60f4418146558caa05ec04286588e4f046408d872e8bf304443c742df8f361ca405b802105be))) (q (ReplayFast.packedGroup 6 0x2bc29743c187820f0c1e587028e6326dc30f4499853e1262356c6ad03de19fa31bc4c10c6e0cfc19e88eb13aa09940db466b853e27ba21fc47b087d02a633580a9015a1fda335c80701661fe2273c00909ce162e32386ea8a5f14bc40842278842162c0b1421f844e087a1dec7310cde0ef433540b5816a02dc3fb473388c60df2380c3c707961c02375c80b069621ca333c53d0511193e0f381e310ad191e32782f90c72191a327c4310c9d18de26081b313aa0cfa0ffc1fd03fe18da1e2c6f3078a1baa318c6390c610f0633783c10ccd1cc61e183c70e151cbe260890886e30dc41ad472d83de2364167472b80ea02fa394c4190a6e1542393c41d01e51c96032859302e9039620d815c8123106c152809101c90efe06883be8e47234451a80ee8e430aa44d7471f854e0a220c7c18f057e247a383c3f113290dde1bb85228ddf0854144437186e213ba2a2c25d0c420b8a16cc2bd05af0a6416c4269857209a416b451d8a3a28ac2a2413f857a04fa35dc4ed14450846108828882a30a4c20780d302a11a5e15682cc8cb3200405688148cab25ac0f7452f815a1fea295c2bb027d113e297844f0a55101600380ea86e30dc4202400d801a001c04b464b854614ec20c85548c5f025c0af44f186861522277c4ef09e2117a084c109020a004a0dcc3f5068a06e21fec3fd047d16d61b7839f073a0f3c46a40e38542038c2da42cf851a0b3a2c7c58f0b0204aa316c52501960efa315c35b06b20d0c4fb44038416100a311c5810c3b04ac06588d082c323140b043fd845a23420ecc29f07fa18740ec462191b20b3230ec0311275108e20784228bfb1074468822d0aa917e6207828f0847033c0a842238506088c0eb43f7853e108c0eb83f7045615522e6c29f030217322f8c4a109e517be14f853909b6153a2f0c2fb06b11346268857108bd1766426881103da218a2e8c28303a9173601481d48a43015429045c98586234a2e3c2c31439104620d84108b7b0ab412d82cc8b6f10ac0fa41d982f207620e1c555145a070c2b84093806a024a2dac17d046116b617c835888030fec20045ab871608d206bc0d701c6004a0eec4a1021e117c0df828903ba00c451c457b841e148a2b8c343099514f6106801289cf243c40480a9102112d610782888963083c11c4499851206fc22f4423853e108a244c4b1121910fe01a82ee8847075c10fc21f05111046073815e88070b041444401837e132a127c2a1049d0ff614f817913dd05fe0bf81b687db1394274845e87d705e40db43ab88560d6a1cdc1bb03ad0dfe27384eb08bd0df619385fc831301140c441fb87d607ea1abc04514910d361898a4a863b122c4e242f386322282178c30912c100f6236803c82c3108c0b0406180320182171c29313e10a4614f89fa850b008c4f04025804a2562140c04912c907be14a81ee84c304cc47a425180a62502127c41b0e0d092e01c89a68487016c4e7416b885e05aa088c47d022103a623f80e8847f107450d41f580ba17c20f7c411146d07ae2088543146d073e20882cd11b228da0dcc15d146a025a072c0e502bd06360c7825082d70b0c0b5416f84fe09dc0eb4155884603e40b1413f8aba239a09bc2bf13c5049614f89ed0465044601981d30309043e23c8a4e81ff00c40aa893112d103f647288f70b4903a601c89b281870cd44ce40b1804e11bc17140a380a60314098811480e303e407d8696807f0eb42a3403d843a05da010c99303150016002835700ae16b451c4005800a1ca200ac02708de05d2002c7a5000a00541828137007a005418287a5000a126c2388a4505e100561ab8015029605240098021000a1e944b9801501fa1e6c0a2814b007e028c07480708147126c238850905fa130a038c0b700e205140a587b70fce16f404f4071828a052c27f85bd00e61ea404f87c080431e94002840307fa0d5c010892b07d9008600a879b004200fc3d2800508e203f402d897103de06a403887470e821cf40c4874a80e3092c05180710e59028e1a587da80e306241a58766802b1e6c1ab8007004200d400287a5050e0a0424d8071030e005424c83b10662291c0fa80a306361e7a051c2850502061c129876f0f4e1e1c12286ba802b011424d8033006200d400a80070f4a11c418e80a301621ddc05b8063013e15ac0e485c50b6625f43c240b1806a0c740228033002a1e94061856d0ad623942e285b3016e02c418f87b30fea027c0e4897c816300cc3d2844b08de062c3db81e10161030e05b80628163131c28484f281470c7402287a50efa1ebc3f180a3016e178416f89df0ad61f9c3f485c5098e117c28e87eb092608943b34071816e1e940028007004200cc0388799016200d400a80c30346043c09280670ada15c447288f70b6a03fc3ed89c90f5903fe0038021006a00c4019840107ee0e6c00a87a501fe1ebc1be81eb0f72152c13e83fd05020fdc16b843f0f7a0b2421b86ee81ff1e9410c80ff09c61fa42a582610fd9043e3f187b30fbe11bc2db40ff88de2702061c007004200c43ba40b18936100c1fe8331148e0d6a038c31b000e008401880350efa1f0405180b700e1028e09280a30fc501c60038021006a00c43be8005060a005418e85ef074212641d887eb0f1e010c03080c30ad615ec07f81a304861f6a002c05f0f4a0014038830511aa) (q (ReplayFast.packedGroup 6 0x58607b82b5044d050e20983cd118d04f6171896b02a904ee00d834c807b008c01e41398526102a081c21506ed04061438005099a09f40ed405180a20bd2070c4551449037e14a81ea81bb255c19d83e681b705243774093875e024a01fc03f0135035615782ad0d7900fe00880ea801302fc004400d8842107c3504009807e0024006843109ca13a4285864b12ae240433540b588fe0bba01fc381001a002406d81030a1a0eec2ab826d07d600fa054c2b102a9002600480a9001a0eec06d855708620d64289810312ae1364127803f8812189c06e842111c5002613680a9001a0fac0db81b502fa03541c080b506b226d42898103094e152c0b08a2f00121cd41078523007e288c32040dd8c6607bc31240d5815206d414b82d50e7a0d6205ac3d107b607d41ac40a9801a10c405983b10662037405a813901be038406a80a907bd037613680b5801a02cc198850f0862192c1f340a987560c044bf400d8152003405a850d07d502d6006873901ba02ca054c26d0276040405a80a882770d64080c26d02760404054c0a9020613a4285800d068e04f41e24101827602a4006850b09d2040419f813d8dd60fda09dc1010e720032080c00d01bb1434383849b0a1e08e4200866a816b0cf4059c50d06b102a6006829f09b217f2052c42b076900362ae80b501520034080813d01ba040c27680a5119a02cc0ff8736816b003408080a909da233431b40a982020034052813d01ba02a446680b506b102a6383813d01be233439d833e814b14341ac849b001a040409d805b027a035406f84c1060625fc1d5409380b60c0a006c00d045600341278093015202941a340a98cb220040a1818281270d6417c80930e62029600480a881270c1427a8801102a222402084c1110a121c004880b014a0df42b5844d0bfe137c42e400d812600340818346801b024c006850d02fd060e44283270c89024e00684ed0c6d00360068092824b19cc1e58708801b0ef41ac864705fe0be4054800905421c1c0ae8359037200341d583028127050c4428801102a0c9c0568645102a2004020888506b21c1c2f082fd067e024c2a58124812722241518643110e28b4230834309960df40e2880b02b6024a0a1c3590a1e126c38382a3102a040c42e888903ce070c31d41038a5e1c0c05b87f88203040406d85570c9614ec20c850f0a16093c0a181030e6e0fe421589ff0781050e1278009015210241ac82f904da09943988143110a2224400888b1016010439941018202060c480850d0a16190c29c85330ae1060e08084ed0a1a142c15186370bfa02d605980090e6e02d4323410186b20404287854b024a09b4318817f910a21744008327016e1912092c5e109620cfa080c1010a260a8c2fe890909cd0406260851281b70404375817f0a1a040421880db07d6142c27284e90cd628b41f9841d120207644ab818307da099c01f857a81b7036c0bf81010a161394274842f0cd628b41f9841d120207640c183ed0cc615ea06dc17f02020a7c28584e509d214342178147067e0cf41a880db024a0b941f6820f0a6a16aa092c17f0a1a040428584e909ca0cfc06d8a2d0249036e14f872f01b60fda0dfc45f037e134211cc4d909360d6c1fa83430cd505fe1ac810109b210bc1ad83f50686190c26c8513093628b2080c10102fe08ae285864a82ff10bc11c817f020210c4325853b0832143c1ad835907fe08ac1f280e10c3e0e7a1f2c42f07ca0ebc0b4422b885e0d6c1ff8359083208ac49c844903650d7622a8302847310bc080817f0207192c29d84190a160d6c1ff89e5020505fe06d810082070ffc1fa839c81b710bc325853b0832142c1ad835907fe0be417e80db073a0cac1cf40db81c2036c30a88a2820310c40bf8101020610c40bf81010a1610bc1ad83ff06b2152c11c84a700ba175c517835d0af508e611c817f0a1e06d211cc42f02fe142c218810111fa0d6c1a283f506b2143c2a58239001202a42c54239854618bc2e381f70506066c02e80d7047118be22481b3045205f431741018a16143c2f0873f067e142c1ac89570a160d64080803f085e0d6c1ff854b0af628ba39fc54b09630a8c0b089d5007212c4517466386ba05a2321c2a30aa915c61f68512889323ac08681f482ff190c2b8850d09da13a427281b502fe28b433583f31202017449485d7089215ea321c4310e7e09b433181030c85198e1368431054615c427284e9127218dc4ab89010cc515c621788c904fe15c4151835b06b2144c1fa849b0cc5040e1f3810307bd025e008800b012d04964ea812487ef0a7c4ea81d7127609fc01c83f68e8310742aa472f883a198a0a1c1430c4d10461508410868f0d1c3224403828e100a0e7c295039d1bae26c864a82b7035c0ad4639851e054a318c3670c710f164398349110d07fe1e281ff0c61190e0048643015218e2321c73700121cbc37546398c720d1c321473f854617f2320c6350c7a07f4320473d85720aec4754223853e088a39dc2a302c2155429c82ee8e731364289466b8546198e516855487ef06041fb81bf145a19aa0b0c4d505dd050e210814308720ad42f486e502c2198a115c2290455187e47c8236868f0f2c30f40b38012217c40487fb064e02cc1a3473780122174400880b110a02d419383468e6b20241a5885a845723e4115839e8e07) (ReplayFast.packedGroup 6 0x118c4378043109627341c881a703362234432880510b20ca40f485f50b8a062a021c86f003205f442c89cb0342201400d886500c200643d3888d013e20f402181210412071408d409f80720314130813300b2092408a8013085a242c1a2838a80c3024c0d08060812705f442c401980322192030c3271009012e025881a807b237442c402f864e019a00cc81b0306224c00c884b08ce00bc01e8805065e220c025895f063900f601783050032212c04988590306224c4168023008202ac04a820900c215b42b9880d112a23dc2fd843f007a22641f28897090e13ec143402f8032212c04988590306224c4168023013e07840f38897005e225428181ff11ee17dc053880501560182053c82d0046060c44981a10a4221bc11e81231106029c2f3883d11320474309412388ce122c25640a790de060c449882d0486049c44640618306224c00c884b105a008c0ff85990ae6140c0498859012a01840ef8329107a220c121888c805f0064425809310b2060c449882d0046027c0f388970942078423d88d5101a029c4eb85990ae60bac003802f033220140db8061049220f204fc09f100a02ac091889511aa203428383a68247140c057c1ff039a0d5204fc02f013e203446a88950a0607fc0e685950b5e02bc102409f874e140c04f40198306224c4168123003220140ce81ca8247048c402819d024620140c18893039721644c385a30ba6072c24183c48247060c449882d0406048c437819b10b2261c2d185730529080e47c830500cd072e0258882830720b440d88650406220c0c18859012600ec42541838186201400c895d007600d4425880d0396068c4378183050a164c2e5420390ca080c0d28859012606ac4254203905a219440d80af100a0064188896d10b2068c4378267037215b422588f70346067c43789bf109506e618883c0807700ec4ae41838252048c4468967105905f60498864813f263c44a40939036024c402817d1106027c43d80c31126141c19781e3130e0e9c05785a1101a16bc46a820502eb073444a409f903602bc049880506962034014804903c605f4441805705e6224c24d8335013e05d400a85910b2a15dc2d780a1040a01f427a8505112a11c427083df0206004a0bac17d1106024c4028335093607345238894813f01240f188970b6613fc2d0860108a1024e049887b063605d4449809310f6011405b81b9013e225c1a481c912fa22520bac09310f611bc00d83210305024e0228093112612340ba818b930e206a0bac01b0b3e171447b817513ae07fc182811b901a235444a4093803601140be8883065a024c40d81e3012a15b42b588f70b8a07fc0c58895089623544e1880c8127206c04983251119024e055817d11060cb423a849b0036092c049882d107a018408d856d05be23dc44b890303fe142444a417d880205f4188880482fb10040be830710f505f62008305040600bc23a82ed06f20c34446891d12ce2264416803d043a05f2101c893085e0c3c44941758036119c2b585910bea018c0ba8203095d10be23385648803186c40d41b9816e06e44938400881f20b407e85f688170aa43a04407872210fa1d2c149140a0402108c2bf037607cc0ca82a7074a28140a48210874b0a9c15f81bb0202084e10983a4880b051c2e44017808a005a200c0450b650e66209839880970c3c02542dd885618aa0adc2a102b506fe1f681be852f0b7421c41e5852e0792198c2a706610796407881903ca20421e9c3d312290f6e1b6834c859707f416542f7851e18842fc40df83fa037a149c3c707b5056620e815884bf0f1c17b421985261512093c2191226049c12f41f983f2293c0f943f9855e07f439643f781f20f0c11340a585f202921d2c1bb11de07cc46d83a503a90fd615883ef8b1e058a1a6c40f01a60d3213bc4e30a361644306853e82bb232413b815c87d712742a984c701e50f96298810e812b010404a43df898e127c22f40ad903602b440243db880e10e21e8c3110b4d0f16017832f05d5070e23181c313110f06056892080cf141c05b8066863f15e418f43b5805e0ba207ec0c5026200ac07e40a1815e02820dcc04503710ebe05b81de874f029c1d34245848a1b8a1ccc36f079a0e6213dc28304f608c21d3c1cb074d022e045897a874b11f4527400b801625321cdc09d0dd615821c1c2c311dd0e06145825d05990df618d83070ffd0a5e32785d883f70db406781fb07dd098e14b826280ef01dc05f42d585360b5216ec2dd059904ae066812a86f70a9c26c854e86ef0a9c4f9434d82a216241c1434788320d0e2ae84d9142d0cc626c839a84c7098c4dc4235854608d2185c30b10050af615e89da841f073410743018b2e180c29441d98922076217ec2c311910bde067882885eb082c14f8a06838b11a40e242e588aa116426e4295808202b41938062850f119c25741ff88d207fa13ec4130881060e24680b70a0e060a136c37b11c22442025c04b0bc9099e023801902460192033c9bd00cd08e61178110845717dc259421588ca0c844b74183895e26040c1420f892a0a04303801483ff07340ba40218092078c010414388fe050a0f5c465061225120ecc04f074a0bda010c48d004107160e687248387114c2964017802e260a0dcc01b00c5060e022806281cb0a6c072417f801e10120bec60b089d)))) (q (q (ReplayFast.packedGroup 6 0x4e4368400f84f627f411b4007801e001c07740818022031c0e3407f86fe145203ec533145a0fb42f0407b89b6134c22f40678a8e24d2032c2ad0dc9018e15786c480c3096c244405d883a0d0a02dc3fd05b501661bd84d90bde14cc1f681bf096e1442029c1450a9228841a288f0808f10b4023404b86de106c025853b0c96039c20888d5073d014607a83b8809f056420e85b50815012e20e836f0a76039c1e7839c808f10740b4815d146a021c519404594520b0420d8167119204141fd808b003e23c44a540438abe1112020c2e905ce001c1ae403d851e09742a182e280770e141f4838680730994501402f841608d2013c28b019a18840a74025804a096412d86cc804b197412b8664804310542aa401f811626ac040401d89ee1404458401b87120f8a00cc3dd1229005e0c0853c802b0064449801710f60c6443280191126141c00d888d0032224c00b887b002a201400e80b7003e018c2b6856f11ca158c10a837906d610c406e8119005d007e020881a8037006400b8015003e0eec19f401590ca005400d8858802b00644498865003e008424588830a0e0ccc446801710f6119425985f711ca23dc012834b105a20340ce80148043219400c88930a0e007c00b887b0032224c23284af0bea2464010801710f60064449802708ca12bc1a5880d0bee239447b801f111a09b40128899105a00f400ac84b00f600540e480290b4a01e404b4027802e21ec013809e80430ccc0258882803f007c00c88930ae617ec01d84b2803f005c43d801f100a007400c8893052a206a00fc01911260084441848b003e216400b887b033a0684425886f007207ac47d840e807320f402780191126005c178887a80430084432801f10b207d400c88930f4e06740d0884b10de00e440685070086225c1a883a90456005c43d80270032224c23288e511ee02c4489817706f220b410b813502ae03b2021c0191126141c00b887b130a17d440d85ff03ce114201cc017069621ea010c88d002e21ec00f8859033a212c0d0886f0ace20b400c889310ca16dc0fa802101fa294a010c01710f622340ce884b034221bc2d48899004e289c1db8373004217dc47b81ff112a043c1d540218032224c00b887b130a12cc44b8503021e225200fc8650037206c00b887b00320bcc44940198032201400f801b10b1006600c886f007206a44254019803e2164022801710f6007401080190b4615cc2e9835700ca223408f883d0762010a01ec01710f600941a4834b105a225411c880c8033007c42c801710f6007440d8019107a06244324019803e2164022801710f6007402f8019110602b4031856b0aee206c01c884b0762016c446803d105a0c7c225822510c900f600f8859006e0314009807d10ca078c0504019803e2164022801710f6007401e85d50aea0064031403d803e00f2021c8dd110500e600f80928043005c18d887a803f005c43d81a5100a0c6c00b887b034a201400e81a310de21940cf884b003e15b42b788f70b5e07fc00a84e3112a072444c854b12fa226c44b84fd059221940d280ad1036079c103401f802e21ec0d28805003a219404a881a803302dc4324017802e201400c8893003e069442c401f8032224c00b8805003706ac01040198036220c00c85f51232012a00cc0191096119c00f83050036251444140198032010c00f83050036220c2458017100a0ce44468039107a0e8c2e985fb095600ee28388648073005c4028039033a216201cc017100a007c00c80c5026200e444c846300a60c1400d8051110500e61cb859a8037005c40280c3065e007c4494017802e224c00d884b007200ec44140399036006c4258017112600640cf885912ce223418981a910de04a4432807f015609d42d1401b8126006400b889312ce223401c895d110603a444c801b034621ba00dc46d003604ec10d89dc802f005c42c805d003e12a402f8019067a011c1c889d51095011e00b885900ba220c4328507075d005e00b85730bf6007c182801901d2226423181e8802f005c010c17d1095005e00f830510ca005c4068019008e08a4088889508c2007c182802110c9011e432886f0952017c030880d036a007c182805d1106011c104884b014e016441e811f0405018608a806700bb017403041158952017c0da40218a06008440d4067910621bc08d80a700b220f408f8067022a223208dc8830916212c00d81b91035029e03080a6822b122c00f83050032101c44a817b07a1029e00c8067111a0e444ea406780be007c25483bb06790186432801f00c20cac44684a7060a019c00c803902520484437883d018a09841248013128628c40cc4061803e0cac44684a7060a0064030886f10ca019c090883d04c20d4c4a188c880c3007c195888d060a04a40338864808703a444c401f803200e446588990086007c40288f91096006c27188f70bee01845008895064e1404259406191f2212c02180191196226400f88050036138c47b85f70b2e180c10d83790722070c194888c803f018400f809f833a212a00fc09f111a010c00c88cb1132118c10d80a706f2007c2cb88f70c0617dc19181c2803f006446588990436138c0b9801f101a23540ba8864814f242c00c409f93960062030c019139622341918019119621642468899131217d42e2818b10c9010e00c88cb1132) (q (ReplayFast.packedGroup 6 0xe401484090012003403f83c30872011c2f5869b009616140b086ad04221b72023c00d01021a9c20483c3087217ac2c283f7004a046c07780d304e2047402381528103003420483c3087217ac2c283650d120b8c16986d680ff0d9438a404f91be28d40278087021205aa036c09102be036403688f11266135a036c06d017500a6014852b0dfd00a601486fe809f237c04388d1055210740a282c11452022c478815b0102133c0554029801226b4014404b8d361b0401286f8807b04fc37f4029881200a43534039935a1bfa014c6c90e2e009615b83f6801300f449c8673016200240278025007a0d7c4d28708801300f400480df06be269434e40098012013c204802900720d9437386fd056a012a029c2bf028a0a940dd808f042500e60148009009e00f421882bf028a08440944029801200f401484210072037421081330bd100e621080dd057e0aa420e81450bd217cc4628569118203d4029820b0c2e00e40fb825309d61504517866a8073051415482bf04160a240e08617032e065451680d70071014e158809680a3043c0fc4029809e1bfa012c0fd0dfd0026061804f007a039400480290aae1a9c210802500a61a2a012c33100a213641bd8377011a120420c82ef01e60094299807e8053049401e842b141a02f405f834500510496353842101ca013c204803d00a2020c06e85e90bd623142c2890d0cfa18e436e40f390da0d24433400981ca013c01e826f09da03cc092800881cb1aec01e40a583de1abc2fc86b0809f013c09880de809f00f402782bb05aa09ac46880cb146a0aec16a825511d2155c0728723127a0dd40a483bb014a1c020a4c421081210e42f68581025e017c05f40e5943e0392098c03d0576013c16a84ed017e04960d081f681cb0a6c07284a5011503ce27681f70346145a077c5e90bd623142c2890d01e5039e14e826900a5037e1b286a2809f013c06140dd881210e44d2812481a717a42f588c50b0a2434050c2e30d95011e0418046809f00f402782bb00bb13b4518805b817a02fc014c0290135013e15d81bb143900f636480df086a0d9c32980c3007a04fc353803d053a037c2ab8431056e016c069805d0cb607bc027865680bb0174050865681a710842c188c502c603d40a4835f0cd10286210829d068e0dec26c80a10a4a034c077865e81a719b40a880d30b06161c46285dd02c600ec07a814901cd016e01e80df0aae0374098805b0d1504c62ab82b7084204c40a680f70d1600cc46882db0142032c12a83ee829b10c4027867c82630ae4474868a81bb108401e80df0aae0374098826300a71ba402986b482631084098814d0d52014c365414d88420b8c2c18133918a24343744131853a09a206ec03d053a037c2ab834706f6136406e80ef8bde14cc1f6851481bb053421082690dd224342c6858501b9014e32a890c809f08fc20e842b11d2014c02789a305720b6c51a83e7045a03bc49e851d12e900ce50784d500ba00cc11f84cf0a6e0a6c46f84a5011612e40c9806b036504862a98551099e13542998a2d023f0fb4099411b8cfa058432b40df81be04361af870881e719f40f786aa81cf19a4170866c81bf00f414e80c30aba037c1dd80a108320dbc2a983b3099e0fac09980f281bf00f406180e701bd014e2ae841d1346013c51a805281bf1b24204855d053a037c35340e7857a00f206fc2f9056e24040a7402784ba009a068c9630241029e15880e680a30a9c0534047894606ec15d81010532047a01ec35f0e121bfc1b28159086610dc023871d00c2155c20486a70ce61b24028804f0832027434583770079014617c842b0e26037c34582a902ae08fc50786d913a228ac517825d01a21c9c28f805107e9037e2fc8583118a230407a811b02620ddc151803d8d6a1b640fe803c808f1bfc0ac836506ce155c339871d0ca61b2402382af021a046c34586e906ee096c06f415986be1c241b386530dfe056406180610ce6102435384210d92059c345804f014210e42f9856913f2048c35a4167881208641fc86d90d6a016403c800880c30abc1588690809710840b08061078e0a2c387804b0da90566061867306ce1bfc0ac865282bb0abc31e41598812011c08680d50dd21a2c12d8219039e0bdc36c86b50dd61c4a061c3650e3900d601a80ba80a70be421582a9047e283c0ab8a2b13a228bc49e87270185013e154841d028a13c4029804e82af283c26784d500fa08fa0a7c22701ea04c20a4c11b026104ee1b286fc826712dc28b413188560be42d6898d07d60ee2029c4e90e5214dc285840a809f051420e84f106b2014c17f804e81bf037c35a4129883a1584507823f08f2137422e84c909e20aca093c28d0b79048e15781fd059d00de50281da8067061401b803302b1048649f83de823f087c0ea40c985060324499411d8d1e058435e400f82f2003a08dc2f9120104560a488f28223125c22d82dc821f076c23e81d481fb156438e40e7855a1a6206ec6d90e26054434540c786a20ea2062c0c5018e0c2418540c790fe0c843ff40c590e221d418a87fc8187147c1dc404f8a6e013a05bc26f004a21a2055c9d10815009605580250db502ae01280ab0cc102c61b38652815b096c055c25d0d95029e26c88da814319cc1e38712813f10e42f98569012f19cc1c086d8812b0ae416b40938cde) (ReplayFast.packedGroup 6 0x12c0448019014b0d8438440a3809627a438e40a18206036c1c6824d0a8d027e1f18440813b0444270404386e2010a01cc60f007202fa04cc3990a96110a032c04b084e0a9c032809909b60f5c1774099854e012c032842700420f5c05a4065931e019417540978ffa0c44438408181020c1c18788ba812b0cec062870881270b843844091812220cc183883081230c3c18c882e811f0bac0a182e8802f0e9400b408b81162084183882281170c64187881e80d301a418c830f1081022620a804a810b123c4c5400189260002040c8bd063222e2014c02511da228c13f8107021628cc2e6802880ff099417a4047808e177c33f407d87e626ea03bc349108d01c6038884908d6211a038c46f08da21e2036ca15009501a642283071085019623f802080b303e407d8694802f0a7c1448667002e023402c40638a0a13fc28388be80bb0dd450c80c904f2075a02cc2790ba10006120851b04ee14fc00086110b3a01a2003c0070e31013e0038a090e35012e003871a808f001c37d40458e22080435840078162001c03b810c804b0224012400f853e003a021c9b501a2263201fc4bb097e117a01ec06f0181001e00386728077223c18c88768073028c451403789de07da019c49b06b100c606b88d08053281405c4025837a135a00fc415008500364bc816d085209fc0858107006d002e27f889080130a9c26d84730aa9001e00f800701fa007c2ab800b141e133c26a841d06ee08fc0198007058e0024218871707860d7c1b387090ca6003402783e100fa02da005c033003e001c2ab8409001210c43458717083e0f0c1af870900721ad404281ef0b0e16142c085bf004a1b6404e871307c2033c00587810ea600c401f402584ba009401480f502d61b2201cc37706f6016420c85250db20f6c3894033803e155c019823f0a4a0aa420e80070812002438b86a701520d7c2c687090bb6003438983bf02421b62019c009003e001c1af82c70aae102434587170d4e1c2415880a9027a163436c8585013a01640524029851a0abc165402584ba04aa005c5830016161a003c0070185002e2ee814103f5001e00f85570016001c39086fe800f002c37f801f0162155c0048006801b283c26784d5004a08fa003c23f0552107421888e913d6268c16d88df146a0ae448283fd010e044c2a38033000e038400a83bd033220e442980710489002e01e800900161c5c00686a70d5a160c462815505560adc1b386c100ba194a006c009003e002c006868b0aae039c35340258a62047c29b400b8012007c00580250aae0ddc20c83bd06f6149426c8a0f00521a0437a836d069a1b3c1af80590dd900a600f855705b100962ab82d90ded002e00f855706ee106426c8a0f001210c41de83e1004a00a435380f91072002c04c867f04be1bca014c01f0aae0ddc20c800908620f841de86a7003e155c00480f9012a044c41c40258aae13641bb841906f6155c507843107c20ef429286830e16033c28a84e509d228b401280ed0b0e20d42ee8349007500960498682803f0d9c02380250812002400f80290e2e107c1e184390bd217cc4628569015200e449c868d024e1a6201cc41f078610e42f9856901aa011412d8038808b1aac09186bc8073107c1e184390bda160414b828d0d5603ec30e402993f2194a00fc047004a10240048045054200e438b841f078610e42f488c50152007c3148403038200a200fc6a705fa28a40b583f107f6041400f815a807300e42048717083e0f0c21c85e90be623142b480a90096018c31a81230c79018e5148053883a014646f808702b501160048025008e00e42048717083e0f0c21c85e90be623142b480a90ca60144353816b008a041439140518c1e012e34681230d2100e620482a50072107c1e184390bd6176c02589f9049e1924105826502f208c431682908097063c01c8409083e0f0c21c85f30ad227e431f815d070100e6326804b00a200e4369808f04ca05e446b827b037a035c0358191035d014602980628097183c00640398702170c2dd828b04ba102414b829307961c3401c8704808f0d9c34580250012011c38b8409083e0f0c21c85eb0b0a07bc35a40478812012c0238717083e0f0c21c85e90be623142d88569015201b402886750cf219f40dd82c304b60ab407d81f30d2e061c5084051887217ac2c2829f051e054c211808300ca0aac15680d5014e1b7c0dd81470c9612d40284065851e10e42f9856900c901b620f83c300da0a3c345406d887217cc2b482af00cb0b3412d86e8808f02b4023841f078610e42f5858500ca0ab4050867c80cb10e42f9856907020a5c147867a808f0194023404b8812012c1058717083e0f0c21c85e90bd623142c280a900da01fc33a84050cf101fe10582c708620a3c0a98423010601fc202839b0d8501fe34881010b9d01b6157868b087217ac2c2820b053e0a3c461829701960954503404b80961024036841f078610e42f5858500fe17a446280a901160e0c1b28080811719d41718692810313b436b81390d1101fe35c81390cf101b632682110d89012e20482af008e107c1e1809e808f1b4c10c86848073106c04782a500d900a6105826501c604240c64025816200a401c813b135a00242048365001a0a6c38a86a50786009407c892f0872095431185ec804b1a9401286c68073))) (q (ReplayFast.packedGroup 6 0x2cc036400f80aa000600a804f0026272c00f802d012a023c175800f08aa115c2798939143e0c0c0004015809e1c72006c0130e56020400a8030800300340108055005a00041f186730722263c00d80170d0e006400e86d5019a20ac01c8826803b0e441c78265005d00660898029004d005e2828042801b015400083e307222342000c11900e6019400b8065001a013c000400d806a019403a804f004100060068001007d005e00b8019003a00aa018c3e3002500ae024803b005621fa014c0590dc203dc34f4027906e00e441d402580ae031c4c840238012026a00fc02d13350076339807300e2010200cc3390769005603f808c802701a4009808b008d004e01480190046000624d80008017125c0004007810e051400480f1011203a41c981350ce60f8c0408091004a007c002803100d6014c0198007001e007400980150016068401e88a5115622b4013881c807b0d2401e88ae806703a402a4031800228ac0358030803b144c00786b2802b003c28980e90726007400a80e910ed00760e680768037223c01c888080230044043801c801721ac01e8866800b018c002809500410016002802100660152002c005009a0082002c01b006e0eec266800100ba01840108095000a02f405f808300be015c4a9808500f60ea4063867306820d1402d803111a2032c0058013025e15fc2dc806710ea217c02580930089019e01e834f081a1c3a02ec0090041006e02e801b00ce000424d801880cf01740144035811200d200dc01b00bb23f4033807d00b90256016898e8067143c026800080330064019408581120212019c873006621f2025c0930de1000e001804a802f005c025401d803a012a047c08f00950246505804a80fb01f4025401f803e012a046c6190095022e13e804a810b27d40254081884a012a03fc43b009501ee1e6804a80e70f64025407187aa012a034c4270095019e209804a80cb0f7402540638ab6012a030c55f009500de21e804a803300dc00c8870809b0024172404390c2140442f4035922a012a000c001098500b603780348043029402186508037143c014401581261c3a003c351018e006a001c00901fe0082000c47508e211cc25e84bf00c6000400380430ca20d240198881012602fc4cf83990e1d000625f84750002000c0d280648007018c25f804308ee11c423a800110ee213c42d8871108e204c24a81e3005a000c057400180c612f425f80430ca2001c030847708ea11c4239806700ea01bc03581ad034a267c3388a3907320f2443c899f10e60e841d883ad009a211c42780010029013645988a9116e229c44e883f087a073402680c700e622d2033c4bf097a018c02180bf0ca101963fe803b10e1018e25f80a480c3012c23884730aae153201fc03f0ffa00f4401403f805600fc43a405d8a96279a023c9d9076a0302014c029008d015602a8875006621fa02ac03d007221c2024c80300721ffa013c4c5004e123c0f68604805300f40148872808f221400c887480870d8c384403f86361c2201ec3190e1100ee188870880730c3c3844037861a1c22019c3070e1100ae193870880530c8c3844017866e005a013c049010900964a3804a8047111c025401d882e233c01585e280330c5c38440178ce60f6448440098012023401e4009801202f2005c00b09f2141c43140138daa097437e400f80c60074430400d80861c22004c0bf00ea003433980bf0032012c04482a7002e154c03285df13d201e438480090026003c01d4009809627a404480090065004e254803b0a02004c18c882480271b540668686801f0d2443a400d8ce602fc0258089122a006415380170aa60084032802513d2072410b853b044614cc29c802707a6003416e809d0e1213bc50f8179001e01fc1d2801302de09540d080c700ba126444f809101ea121401181710b22171404580bf00be012c044891507760a9c2a98557142604b401d80290afa16042d885c1006e011c06786f2806f27a403082d1059a140c1408273048e1b9a013c04b054e008429d80bf0112009c48a4029911e21d442f881710aa083c43f40198032012c04482a7002e008448a80bf072604d4013c07907c500660258089054e005c01085df13ea059400c8089009627d415380210bbe02fc4968055033a03b40b785330a72077416e40198096177c4f48089009627d41e9892d01da08b429c822f013a06c200bc08300ca012c50980250bbe27a404482a70392133426984db03a6074400280a3003200fc036854b017e2454013809907a603b4075817f0e1200cc10b820d002e00a4119826503420b140fb8037018e1464040889f08da0c040b940278096155c01289e9054e01e40198027036207d402a8359002617c40f88114804f012c2138089122a27a42ef8a1300f20f8c1c483790e1200e4128867300ca08840d0871f00e2009c1a8808100d2019c03d8875060e21fa033c4ef026e019a03dc2c5072a08f400a851b0a4e18242e28919047607644284027855606840fb81e5058a099435b80270d7d002e005885e804f009c33b404386fa025a01fc04b0112045c044804b13d2109c03284db0a96010c0518019007e287c5024033934200cc261403f8096152c0e884d3084e022415380a7014201ec04f82fb00f200fc04a40a787a60292021c4cd000a0e7c1ff80428033) (q (ReplayFast.packedGroup 2 0x2fc03c8001017e01b4037806b0016001400189530012001c02d4003817e002c00980bd00de01ec01180bf00da000c468400b817e01b40098037000200340a58345004a0d6a003c08900a2237c154840b010e0382000c001001e002c1ac400380261cac008806b006e056c46f8007000a000a000c00100aa) (ReplayFast.packedGroup 0 0x20da400a40018ca6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14718 : (runProg 6 (evenMask 217) (s14718,get4 s14718 0) p14718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h63 h71 h80 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u84 := (R (R (R (R (R Z5416 u20 20) u60 60) u63 63) u124 124) u127 127)
  have u38 := (R (R (R (R (R Z5815 u60 60) u63 63) u102 102) u124 124) u127 127)
  have good : Claims4 f s14718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6786 u16 16) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1216,(R u109 Z2324 109),Z3821⟩,⟨⟨(R Z244 u71 71),(R (R Z7456 u16 16) u80 80),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u93 Z1491 93),(R u113 Z2557 113),(R (R Z5147 u63 63) u127 127)⟩,⟨Z544,(R u103 Z1809 103),(R u40 Z2852 40),(R (R Z5771 u60 60) u124 124)⟩,⟨Z926,Z2158,Z3434,Z6207⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7131 u71 71),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1336,(R u45 Z2386 45),Z4753⟩,⟨⟨(R Z323 u39 39),Z7525,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1532 93),(R u113 Z2614 113),(R (R Z5302 u63 63) u127 127)⟩,⟨Z574,Z1834,(R u113 Z2934 113),(R Z5907 u88 88)⟩,⟨(R u84 Z1023 84),Z2189,Z3501,(R (R Z6314 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7353,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1369,(R (R Z2483 u80 80) u104 104),(R (R Z4858 u63 63) u127 127)⟩,⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R u93 Z1591 93),(R u84 Z2673 84),(R (R Z5541 u63 63) u127 127)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1871,Z3041,Z6038⟩,⟨(R u93 Z1082 93),Z2247,Z3616,Z6410⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1439 u20 20) u60 60),(R u49 Z2523 49),(R (R Z4999 u60 60) u124 124)⟩,⟨Z501,(R u38 Z1723 38),(R (R Z2811 u39 39) u63 63),Z5694⟩,⟨(R Z746 u16 16),(R u40 (R u38 Z2042 38) 40),(R (R Z3315 u124 124) u127 127),(R Z6114 u71 71)⟩,⟨Z1148,(R Z2291 u124 124),Z3719,Z6534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u29 Z1255 29),(R u45 (R u38 Z2331 38) 45),Z3842⟩,⟨⟨Z276,(R (R Z7470 u16 16) u80 80),Z276,Z276⟩,(R (R u93 Z1499 93) u125 125),(R u49 Z2577 49),(R (R Z5189 u63 63) u127 127)⟩,⟨Z555,Z1821,Z2867,(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R (R Z957 u17 17) u20 20),Z2166,Z3458,Z6238⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7195 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1347,(R u109 Z2412 109),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u40 Z357 40),(R Z7633 u88 88),(R u40 Z357 40),(R u40 Z357 40)⟩,(R u126 (R u93 Z1536 93) 126),Z2628,(R (R Z5442 u63 63) u127 127)⟩,⟨Z585,Z1838,(R (R Z2968 u60 60) u62 62),(R (R Z5970 u16 16) u80 80)⟩,⟨(R u84 Z1030 84),Z2217,Z3540,Z6350⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7408 u16 16) u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1394,(R (R Z2487 u80 80) u104 104),(R (R Z4888 u63 63) u127 127)⟩,⟨Z455,Z1624,(R u113 Z2714 113),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u40 (R u38 Z1936 38) 40),(R (R Z3050 u124 124) u127 127),(R Z6054 u88 88)⟩,⟨Z1095,Z2257,Z3633,Z6434⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z7437 u16 16) u80 80),(R Z167 u20 20),(R Z167 u20 20)⟩,(R u84 Z1444 84),(R u49 Z2529 49),(R (R Z5020 u63 63) u127 127)⟩,⟨Z506,(R (R Z1760 u97 97) u102 102),(R u103 Z2819 103),(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R (R Z772 u71 71) u80 80),(R u40 (R u38 Z2046 38) 40),Z3339,(R Z6134 u71 71)⟩,⟨Z1160,(R u45 Z2298 45),Z3758,Z6558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z7070 u16 16) u71 71) u80 80) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1292 93),(R u45 (R u38 Z2338 38) 45),Z3857⟩,⟨⟨Z290,(R (R Z7475 u16 16) u80 80),Z290,Z290⟩,(R u29 Z1505 29),(R u49 Z2589 49),(R (R Z5234 u63 63) u127 127)⟩,⟨Z560,(R u40 Z1825 40),(R Z2887 u104 104),(R (R Z5849 u63 63) u127 127)⟩,⟨(R u84 Z970 84),Z2177,Z3488,Z6258⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7251,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1354,Z2435,Z4806⟩,⟨⟨Z365,(R Z7674 u88 88),Z365,Z365⟩,(R u29 Z1556 29),(R (R Z2652 u20 20) u60 60),(R (R Z5493 u63 63) u127 127)⟩,⟨Z593,Z1852,(R u126 Z2978 126),Z5990⟩,⟨(R (R u84 Z1037 84) u88 88),Z2235,Z3572,Z6366⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7414 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1407,(R u49 Z2495 49),(R (R Z4898 u60 60) u124 124)⟩,⟨Z475,(R Z1631 u16 16),Z2764,(R (R Z5640 u60 60) u124 124)⟩,⟨(R Z694 u16 16),(R u103 Z2015 103),(R u126 (R Z3207 u125 125) 126),Z6074⟩,⟨Z1131,Z2272,Z3644,(R Z6458 u88 88)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z7444 u16 16) u80 80),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u29 Z1468 29),(R u113 Z2549 113),(R (R Z5051 u60 60) u124 124)⟩,⟨Z510,Z1765,(R u103 Z2832 103),Z5734⟩,⟨(R (R Z904 u17 17) u20 20),(R u109 Z2115 109),Z3355,(R Z6158 u71 71)⟩,⟨Z1192,(R u109 Z2313 109),Z3763,Z6594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7078 u16 16) u71 71) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1321,(R u126 (R u109 Z2361 109) 126),Z3875⟩,⟨⟨(R Z297 u102 102),(R (R Z7486 u16 16) u80 80),(R Z297 u102 102),(R Z297 u102 102)⟩,(R u93 Z1528 93),(R u113 Z2603 113),(R (R Z5257 u63 63) u127 127)⟩,⟨Z565,(R u40 Z1830 40),Z2893,(R (R Z5863 u60 60) u124 124)⟩,⟨(R Z988 u81 81),Z2183,Z3495,(R (R Z6298 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7300 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1358,(R Z2458 u16 16),Z4819⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z7738,(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,(R u93 Z1580 93),(R u84 Z2661 84),(R (R Z5520 u63 63) u127 127)⟩,⟨(R Z612 u80 80),Z1859,(R u126 Z2990 126),Z6018⟩,⟨(R u29 Z1044 29),Z2241,Z3594,Z6390⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7421 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1416,(R u113 Z2511 113),Z4962⟩,⟨Z492,(R (R Z1656 u80 80) u88 88),(R u126 Z2775 126),(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R Z719 u80 80),(R (R u103 (R Z2026 u71 71) 103) u104 104),Z3284,Z6090⟩,⟨(R Z1144 u88 88),Z2281,Z3691,(R Z6486 u88 88)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z7450 u16 16) u80 80),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u93 Z1485 93),(R u113 Z2553 113),(R (R Z5114 u63 63) u127 127)⟩,⟨Z519,(R u103 Z1796 103),(R u40 Z2846 40),(R (R Z5742 u63 63) u127 127)⟩,⟨(R u84 Z920 84),Z2136,Z3385,Z6182⟩,⟨(R (R Z1198 u71 71) u88 88),(R u109 Z2318 109),Z3795,(R (R (R Z6733 u16 16) u71 71) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6787 u16 16) u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1217,(R u109 Z2326 109),Z3823⟩,⟨⟨Z247,(R (R Z7459 u16 16) u80 80),Z247,Z247⟩,(R u93 Z1493 93),(R u113 Z2558 113),(R (R Z5180 u60 60) u124 124)⟩,⟨Z545,(R Z1815 u97 97),Z2853,(R (R Z5776 u60 60) u124 124)⟩,⟨Z927,Z2159,Z3451,Z6210⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7139 u71 71),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1342,(R u45 Z2395 45),Z4758⟩,⟨⟨Z353,Z7533,Z353,Z353⟩,(R u126 (R u93 Z1533 93) 126),(R u113 Z2615 113),(R (R Z5307 u60 60) u124 124)⟩,⟨Z579,(R u40 Z1835 40),(R Z2942 u125 125),Z5954⟩,⟨(R u84 Z1024 84),Z2198,Z3505,(R (R Z6326 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7356,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1370,(R Z2484 u80 80),Z4861⟩,⟨(R u1 Z408 1),(R u93 Z1593 93),(R Z2675 u124 124),(R (R Z5571 u63 63) u127 127)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 (R u103 Z1911 103) 109),(R (R Z3046 u124 124) u127 127),(R (R Z6042 u16 16) u80 80)⟩,⟨(R u93 Z1083 93),Z2249,Z3618,Z6414⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1440,(R u49 Z2524 49),(R (R Z5001 u63 63) u127 127)⟩,⟨Z502,(R Z1736 u33 33),(R (R Z2812 u39 39) u63 63),(R (R Z5695 u60 60) u124 124)⟩,⟨(R Z747 u16 16),(R u40 (R u38 Z2043 38) 40),Z3317,(R Z6118 u71 71)⟩,⟨Z1154,(R Z2292 u124 124),Z3733,Z6542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6939 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1281 93),(R u45 Z2333 45),Z3847⟩,⟨⟨Z284,(R (R Z7471 u16 16) u80 80),Z284,Z284⟩,(R u29 Z1501 29),(R u49 Z2578 49),(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z556,Z1822,Z2868,(R (R Z5840 u60 60) u124 124)⟩,⟨(R (R Z959 u17 17) u20 20),Z2171,Z3460,Z6242⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7196 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1348,(R u109 (R u103 Z2419 103) 109),Z4799⟩,⟨⟨Z359,(R Z7647 u88 88),Z359,Z359⟩,Z1553,(R Z2649 u60 60),(R (R Z5453 u63 63) u127 127)⟩,⟨(R Z588 u16 16),Z1846,(R (R Z2969 u60 60) u62 62),Z5974⟩,⟨(R u84 Z1031 84),Z2220,Z3545,(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7409 u16 16) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1395,(R u49 Z2490 49),Z4890⟩,⟨Z459,(R Z1627 u16 16),(R Z2731 u125 125),(R (R Z5597 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u40 (R u38 Z1937 38) 40),(R u126 Z3195 126),Z6058⟩,⟨Z1107,Z2260,Z3639,Z6438⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z7438 u16 16) u80 80),(R u84 Z173 84),(R u84 Z173 84)⟩,(R u84 Z1450 84),(R u49 Z2530 49),(R (R Z5039 u60 60) u124 124)⟩,⟨Z507,(R (R Z1761 u97 97) u102 102),Z2820,(R (R Z5714 u60 60) u124 124)⟩,⟨(R Z773 u80 80),(R u40 (R Z2055 u39 39) 40),Z3351,(R Z6142 u71 71)⟩,⟨Z1165,(R u45 Z2299 45),Z3759,Z6562⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z7072 u16 16) u71 71) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u93 Z1293 93),(R u109 Z2356 109),Z3861⟩,⟨⟨Z294,(R (R Z7477 u16 16) u80 80),Z294,Z294⟩,(R u29 Z1506 29),(R u49 Z2590 49),(R (R Z5246 u63 63) u127 127)⟩,⟨Z561,Z1827,(R (R Z2889 u88 88) u104 104),(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u84 Z972 84),Z2178,Z3489,Z6270⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7259,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1355,(R u40 Z2443 40),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨(R u40 Z366 40),Z7692,(R u40 Z366 40),(R u40 Z366 40)⟩,(R u29 Z1564 29),(R (R Z2653 u20 20) u60 60),(R (R Z5503 u60 60) u124 124)⟩,⟨Z594,Z1853,(R u126 Z2979 126),Z5994⟩,⟨(R (R u84 Z1038 84) u88 88),Z2236,Z3582,Z6374⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7416 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1412,(R u49 Z2496 49),(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z478,(R Z1632 u16 16),(R u126 Z2769 126),(R (R Z5642 u63 63) u127 127)⟩,⟨(R Z695 u16 16),(R u103 Z2020 103),(R u126 (R Z3208 u125 125) 126),Z6075⟩,⟨Z1140,Z2273,Z3649,(R Z6470 u88 88)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z7446 u16 16) u80 80),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u29 Z1469 29),(R u113 Z2550 113),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z511,(R (R Z1788 u33 33) u39 39),(R Z2835 u127 127),(R (R Z5735 u60 60) u124 124)⟩,⟨(R (R Z905 u17 17) u20 20),(R u109 Z2121 109),Z3357,(R Z6162 u71 71)⟩,⟨(R (R Z1195 u71 71) u88 88),(R u109 Z2314 109),Z3764,Z6630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z7080 u16 16) u71 71) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1322,(R u109 Z2362 109),Z3881⟩,⟨⟨(R Z298 u102 102),(R (R Z7488 u16 16) u80 80),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u93 Z1529 93),(R u113 Z2604 113),(R (R Z5267 u63 63) u127 127)⟩,⟨Z567,(R u40 Z1831 40),(R u49 Z2895 49),(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u84 Z1017 84),Z2184,Z3496,(R (R (R Z6302 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7301 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1359,Z2467,(R (R Z4823 u60 60) u124 124)⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z7756,(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,(R u93 Z1581 93),(R u84 Z2664 84),Z5522⟩,⟨(R Z616 u80 80),(R Z1867 u104 104),(R u126 Z2991 126),Z6022⟩,⟨(R u93 Z1070 93),Z2242,Z3613,Z6394⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1419,(R u113 Z2512 113),(R (R Z4965 u63 63) u127 127)⟩,⟨Z495,(R (R Z1657 u80 80) u88 88),(R u126 Z2778 126),(R (R Z5660 u60 60) u124 124)⟩,⟨(R Z720 u80 80),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R u126 Z3304 126),Z6094⟩,⟨(R Z1145 u88 88),Z2283,Z3708,Z6494⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z7451 u16 16) u80 80),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u93 Z1486 93),(R u113 Z2554 113),(R (R Z5126 u63 63) u127 127)⟩,⟨Z522,(R u103 Z1797 103),Z2847,(R (R Z5744 u60 60) u124 124)⟩,⟨(R u84 Z921 84),Z2150,Z3422,(R Z6186 u88 88)⟩,⟨(R (R Z1199 u71 71) u88 88),(R u109 Z2319 109),Z3799,(R (R (R Z6781 u16 16) u80 80) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6791 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R Z1224 u20 20),(R (R u109 Z2328 109) u125 125),Z3825⟩,⟨⟨(R u38 Z267 38),(R (R Z7468 u16 16) u80 80),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u93 Z1494 93),Z2575,(R (R Z5182 u63 63) u127 127)⟩,⟨Z550,Z1818,(R u40 Z2856 40),(R (R Z5778 u63 63) u127 127)⟩,⟨(R Z934 u81 81),Z2160,Z3452,Z6218⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7192 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1343,(R u109 Z2409 109),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨Z354,(R Z7568 u88 88),Z354,Z354⟩,(R u93 Z1534 93),(R u113 Z2616 113),(R (R Z5309 u63 63) u127 127)⟩,⟨Z580,(R u40 Z1836 40),Z2946,(R Z5958 u71 71)⟩,⟨(R u84 Z1025 84),Z2209,Z3506,(R (R Z6330 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7364,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1380,(R (R Z2485 u80 80) u104 104),(R (R Z4865 u60 60) u124 124)⟩,⟨(R u65 Z434 65),(R Z1604 u127 127),(R u49 Z2682 49),(R (R Z5576 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 (R u103 Z1912 103) 109),(R (R Z3047 u124 124) u127 127),Z6046⟩,⟨(R u93 Z1088 93),Z2253,Z3619,Z6422⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u84 Z1441 84),(R u49 Z2525 49),(R (R Z5009 u60 60) u124 124)⟩,⟨Z503,Z1752,(R u103 Z2816 103),(R (R Z5697 u63 63) u127 127)⟩,⟨(R Z748 u16 16),(R u40 (R u38 Z2044 38) 40),Z3318,(R (R Z6122 u71 71) u88 88)⟩,⟨Z1155,(R Z2293 u124 124),Z3737,Z6546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6944 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1286 93),(R u45 (R u38 Z2334 38) 45),Z3850⟩,⟨⟨Z285,(R (R Z7472 u16 16) u80 80),Z285,Z285⟩,(R u29 Z1502 29),(R u49 Z2579 49),(R (R Z5221 u63 63) u127 127)⟩,⟨Z557,(R u40 Z1823 40),Z2871,(R (R Z5842 u63 63) u127 127)⟩,⟨(R (R Z960 u17 17) u20 20),Z2175,Z3462,(R Z6246 u88 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7200 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1349,(R u109 Z2421 109),Z4800⟩,⟨⟨(R u40 Z360 40),(R Z7648 u88 88),(R u40 Z360 40),(R u40 Z360 40)⟩,(R u29 Z1554 29),(R (R Z2650 u20 20) u60 60),(R (R Z5461 u60 60) u124 124)⟩,⟨(R Z590 u16 16),Z1847,(R Z2970 u60 60),Z5978⟩,⟨(R u84 Z1035 84),Z2223,Z3546,Z6358⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1405,(R u49 Z2491 49),(R (R Z4891 u60 60) u124 124)⟩,⟨Z471,(R Z1629 u16 16),Z2734,(R (R Z5605 u60 60) u124 124)⟩,⟨Z671,(R u40 (R u38 Z1940 38) 40),(R u126 (R Z3205 u125 125) 126),Z6062⟩,⟨Z1108,Z2269,Z3641,Z6442⟩⟩,⟨⟨⟨Z174,(R (R Z7439 u16 16) u80 80),Z174,Z174⟩,(R u84 Z1453 84),(R u49 Z2531 49),(R (R Z5041 u63 63) u127 127)⟩,⟨Z508,(R Z1762 u97 97),(R u103 Z2823 103),(R (R Z5716 u63 63) u127 127)⟩,⟨(R (R Z774 u71 71) u80 80),(R u45 Z2084 45),Z3352,(R Z6146 u71 71)⟩,⟨Z1167,(R u45 Z2306 45),Z3760,Z6566⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z7075 u16 16) u71 71) u80 80),Z35,Z35⟩,(R u93 Z1299 93),(R u126 (R u109 Z2358 109) 126),Z3866⟩,⟨⟨(R Z295 u102 102),(R (R Z7481 u16 16) u80 80),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u29 Z1508 29),(R u49 Z2591 49),Z5254⟩,⟨Z562,Z1828,(R (R Z2890 u88 88) u104 104),(R (R Z5859 u63 63) u127 127)⟩,⟨Z979,Z2180,Z3491,Z6282⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7273,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1356,(R u40 Z2449 40),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u40 Z369 40),Z7693,(R u40 Z369 40),(R u40 Z369 40)⟩,(R u29 Z1565 29),(R (R Z2654 u20 20) u60 60),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z606,Z1854,Z2982,Z6002⟩,⟨(R (R u84 Z1040 84) u88 88),Z2237,Z3585,Z6378⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7417 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1413,(R u113 Z2506 113),Z4917⟩,⟨Z488,(R (R Z1653 u80 80) u88 88),(R u126 Z2771 126),(R (R Z5647 u60 60) u124 124)⟩,⟨Z714,(R (R u103 Z2024 103) u104 104),(R u126 (R Z3209 u125 125) 126),Z6078⟩,⟨(R Z1142 u88 88),Z2275,Z3651,(R Z6478 u88 88)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z7447 u16 16) u80 80),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u29 Z1483 29),(R u113 Z2551 113),(R (R Z5072 u63 63) u127 127)⟩,⟨Z512,(R Z1789 u33 33),Z2840,(R (R Z5737 u63 63) u127 127)⟩,⟨(R (R Z906 u17 17) u20 20),(R u109 Z2122 109),Z3359,(R (R Z6174 u16 16) u80 80)⟩,⟨(R Z1196 u88 88),(R u109 Z2315 109),Z3793,Z6638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7108 u71 71) u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1327,(R u126 (R u109 Z2365 109) 126),Z4736⟩,⟨⟨(R Z299 u102 102),Z7512,(R Z299 u102 102),(R Z299 u102 102)⟩,(R u126 (R u93 Z1530 93) 126),(R u113 Z2612 113),(R (R Z5274 u60 60) u124 124)⟩,⟨Z568,Z1832,(R u113 Z2921 113),(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u84 Z1018 84),Z2185,Z3498,(R (R Z6306 u16 16) u80 80)⟩⟩,⟨⟨⟨Z87,(R (R Z7305 u16 16) u80 80),Z87,Z87⟩,Z1360,Z2473,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),Z7784,(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104)⟩,(R u93 Z1582 93),(R u84 Z2667 84),(R (R Z5531 u63 63) u127 127)⟩,⟨(R Z617 u80 80),(R Z1869 u104 104),(R Z2996 u124 124),(R Z6030 u71 71)⟩,⟨(R u93 Z1076 93),Z2243,Z3614,Z6398⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1425,(R u113 Z2515 113),(R (R Z4988 u60 60) u124 124)⟩,⟨Z497,(R (R Z1658 u80 80) u88 88),(R Z2783 u102 102),(R (R Z5662 u63 63) u127 127)⟩,⟨(R Z721 u80 80),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R u126 Z3305 126),(R Z6106 u71 71)⟩,⟨Z1146,Z2286,Z3710,Z6498⟩⟩,⟨⟨⟨Z194,(R (R Z7454 u16 16) u80 80),Z194,Z194⟩,(R u93 Z1487 93),(R u113 Z2555 113),(R (R Z5137 u63 63) u127 127)⟩,⟨Z524,(R u103 Z1798 103),Z2849,(R (R Z5747 u60 60) u124 124)⟩,⟨(R u84 Z923 84),Z2151,Z3432,Z6194⟩,⟨Z1203,(R u109 Z2321 109),Z3800,(R (R Z6783 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6886 u16 16) u71 71) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1226 u20 20),(R u45 Z2330 45),Z3830⟩,⟨⟨Z275,(R (R Z7469 u16 16) u80 80),Z275,Z275⟩,(R u93 Z1496 93),(R u49 Z2576 49),(R (R Z5187 u60 60) u124 124)⟩,⟨Z551,(R u40 Z1819 40),(R u40 Z2859 40),(R (R Z5783 u60 60) u124 124)⟩,⟨Z936,Z2162,Z3454,(R (R Z6234 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7193 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1344,(R u109 (R u103 Z2410 103) 109),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨Z356,Z7578,Z356,Z356⟩,(R u126 (R u93 Z1535 93) 126),(R u113 Z2617 113),(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z581,(R u40 Z1837 40),(R (R Z2967 u60 60) u62 62),Z5962⟩,⟨(R u84 Z1029 84),Z2210,Z3527,(R (R Z6342 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7401 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1381,(R (R Z2486 u80 80) u104 104),(R (R Z4886 u60 60) u124 124)⟩,⟨(R u65 Z440 65),Z1606,(R u113 Z2708 113),(R (R Z5583 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u40 (R u38 Z1925 38) 40),(R (R Z3048 u124 124) u127 127),Z6050⟩,⟨(R Z1091 u81 81),Z2255,Z3620,Z6426⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z7434 u16 16) u80 80),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1442,(R u49 Z2526 49),(R (R Z5018 u60 60) u124 124)⟩,⟨Z504,(R (R Z1759 u97 97) u102 102),Z2817,(R (R Z5702 u60 60) u124 124)⟩,⟨(R (R Z771 u71 71) u80 80),(R u40 (R u38 Z2045 38) 40),Z3328,(R Z6130 u71 71)⟩,⟨Z1158,(R Z2294 u124 124),Z3756,Z6554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7069 u16 16) u71 71) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1287 93),(R u45 Z2336 45),Z3854⟩,⟨⟨Z287,(R (R Z7474 u16 16) u80 80),Z287,Z287⟩,(R u29 Z1503 29),(R u49 Z2588 49),(R (R Z5232 u60 60) u124 124)⟩,⟨Z559,(R u40 Z1824 40),Z2877,(R (R Z5847 u60 60) u124 124)⟩,⟨(R u84 Z967 84),Z2176,Z3463,Z6254⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7248,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1353,(R u109 (R u103 Z2423 103) 109),Z4803⟩,⟨⟨(R u40 Z363 40),(R Z7673 u88 88),(R u40 Z363 40),(R u40 Z363 40)⟩,(R u29 Z1555 29),(R Z2651 u20 20),(R (R Z5463 u63 63) u127 127)⟩,⟨(R Z591 u16 16),Z1848,(R (R Z2972 u60 60) u62 62),Z5986⟩,⟨(R (R u84 Z1036 84) u88 88),Z2224,Z3547,Z6362⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7413 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1406,(R u49 Z2492 49),(R (R Z4895 u60 60) u124 124)⟩,⟨Z472,(R Z1630 u16 16),(R u126 Z2762 126),(R (R Z5607 u63 63) u127 127)⟩,⟨(R Z692 u16 16),(R u38 Z1949 38),(R u126 (R Z3206 u125 125) 126),Z6066⟩,⟨Z1119,Z2270,Z3642,(R Z6454 u88 88)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z7442 u16 16) u80 80),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1462 u124 124),(R u49 Z2532 49),(R (R Z5044 u60 60) u124 124)⟩,⟨Z509,(R (R Z1763 u97 97) u102 102),(R u103 Z2829 103),Z5733⟩,⟨Z883,(R u109 Z2110 109),Z3353,(R Z6154 u71 71)⟩,⟨Z1172,(R u45 Z2312 45),Z3762,Z6590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7076 u16 16) u71 71) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1307,(R u109 Z2359 109),Z3868⟩,⟨⟨(R Z296 u102 102),(R (R Z7484 u16 16) u80 80),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u93 Z1527 93),(R u113 Z2602 113),(R (R Z5255 u60 60) u124 124)⟩,⟨Z563,(R u40 Z1829 40),(R (R Z2891 u88 88) u104 104),(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z980,Z2182,Z3493,(R (R Z6294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7298 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1357,(R u40 Z2452 40),Z4816⟩,⟨⟨(R u40 Z372 40),Z7696,(R u40 Z372 40),(R u40 Z372 40)⟩,(R u29 Z1567 29),Z2660,(R (R Z5518 u60 60) u124 124)⟩,⟨Z607,Z1858,(R u126 Z2989 126),Z6014⟩,⟨(R (R u84 Z1041 84) u88 88),Z2238,Z3589,Z6386⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7419 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1414,(R u113 Z2507 113),(R (R Z4920 u63 63) u127 127)⟩,⟨Z491,(R Z1654 u88 88),Z2773,(R (R Z5649 u63 63) u127 127)⟩,⟨Z715,(R (R u103 (R Z2025 u71 71) 103) u104 104),Z3264,Z6086⟩,⟨(R Z1143 u88 88),Z2279,Z3672,(R Z6482 u88 88)⟩⟩,⟨⟨⟨Z185,(R (R Z7448 u16 16) u80 80),Z185,Z185⟩,(R u93 Z1484 93),(R u113 Z2552 113),(R (R Z5112 u60 60) u124 124)⟩,⟨Z518,(R (R Z1791 u33 33) u39 39),(R u40 Z2843 40),(R (R Z5740 u60 60) u124 124)⟩,⟨(R (R Z907 u17 17) u20 20),(R u109 Z2128 109),Z3382,Z6178⟩,⟨(R (R Z1197 u71 71) u88 88),(R u109 Z2317 109),Z3794,(R (R Z6716 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7128 u71 71),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1335,(R u45 Z2383 45),(R (R Z4748 u60 60) u124 124)⟩,⟨⟨Z321,Z7522,Z321,Z321⟩,(R u93 Z1531 93),(R u113 Z2613 113),Z5299⟩,⟨Z573,Z1833,(R u113 Z2927 113),Z5879⟩,⟨(R u84 Z1019 84),Z2187,Z3500,(R (R Z6310 u16 16) u80 80)⟩⟩,⟨⟨⟨Z88,Z7343,Z88,Z88⟩,Z1368,(R Z2482 u104 104),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),Z7833,(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104)⟩,(R u93 Z1590 93),(R u84 Z2670 84),(R (R Z5539 u60 60) u124 124)⟩,⟨Z618,(R Z1870 u104 104),(R Z3023 u60 60),Z6034⟩,⟨(R u93 Z1077 93),Z2246,Z3615,(R Z6402 u88 88)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7428 u16 16) u80 80) u88 88),Z141,Z141⟩,(R (R Z1437 u20 20) u60 60),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4990 u63 63) u127 127)⟩,⟨Z499,Z1712,(R Z2810 u39 39),(R (R Z5692 u63 63) u127 127)⟩,⟨Z722,(R u40 (R u38 Z2041 38) 40),(R u126 Z3306 126),(R (R (R Z6110 u16 16) u71 71) u80 80)⟩,⟨(R Z1147 u88 88),(R Z2289 u124 124),Z3715,Z6506⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7455 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1490 93),(R u113 Z2556 113),(R (R Z5145 u60 60) u124 124)⟩,⟨Z536,(R u103 Z1808 103),(R u40 Z2850 40),(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R u84 Z924 84),Z2156,Z3433,Z6198⟩,⟨Z1215,(R u109 Z2322 109),Z3818,(R (R Z6784 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14718 ok14718)
