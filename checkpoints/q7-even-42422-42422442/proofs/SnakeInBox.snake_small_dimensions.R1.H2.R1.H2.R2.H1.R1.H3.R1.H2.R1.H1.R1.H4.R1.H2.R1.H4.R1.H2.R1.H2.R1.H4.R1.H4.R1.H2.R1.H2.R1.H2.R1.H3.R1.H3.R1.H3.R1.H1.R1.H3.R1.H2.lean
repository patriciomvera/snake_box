import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 1297089471254331416) (lf 139651399532616) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819226783) (lf 1130493675819008012) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 9445831918823750402056) (lf 876645) (lf 876645))) (node (node (lf 900803497552822404) (lf 3424565) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884109) (lf 112160655638556) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 1130538756333289492) (lf 14027399305) (lf 14027399305)) (node (lf 16175145161) (lf 7674638249566820237332) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 116561118134336) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432137) (lf 1153012774474874918) (lf 14027432137) (lf 14027432137)) (node (lf 62129722499121) (lf 9445525689442251440164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910025) (lf 112160789856286) (lf 1677910025) (lf 1677910025)) (node (lf 12416639157) (lf 9371846809433940754486) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1108013062084804712) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 8707908134668730171440) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 7084252369413516525592) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151800) (lf 1130534357749841932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 9445525676248111906828) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217674763) (lf 3408193) (lf 42334217674763) (lf 42334217674763)) (node (lf 97318524510375) (lf 7822320292945868685340) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 1062934734277804054) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873101) (lf 9076843000750429503508) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108257235077) (lf 3375485) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 117661971955796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1107982275759226928) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 9002947946860493013028) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101165338640532) (lf 1966192) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548459) (lf 8855401035659521736776) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1130538762373087342) (lf 2056395) (lf 2056395)) (node (lf 140753999134904) (lf 9003074058645175894072) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 117657945423896) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 882790748645785614) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 6051207674188580175886) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715618958) (lf 7822320294045380313118) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 882795697320525860) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143666995246) (lf 9002803823975835500566) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84022336846697872777953286) (lf 1245208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 7822284272944942678060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 1153059505665212472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913395) (lf 8707655927592038826022) (lf 7986913395) (lf 7986913395))) (node (node (lf 85837127663780156267462668) (lf 112161863598126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 1130484879457419272) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 7674521149379438624776) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893308837950) (lf 9445795923012080205892) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 11208351879) (lf 11208351879)) (node (lf 90673421184014633310388236) (lf 7896071238244798824472) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 126458200129670) (lf 1130494775867523092) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040911015) (lf 6051207677487115059220) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3228009) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995961004) (lf 105565196386356) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730767) (lf 792724804284579878) (lf 16040730767) (lf 16040730767)) (node (lf 1974385) (lf 9445804904922567524374) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 98966515908636) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 8855355985369596788782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 1130531063778312272) (lf 6510272597) (lf 6510272597)) (node (lf 1103514964915290292) (lf 9445795906519405789222) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 855771350710796430) (lf 116560447045686) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 1130531058946473992) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 9002839845076273135624) (lf 2089183) (lf 2089183)) (node (lf 70927023611969) (lf 9076897092324469669996) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 1315079681447600132) (lf 131955086458956) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1581121) (lf 1130500272888872972) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 6051198665889813790732) (lf 942187) (lf 942187))) (node (node (lf 109961364447364) (lf 3178809) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709976289488486540) (lf 131951865233436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 1130493676490096662) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 7674674278363839266836) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237074) (lf 3309941) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325255864357) (lf 139650862661696) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 882802294390292528) (lf 16174948553) (lf 16174948553)) (node (lf 70926083956785) (lf 9076626836764408348708) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 31337759285257) (lf 131951999451166) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 7822338327135587500096) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 1071986464089030764) (lf 1827037) (lf 1827037)) (node (lf 17249001717) (lf 9003074054247129382960) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 2483134469) (lf 2483134469)) (node (lf 1324114369164140550) (lf 7084261376612771282968) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1613893) (lf 1130538755796418572) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 9002839847275296391180) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270128132100) (lf 3178821) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221927) (lf 8855401011470265925660) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132727140365) (lf 1130537656955863062) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057627309) (lf 9445804903823055896596) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136348821) (lf 3473789) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 131955757547606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 1130511270958104632) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856689) (lf 8781695104366632828964) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 8855392030659290234956) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1153059509691744372) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 9445831945212029468728) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 7084333434206809341976) (lf 1417261) (lf 1417261)) (node (lf 1026932878649892996) (lf 1044920335231418382) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449944167) (lf 7231862345302922264590) (lf 7449944167) (lf 7449944167))) (node (node (lf 1215988393071165446) (lf 3293529) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 62125695688749) (lf 98967589650476) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 1130517866685792292) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 7674728322658879438870) (lf 16175194347) (lf 16175194347))) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669491) (lf 8855337969871575646252) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 1130531062973005892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 7674728331454972461094) (lf 16577880275) (lf 16577880275))) (node (node (lf 846763051944411276) (lf 139649654702126) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 1130493675550572552) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 7674584199774221926408) (lf 8523620447) (lf 8523620447)) (node (lf 141304358887615) (lf 8781695128555888640080) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1368199) (lf 3260711) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 8855337958876459368472) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 1130504671472320532) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 6125057704176870785044) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 3195245) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131954281685164) (lf 117659824472116) (lf 131954281685164) (lf 131954281685164)) (node (lf 1826959) (lf 1130511269750145062) (lf 1826959) (lf 1826959)) (node (lf 62129856946225) (lf 7231871364596804927524) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551489900690) (lf 112160655638556) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 8264961099116549947444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272537) (lf 1130534362313244752) (lf 6510272537) (lf 6510272537)) (node (lf 13798732086116386390102) (lf 8560118009296671146032) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 8191210140077751713934) (lf 109964048269376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 1130534357481406472) (lf 4228309039) (lf 4228309039)) (node (lf 8657838161) (lf 8707745983091911983112) (lf 8657838161) (lf 8657838161)) (lf 17249067249)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608644) (lf 139652204838996) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8657575985) (lf 1130511268005314572) (lf 8657575985) (lf 8657575985)) (node (lf 1990885) (lf 6125057699778824273932) (lf 1990885) (lf 1990885))) (node (node (lf 5033287691) (lf 3359035) (lf 5033287691) (lf 5033287691)) (node (lf 26941189316623) (lf 6715398554930970476572) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 1130500273559961622) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 7674728321559367811092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 3228023) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 123158724870216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 1044931880975925296) (lf 132506252353741) (lf 132506252353741)) (node (lf 111225898279994892218925104) (lf 8707745998485074772004) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 204809) (lf 1474612) (lf 204809) (lf 204809)) (node (lf 864792845495992472) (lf 8855392024062220468288) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 1108015258624950299) (lf 1810587) (lf 1810587)) (node (lf 17249001657) (lf 8560172056890246201400) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4630814725) (lf 3260687) (lf 4630814725) (lf 4630814725)) (node (lf 100067236438150) (lf 8264852997332330070040) (lf 100067236438150) (lf 100067236438150)) (node (lf 11953940561512800755716) (lf 698140415144149006) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906709733) (lf 8560226075896518934540) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3293509) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971431) (lf 123155906297886) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 1153059503383511062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218401956012) (lf 7231862349700968775702) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772796951) (lf 139654083887216) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135043605) (lf 1130531062167699512) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 8781713118765142343716) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1302683) (lf 116559775957036) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 8265105231896812109908) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 7674476113383164837896) (lf 761941) (lf 761941)) (node (lf 1711438234930479196) (lf 9076734940747651481668) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 1543626759) (lf 1543626759)) (node (lf 26941055082509) (lf 6715425574329711493144) (lf 26941055082509) (lf 26941055082509)) (node (lf 1892553) (lf 1071941932995690510) (lf 1892553) (lf 1892553)) (node (lf 7449927719) (lf 9076536752677232869390) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448981879698046982) (lf 3539291) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124835161333678124) (lf 117659287601196) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854109071898132620) (lf 1130533259848810532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734831) (lf 9002947939163911618582) (lf 17114734831) (lf 17114734831))) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 9371864818334892130348) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054807) (lf 1130534361507938372) (lf 6376054807) (lf 6376054807)) (node (lf 7852679221) (lf 8560226090190170095654) (lf 7852679221) (lf 7852679221))) (node (node (lf 8117414155484147122316) (lf 112162266251316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499741) (lf 1130500272620437512) (lf 499741) (lf 499741)) (node (lf 8523603999) (lf 8707610875103090622472) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 9445795929609149972560) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205143286557491204) (lf 3391789) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 9371900836136794882072) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047094345) (lf 1130517865612050452) (lf 7047094345) (lf 7047094345)) (node (lf 1621353597059760200) (lf 7674584206371291693076) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 3244399) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130531060959739942) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202577) (lf 6789194542823244169252) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1253401) (lf 139648446742556) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 8855355988668131672116) (lf 31339772813337) (lf 31339772813337)) (node (lf 5704851481) (lf 1130538760359821392) (lf 5704851481) (lf 5704851481)) (node (lf 13798732086115580952630) (lf 7674728336952530599984) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 4362330137) (lf 123158187999296) (lf 4362330137) (lf 4362330137)) (node (lf 8523341855) (lf 1130538755527983112) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 8781587002582412951560) (lf 141302345474257) (lf 141302345474257)) (lf 141304358772929)))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 1204363) (lf 1204363)) (node (lf 125356406571173) (lf 139653010145376) (lf 125356406571173) (lf 125356406571173)) (node (lf 141300197728433) (lf 1130531059214909452) (lf 141300197728433) (lf 141300197728433)) (node (lf 133056612319460) (lf 8560027917512914272268) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 11476787339) (lf 3506491) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 7822230220953321111580) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 936833944711200790) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 8560226080294565445652) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321931657349) (lf 3342711) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025317) (lf 117661435084876) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1071953478740197424) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 9445615761434799013924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462613) (lf 1671244) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 8265060189303468556360) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1099009161364930670) (lf 1826971) (lf 1826971)) (node (lf 16443580601) (lf 8707800052675719594040) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221568645) (lf 3195157) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 747682759824424974) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 8781713105571002810380) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907278172292) (lf 3178833) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010555477762724118670) (lf 7527055295275178770462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 792723704772952100) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 9002749780780306956310) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 1130534360702631992) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445818464107210014896) (lf 9076897052742051069988) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1946329101) (lf 98967723868206) (lf 1946329101) (lf 1946329101)) (node (lf 2056347) (lf 1130480481410842632) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 7674512142180183867400) (lf 15101305045) (lf 15101305045)) (node (lf 1711431637323710524) (lf 9445777908613570691140) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 8264952076524132401176) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503794311) (lf 1130485979774369812) (lf 15503794311) (lf 15503794311)) (node (lf 1908967) (lf 9445561706144642564110) (lf 1908967) (lf 1908967))) (node (node (lf 96217938911367) (lf 3195235) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 117659421818926) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730827) (lf 1130537657895387172) (lf 16040730827) (lf 16040730827)) (node (lf 17114718439) (lf 8781713111068560949270) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782161559) (lf 86871887822876) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 7822239238048180518958) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577716439) (lf 1130538759554515012) (lf 16577716439) (lf 16577716439)) (node (lf 16443662517) (lf 8707908129171172032550) (lf 16443662517) (lf 16443662517))) (node (node (lf 34636696838159) (lf 139650057355316) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 1130511267736879112) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 8707655911099364409352) (lf 15101321375) (lf 15101321375)) (node (lf 8658083937) (lf 9076861061328427384936) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1188989885655097348) (lf 3211569) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 103915728511117) (lf 95667980976156) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 1130533258775068692) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 9445471637450629873684) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29139004465171) (lf 3342703) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308953267) (lf 123157516910646) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 1130534359494672422) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 8707655926492527198244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910025) (lf 98966650126366) (lf 1677910025) (lf 1677910025)) (node (lf 1405158271937331224) (lf 7822284278442500816950) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1549291054145634328) (lf 1130533264412213352) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17114783975) (lf 9076680886557006659632) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509797401) (lf 116561655005256) (lf 6509797401) (lf 6509797401)) (node (lf 17114341567) (lf 698139315498287116) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 9445777875628221857800) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141303419248833))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1297089473536049176) (lf 116561923440716) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325167) (lf 747682759690207244) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 9445840926023005159432) (lf 942181) (lf 942181))) (node (node (lf 109960357789828) (lf 3359031) (lf 109960357789828) (lf 109960357789828)) (node (lf 6936768500368374268044) (lf 116558702215196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012041) (lf 1153006726691160084) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 8560081965106489327636) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 3178869) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 117660629778496) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206733) (lf 1153059504457252902) (lf 15101206733) (lf 15101206733)) (node (lf 70926084153425) (lf 7231952429390097743908) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3825410071) (lf 116558836432926) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719513) (lf 7822320312737077985344) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 1130538761970434152) (lf 761883) (lf 761883)) (node (lf 16577650871) (lf 8781695110963702595632) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 2483101701) (lf 2483101701)) (node (lf 1324087980348203014) (lf 7379400274593406222360) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1153027620231151792) (lf 1098963530625744908) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 7231952416195958210572) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3473729) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 8265042150715703230492) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 1130533258909286422) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507057873069) (lf 9445777882225291624468) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 131955623329876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771796639890) (lf 1130538758212337712) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507191877809) (lf 9076734923155465437220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 828746454143238280) (lf 2080894) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 8855446071655795523656) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1153052356893474926) (lf 1663131) (lf 1663131)) (node (lf 135256306679992) (lf 9076861034940148318264) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 123155503644696) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 1130511268139532302) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 6125057700878335901710) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707908) (lf 3178841) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 8265042151815214858270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1130511269615927332) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541573166) (lf 9445525681745670045718) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 84023517438318590189256710) (lf 94568200896536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 8855301941074556616748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 936856485035114564) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 8781442903887011250214) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386137229) (lf 116559910174766) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 698140414741495816) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 8707538817509052563464) (lf 14832738461) (lf 14832738461)) (node (lf 14093889002892771967038) (lf 9445831951809099235396) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1171591) (lf 3162407) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 8855301930079440338968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 792718756500865044) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 7674521155976508391444) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 3260777) (lf 1204243) (lf 1204243)) (node (lf 131953275027628) (lf 109963242962996) (lf 131953275027628) (lf 131953275027628)) (node (lf 1958091) (lf 1130500274633703462) (lf 1958091) (lf 1958091)) (node (lf 62129856946281) (lf 9445831926520331796502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 100066027552796) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 9371900848231422787630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167561) (lf 1062963871671484496) (lf 5839167561) (lf 5839167561)) (node (lf 2023543) (lf 9445804913718660546598) (lf 2023543) (lf 2023543))) (node (node (lf 999886538786652302) (lf 123157516910646) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 1062934733338279944) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 9445561702846107680776) (lf 1826975) (lf 1826975)) (node (lf 8657969249) (lf 9445831973799331790956) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 1315106070263595045) (lf 139651667968076) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4362543153) (lf 828747552983023628) (lf 4362543153) (lf 4362543153)) (node (lf 1594336947366314084) (lf 8559955859918876213260) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1138699) (lf 3211577) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 139648446742556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 747682760361295894) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 8560117993903508357140) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 3342709) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 112163608428616) (lf 64325255864341) (lf 64325255864341)) (node (lf 16175079633) (lf 1130511270421233712) (lf 16175079633) (lf 16175079633)) (node (lf 111225344864161882050265136) (lf 9445561718239270469668) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1677893641) (lf 139648580960286) (lf 1677893641) (lf 1677893641)) (node (lf 12953526453) (lf 8855355995265201438784) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 1130534364192292972) (lf 1810643) (lf 1810643)) (node (lf 16577896681) (lf 9076861030542101807152) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 7379409281792660979736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734412161093) (lf 1153006726154289164) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 9445561705045130936332) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 3195205) (lf 95118293049483) (lf 95118293049483)) (node (lf 131404458762415) (lf 94568603549726) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162573) (lf 1107970730551590934) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218402152652) (lf 6125057705276382412822) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283269) (lf 3506557) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 139652339056726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7852433477) (lf 936849887965347896) (lf 7852433477) (lf 7852433477)) (node (lf 141303419347153) (lf 9003056033251550101540) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 237595) (lf 105564659515436) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 8855401037858544992332) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 1153059509825962102) (lf 794717) (lf 794717)) (node (lf 2056435) (lf 8560226106682844512324) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131661) (lf 7822203197156533583896) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276696404100) (lf 1130531059349127182) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986815079) (lf 7674584203072756809742) (lf 7986815079) (lf 7986815079))) (node (node (lf 1215997189164187654) (lf 3342681) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 62126769446959) (lf 109962706092076) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132676) (lf 1044925283906158628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090799) (lf 8707745990788493377558) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834835) (lf 105563317338136) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 9371846803936382615596) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 1062957274601717828) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 8560172046994641551398) (lf 16577880243) (lf 16577880243))) (node (node (lf 990878240020267148) (lf 100067638165556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499765) (lf 747682759421771784) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 8707601867903835865096) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099734106334) (lf 9445777915210640457808) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 7822338305145354944536) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 882790749048438804) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960349040712) (lf 6493992585651732906004) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 1958031) (lf 936839992360697894) (lf 1958031) (lf 1958031)) (node (lf 70926084202601) (lf 7674593222366639472676) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7896026202252887867526) (lf 116558702215196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 7527136372163099492404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839069209) (lf 1098992668690514000) (lf 5839069209) (lf 5839069209)) (node (lf 13798732086116386390070) (lf 8707691961886615994416) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 2080612377) (lf 112163071557696) (lf 2080612377) (lf 2080612377)) (node (lf 8523341879) (lf 1098963530357309448) (lf 8523341879) (lf 8523341879)) (node (lf 794705) (lf 9445615746041636225032) (lf 794705) (lf 794705)) (lf 17249067233)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 131955757547606) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 936833944040112140) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925351) (lf 6493992581253686394892) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 7527055294175667142684) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 1130504671606538262) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8560172037099036901396) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 131954818023496) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353737) (lf 1130531061630828592) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 8781532974780047196196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 466969) (lf 1490998) (lf 466969) (lf 466969)) (node (lf 499763) (lf 8855446067257749012544) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 1108015261108060268) (lf 1827027) (lf 1827027)) (node (lf 16577798329) (lf 8707746009480191049784) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9463472261) (lf 3424531) (lf 9463472261) (lf 9463472261)) (node (lf 126455515504774) (lf 95667712540696) (lf 126455515504774) (lf 126455515504774)) (node (lf 11953940565910847266820) (lf 1130485979371716622) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443580645) (lf 9445669791436188024844) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3342661) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971407) (lf 131951999451166) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 747687708499165220) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 7674584207470803320854) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 7379481350381815316524) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 1062950677531951160) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132506789224625) (lf 9076861023945032040484) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269907) (lf 123156845821996) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 9372026969911710318676) (lf 2056371) (lf 2056371)) (node (lf 761933) (lf 9445363544462503018504) (lf 761933) (lf 761933)) (node (lf 1711438234930479164) (lf 9445669822222513602628) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 2617368583) (lf 3178785) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 7379508360984463310872) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646727) (lf 1130534357884059662) (lf 1646727) (lf 1646727)) (node (lf 7986798631) (lf 7231916388498450808846) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369155862660497452) (lf 100067235512366) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8707854107422429315212) (lf 1071946881670430756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 9445669796933746163734) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 8855392013067104190508) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667543) (lf 1098986071620747332) (lf 7986667543) (lf 7986667543)) (node (lf 7852433461) (lf 8707800042780114944038) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 828747552714588168) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 7231916385199915925512) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 9445831958406169002064) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188989884648439812) (lf 3457325) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915728511141) (lf 9371909843336049639448) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416009) (lf 1044920335634071572) (lf 5436416009) (lf 5436416009)) (node (lf 1621357445551800392) (lf 8560027921910960783380) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14161207443) (lf 3260783) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 109963377180726) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 1062940781927301158) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202545) (lf 7231916400593078714404) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 13745439023113) (lf 1294366) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 8855392017465150701620) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510157849) (lf 1153035864219058256) (lf 6510157849) (lf 6510157849)) (node (lf 17114783987) (lf 8560172052492199690288) (lf 17114783987) (lf 17114783987))) (node (node (lf 6509813785) (lf 131954281152576) (lf 6509813785) (lf 6509813785)) (node (lf 12953575607) (lf 1153006725885853704) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 9445669789237164769288) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17248952545)))) (node (node (node (node (lf 80273610948740) (lf 3260681) (lf 80273610948740) (lf 80273610948740)) (node (lf 125355869642884) (lf 139654083887216) (lf 125355869642884) (lf 125355869642884)) (node (lf 141300197695665) (lf 1062934733606715404) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 9076536751577721241612) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3522875) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 8264952078723155656732) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 1130517865746268182) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 9002947938064399990804) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 123158993305676) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 1130534360165761072) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 8560226089090658467876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094462601) (lf 1736788) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 8855355999663247949896) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (node (lf 17248886969) (lf 9002947957855609290808) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 109961363914776) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 792718756098211854) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 9076861010750892507148) (lf 15906676933) (lf 15906676933))) (node (node (lf 918820095354028164) (lf 3244369) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959783715651750) (lf 8855220868584682405918) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 1130500274499485732) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 9076536757075279380502) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650327059) (lf 3539327) (lf 30238650327059) (lf 30238650327059)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 1130537659237564472) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 7231916401692590342182) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4093878293) (lf 100067235512366) (lf 4093878293) (lf 4093878293)) (node (lf 9224227824150015983770) (lf 698136016694919176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 8707529810309797806088) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 8781713136357328388164) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 1892567) (lf 738675560972320788) (lf 1892567) (lf 1892567)) (node (lf 15638257831) (lf 8707908115977032499214) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480967) (lf 3228003) (lf 10671480967) (lf 10671480967)) (node (lf 132503030849709) (lf 131953073193006) (lf 132503030849709) (lf 132503030849709)) (node (lf 1827025) (lf 1130538757407031332) (lf 1827025) (lf 1827025)) (node (lf 16040911023) (lf 9003074039953478221846) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 1277980) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 7527136368864564609070) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 1153029267149291588) (lf 14967038103) (lf 14967038103)) (node (lf 16443547861) (lf 8781713119864653971494) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882882575) (lf 105565330604086) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685058205) (lf 936833943771676680) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 8781442887394336833544) (lf 1827031) (lf 1827031)) (node (lf 8658083905) (lf 9445831971600308535400) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 110511187370119) (lf 3244337) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812916909) (lf 98966515908636) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012101) (lf 1071941933398343700) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 7231871355800711905300) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509587) (lf 3375473) (lf 46731190509587) (lf 46731190509587)) (node (lf 1089971177462849682) (lf 131953610063926) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1513262256791060552) (lf 1130537658029604902) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129722695729) (lf 8781442902787499622436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825410071) (lf 100066161770526) (lf 3825410071) (lf 3825410071)) (node (lf 1405158271937314840) (lf 7896107283534492270646) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1549285556453179416) (lf 1071984265065775208) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17114783959) (lf 9445615768031868780592) (lf 17114783959) (lf 17114783959))) (node (node (lf 6510092317) (lf 117661166649416) (lf 6510092317) (lf 6510092317)) (node (lf 12819292335) (lf 1130484879725854732) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 9003074032256896827400) (lf 140752589668560) (lf 140752589668560)) (lf 1157564758318907584))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 1297089473536032792) (lf 117661435084876) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325151) (lf 1130494775330652172) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 6051171644292049518604) (lf 876647) (lf 876647))) (node (node (lf 900803497552822404) (lf 3408183) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 117658213859356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 1153059503249293332) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 8707655917696434176020) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 3195253) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 123158187999296) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948557) (lf 828759098861748272) (lf 16174948557) (lf 16174948557)) (node (lf 70926084153393) (lf 7674674287159932289060) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1677893641) (lf 117658348077086) (lf 1677893641) (lf 1677893641)) (node (lf 12953526455) (lf 8855337980866691924032) (lf 12953526455) (lf 12953526455)) (node (lf 778267) (lf 1153049058358591592) (lf 778267) (lf 778267)) (node (lf 140204310421687) (lf 9003056039848619868208) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164197927) (lf 86871619387416) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1153027620231119024) (lf 1130537656284774412) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 7674674273965792755724) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887652997285959254020) (lf 3522881) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015240155303) (lf 8855337961075482624028) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162629) (lf 1071941933532561430) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 9076861015148939018260) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626117) (lf 3416479) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 139652204838996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1153018272033013808) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 9445669804630327558180) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101165338640520) (lf 95669054717996) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056381) (lf 9372026963314640552008) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1153059509289091182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140753999036600) (lf 9445795916415010439224) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 13221798021) (lf 3326231) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 131951596797976) (lf 15772016811) (lf 15772016811)) (node (lf 1026937276964864197) (lf 936833944174329870) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9003074085041038983332) (lf 6493992582353198022670) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 9372026940224896368670) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 936838887815544859) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541540398) (lf 8707691947592964833302) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 84023517546404981246148614) (lf 95667712540696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 7527172396562072010796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364884) (lf 1130517868833275972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 9445525690541763067942) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572181645) (lf 123156980039726) (lf 121506572181645) (lf 121506572181645)) (node (lf 532541) (lf 1130485978969063432) (lf 532541) (lf 532541)) (node (lf 1008927826794610844) (lf 9445408580458776805384) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 14093884494345342271550) (lf 9445840959008353992772) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 9371810764144247308312) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416069) (lf 1130500273425743892) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 8707538824106122330132) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880044) (lf 112162266251316) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1663119) (lf 1130504672680280102) (lf 1663119) (lf 1663119)) (node (lf 70926084202605) (lf 6494001601647080685604) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6715326495144419672198) (lf 105563585773596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 9372026949020989390894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167513) (lf 1130533262801600592) (lf 5839167513) (lf 5839167513)) (node (lf 69826975260759) (lf 7231952435987167510576) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 999903581552459926) (lf 131953610063926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 1130533257969762312) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 7674728314962298044424) (lf 17114587295) (lf 17114587295)) (node (lf 8657969217) (lf 9445840980998586548332) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1161938600137375748) (lf 3350935) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315106069726666756) (lf 123159530176596) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 70922862534705) (lf 1130504670935449612) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 8707529812508821061644) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3277113) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 6641602571436743295004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249731208) (lf 1130494776001740822) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 8707691946493453205524) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 3162487) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 116561655005256) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 936845489918836784) (lf 123709085556937) (lf 123709085556937)) (node (lf 111225898279995991998988336) (lf 7674728330355460833316) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3825410069) (lf 1409068) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 7896161332227578953792) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 1099008061853302892) (lf 1810635) (lf 1810635)) (node (lf 16577896633) (lf 9445831940813982957616) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 7822131139562495524888) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565911115726917) (lf 1153059502712422412) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852564517) (lf 8560172032700990390284) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 3227973) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403519221903) (lf 95668115193886) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 1130538756467507222) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152620) (lf 6493992586751244533782) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 131956428636256) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 1130517868027969592) (lf 5704818709) (lf 5704818709)) (node (lf 141303419347121) (lf 9076843009546522525732) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 253979) (lf 109962706092076) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 8855446073854818779212) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 5460866824533992112136) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 8707800059272789360708) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 8264925054926368129048) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276964839556) (lf 1062934733740933134) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274535) (lf 8560027918612425900046) (lf 7047274535) (lf 7047274535))) (node (node (lf 1215997190170861578) (lf 3359067) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 62126769446957) (lf 112161729380396) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 1130531060825522212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 9445615753738217619478) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879251) (lf 109961363914776) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 7822338316140471222316) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 1130533261996294212) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 8707745999584586399782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873428) (lf 105565196386356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 1130494775062216712) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9002749773083725561864) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 9003074071839315427408) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 40133852209159) (lf 3326247) (lf 40133852209159) (lf 40133852209159)) (node (lf 130304007577771) (lf 8265096191712208519192) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899512329) (lf 1130511268542185492) (lf 4899512329) (lf 4899512329)) (node (lf 1621357445551800420) (lf 6789140490831622602772) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 12013707411) (lf 3260781) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159822) (lf 1130517866820010022) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856913489) (lf 8560036937906308562980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551489900678) (lf 123155772080156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 7822320306140008218676) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 1130537660848177232) (lf 6510256201) (lf 6510256201)) (node (lf 13798732086116386258998) (lf 8781478938181588418608) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 4362330141) (lf 116561118134336) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 1130537656016338952) (lf 4228243487) (lf 4228243487)) (node (lf 1056865) (lf 8560226073697495678984) (lf 1056865) (lf 1056865)) (lf 17249067201)))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 139652339056726) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389105) (lf 1130517865075179532) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 7231862344203410636812) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3440955) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 8855220867485170778140) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 882790749182656534) (lf 1925323) (lf 1925323)) (node (lf 7315742797) (lf 9002893894868871446548) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626131) (lf 3277175) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 139651399532616) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898653896) (lf 1062946279485440048) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363565) (lf 9002893903664964468772) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410057) (lf 1572928) (lf 3825410057) (lf 3825410057)) (node (lf 499755) (lf 9371954901322555981888) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1130538762238869612) (lf 1827019) (lf 1827019)) (node (lf 17248985321) (lf 9002893914660080746552) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10000343173) (lf 3522835) (lf 10000343173) (lf 10000343173)) (node (lf 126456052375686) (lf 98966247473176) (lf 126456052375686) (lf 126456052375686)) (node (lf 11953940565911115702276) (lf 738675560569667598) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15638241477) (lf 8707908114877520871436) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3457357) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458746023) (lf 6420241643651337650206) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 1130494776941264932) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994217999302828) (lf 8560027923010472411158) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772698647) (lf 7822203208151649861676) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 1130533261190987832) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419117745) (lf 9445795905419894161444) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269899) (lf 131952938975276) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9372026976508780085344) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 5534689829625983565832) (lf 6241755165) (lf 6241755165)) (node (lf 1711438234930348092) (lf 8707908145663846449220) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 2617434119) (lf 3244321) (lf 2617434119) (lf 2617434119)) (node (lf 33538393350157) (lf 7822230218754297856024) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503909065) (lf 1153059502846640142) (lf 15503909065) (lf 15503909065)) (node (lf 16040927463) (lf 8560081961807954444302) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 3514795) (lf 10671480971) (lf 10671480971)) (node (lf 1369155863667154990) (lf 109962840309806) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8707854109071898083468) (lf 1130534359360454692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 8707908120375079010326) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615582834823) (lf 131951596797976) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 9372026947921477763116) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650899) (lf 1130537660042870852) (lf 16577650899) (lf 16577650899)) (node (lf 13724904574675183108148) (lf 9002947947960004640806) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080563215) (lf 123157382692916) (lf 2080563215) (lf 2080563215)) (node (lf 12953559213) (lf 1130504670667014152) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 7674638242969750470664) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 8781713156148537688168) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205143286557491204) (lf 3457327) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 9372026936926361485336) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 1130531059751780372) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551784008) (lf 8781388850795878055956) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 112162400469046) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 1130533259983028262) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 7674638258362913259556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759301653) (lf 94568603549726) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 7379562420672666271798) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054145634376) (lf 1153059507275825232) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577880279) (lf 8707746005082144538672) (lf 16577880279) (lf 16577880279))) (node (node (lf 6510092319) (lf 139650862661696) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 1153059502443986952) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 8707908112678497615880) (lf 123709958095056) (lf 123709958095056)) (lf 17248952513)))) (node (node (node (node (lf 1089541) (lf 3293449) (lf 1089541) (lf 1089541)) (node (lf 125356406513796) (lf 85772107743256) (lf 125356406513796) (lf 125356406513796)) (node (lf 869299194305118384) (lf 1130533258238197772) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 9445471633052583362572) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 7822239228152575868956) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921869) (lf 1044920335768289302) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 9445669795834234535956) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996881045) (lf 131955086458956) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1098975076504469552) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 8707800041680603316260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094446217) (lf 1753174) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 8265096218100487585864) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1108016358136594459) (lf 2056403) (lf 2056403)) (node (lf 140753999134952) (lf 9445669815625443835960) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 11074117765) (lf 3293461) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 112160387203096) (lf 11745468587) (lf 11745468587)) (node (lf 125908377215173) (lf 828747553117241358) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 9445795892225754628108) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3293521) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 9371729702649489375262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 828752501791981604) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 9445471638550141501462) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47830836371475) (lf 85772107743256) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307581975) (lf 8855247897879028072492) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 1130538758749208632) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464106941382832) (lf 7674638259462424887334) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 6241361941) (lf 105564793733166) (lf 6241361941) (lf 6241361941)) (node (lf 1548349) (lf 1130481580922486792) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 9445399573259522048008) (lf 15101304989) (lf 15101304989)) (node (lf 70927023792239) (lf 9003074065242245660740) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1122439) (lf 3260709) (lf 1122439) (lf 1122439)) (node (lf 90671650296583557193433100) (lf 7527136356769936703512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1761415) (lf 1130493676355878932) (lf 1761415) (lf 1761415)) (node (lf 16577847527) (lf 8781713106670514438158) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222791) (lf 3178857) (lf 11745222791) (lf 11745222791)) (node (lf 132504104607919) (lf 139649654702126) (lf 132504104607919) (lf 132504104607919)) (node (lf 1958097) (lf 1153011674963247140) (lf 1958097) (lf 1958097)) (node (lf 17114718383) (lf 9076861016248450646038) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532435) (lf 94568469331996) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 8855301942174068244526) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650839) (lf 1153059506470518852) (lf 16577650839) (lf 16577650839)) (node (lf 16443547829) (lf 9003074048749571244070) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572064459407374) (lf 109963377180726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 1130517864806744072) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 9445525674049088651272) (lf 17114587351) (lf 17114587351)) (node (lf 70927023743073) (lf 9445840978799563292776) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 110511187370117) (lf 3309873) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577741) (lf 100066027552796) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 1130534358286712852) (lf 13490495625) (lf 13490495625)) (node (lf 16175145189) (lf 8560036929110215540756) (lf 16175145189) (lf 16175145189))) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (node (lf 1513271052884082760) (lf 1107976778201088038) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 70926084186193) (lf 9002803831672416895012) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 204823) (lf 105563719991326) (lf 204823) (lf 204823)) (node (lf 106115288719541) (lf 8265042165009354391606) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054145536024) (lf 1130534363923857512) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17114783927) (lf 8560226095687728234544) (lf 17114783927) (lf 17114783927))) (node (node (lf 6510092313) (lf 123158724870216) (lf 6510092313) (lf 6510092313)) (node (lf 12819292319) (lf 698140415009931276) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 9076861008551869251592) (lf 140752589652176) (lf 140752589652176)) (lf 3162371))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 9371810785588483047582) (lf 792718755963994124) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942183) (lf 5534689831825006821388) (lf 942183) (lf 942183))) (node (node (lf 109961364447366) (lf 3424567) (lf 109961364447366) (lf 109961364447366)) (node (lf 8707655931444491223180) (lf 123155772080156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 738675561106538518) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 7231952420594004721684) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980732527781374738436) (lf 3277173) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 131954281152576) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 1130504673351368752) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 8560118002699601379364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204821) (lf 123155906297886) (lf 204821) (lf 204821)) (node (lf 12416639129) (lf 9371846814931498893376) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287955020955674) (lf 1153059508886437992) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9372058511608756486326) (lf 9076843016143592292400) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368627269638) (lf 6715326495137909162008) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1153027620096901296) (lf 1107970729880502284) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 8707691942095406694412) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797112474035109892) (lf 3547567) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97318524477583) (lf 9371900838335818137628) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 1130534358420930582) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 9445795896623801139220) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670533) (lf 3441021) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 123159664394326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933445) (lf 882806692436803640) (lf 5704933445) (lf 5704933445)) (node (lf 132507057856721) (lf 8707908128071660404772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101165338624136) (lf 98967589650476) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 8265096220299510841420) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1130538762775740532) (lf 1810525) (lf 1810525)) (node (lf 140753864818872) (lf 9445804923614265196600) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053937981860438154) (lf 139648178307096) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 954875284611965060) (lf 1130517865209397262) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 6789140487533087719438) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 3277145) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 95669054717996) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 936838892849070116) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538450182190) (lf 9445561710542689075222) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 84023517546408279848181766) (lf 98966247473176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 7822320301741961707564) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 1044942876092203076) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 9445561719338782097446) (lf 16443662515) (lf 16443662515))) (node (node (lf 121508719730837) (lf 131953073193006) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074925) (lf 738675560167014408) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 6493992579054663139336) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953199) (lf 8707908152260916215888) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1237127) (lf 3227943) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 7822320290746845429784) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 828747553519894548) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892519) (lf 9445408587055846572052) (lf 1892519) (lf 1892519))) (node (node (lf 5570207763) (lf 3342697) (lf 5570207763) (lf 5570207763)) (node (lf 131954281685166) (lf 116560312827956) (lf 131954281685166) (lf 131954281685166)) (node (lf 1958111) (lf 882796796832153638) (lf 1958111) (lf 1958111)) (node (lf 62129856946257) (lf 6789149506826970382372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7895918115861830975622) (lf 109961632350236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 7822239241346715402292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272585) (lf 1071971070926241872) (lf 6510272585) (lf 6510272585)) (node (lf 69826975031351) (lf 7674674293757002055728) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999903581552459918) (lf 139650191573046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 1071941932593037320) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 8560172030501967134728) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 9445831974898843418734) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 1315106070263537668) (lf 131955623329876) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 8657575993) (lf 882790748511567884) (lf 8657575993) (lf 8657575993)) (node (lf 1925349) (lf 6051207673089068548108) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3309881) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 792718756635082774) (lf 1679563) (lf 1679563)) (node (lf 16040943787) (lf 9445561709443177447444) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657363) (lf 3211639) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 117661166649416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 1130517867491098672) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225898279995991730552880) (lf 8560172045895129923620) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3825410057) (lf 1425454) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 8265096213702441074752) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (node (lf 17249001705) (lf 7674728341350577111096) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 7895918115857467949080) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953868503918762827780) (lf 1130484879860072462) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6778560549) (lf 8707745985290935238668) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3260741) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 112160789856286) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 1153006726825377814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855504637150434525356) (lf 6789140491931134230550) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957885309074) (lf 3359103) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 139653010145376) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433429) (lf 1044936279022436408) (lf 7852433429) (lf 7852433429)) (node (lf 132507057660081) (lf 9445777891021384646692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286299) (lf 112161729380396) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 9372026965513663807564) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 5534653800828964536328) (lf 6241820749) (lf 6241820749)) (node (lf 8658002029) (lf 9002947964452679057476) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 8855220865286147522584) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761481) (lf 1130533258372415502) (lf 1761481) (lf 1761481)) (node (lf 7986864231) (lf 8781388847497343172622) (lf 7986864231) (lf 7986864231))) (node (node (lf 1215997190170861574) (lf 3490139) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369129474381430828) (lf 116559775957036) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707800064226900869260) (lf 1062939682415673380) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192058031) (lf 8707800033984021921814) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421443301511) (lf 112160387203096) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505339063) (lf 8855355984270085161004) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839151127) (lf 1071964473856475204) (lf 5839151127) (lf 5839151127)) (node (lf 2007157) (lf 9445615762534310641702) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651873420) (lf 109963242962996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499757) (lf 792718755695558664) (lf 499757) (lf 499757)) (node (lf 6376054815) (lf 9445471630853560107016) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 9076861048134287851600) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188963496369373188) (lf 3375405) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 95119232770189) (lf 8855392002071987912728) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 936833944576983060) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 7231862348601457147924) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161191059) (lf 3162479) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 1044926383417786406) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 8707610890496253411364) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026205551422750854) (lf 131951865233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 7822338320538517733428) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256153) (lf 1107999867945271376) (lf 6510256153) (lf 6510256153)) (node (lf 13798700558169410289718) (lf 9445561724836340236336) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6509813789) (lf 117660629778496) (lf 6509813789) (lf 6509813789)) (node (lf 8523341871) (lf 1107970729612066824) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 8707800026287440527368) (lf 141302345490641) (lf 141302345490641)) (lf 141304358904001)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 98967590576260) (lf 131956428636256) (lf 98967590576260) (lf 98967590576260)) (node (lf 141300197744817) (lf 1044920335097200652) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 7674584201973245181964) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3473723) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 9371729701549977747484) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 1130511268676403222) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 9076680871163843870740) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108525670547) (lf 3309943) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 116561923440716) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1130533260654116912) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 9076680879959936892964) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84122774184073) (lf 1638472) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 9372026958916594040896) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1153059509154873452) (lf 2056415) (lf 2056415)) (node (lf 17248985273) (lf 9445615772429915291704) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 100065759117336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747322053) (lf 1130493675953225742) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 9445777877827245113356) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552966797) (lf 3490125) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 6715398556030482104350) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 792723697592205339) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 8707601875600417259542) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 1071957876786708536) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107210014928) (lf 9445804912619148918820) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1286173) (lf 139649520484396) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 698134917183275016) (lf 2056363) (lf 2056363)) (node (lf 761885) (lf 6789068426640514777096) (lf 761885) (lf 761885)) (node (lf 1711438234393477180) (lf 9076843027138708570180) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 7896017195049270280216) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430052487) (lf 698140415546802196) (lf 14430052487) (lf 14430052487)) (node (lf 16577798375) (lf 8707655914397899292686) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3162467) (lf 11745222795) (lf 11745222795)) (node (lf 1369155863667154988) (lf 112161863598126) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1712331) (lf 1098968479434702884) (lf 1712331) (lf 1712331)) (node (lf 16040943791) (lf 9445777883324803252246) (lf 16040943791) (lf 16040943791))) (node (node (lf 118207768879239) (lf 139648178307096) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 7084369475098456277038) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 1107993270875504708) (lf 14430134423) (lf 14430134423)) (node (lf 16443662549) (lf 9445669805729839185958) (lf 16443662549) (lf 16443662549))) (node (node (lf 6375596047) (lf 131953475846196) (lf 6375596047) (lf 6375596047)) (node (lf 12953559197) (lf 882790748243132424) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 8560081958509419560968) (lf 17114603743) (lf 17114603743)) (node (lf 8658083953) (lf 9003074085033454960744) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 1188989885655097350) (lf 3178801) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 130304007577765) (lf 94568469331996) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028745) (lf 1062934734143586324) (lf 7047028745) (lf 7047028745)) (node (lf 16175145191) (lf 9076536755975767752724) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1071947981182058534) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186217) (lf 8560081973902582349860) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677910037) (lf 95668115193886) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423445291032) (lf 7527136373262611120182) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691792315561036808216) (lf 1062977065811017832) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16577880247) (lf 8781532981377116962864) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362313753) (lf 112163608428616) (lf 4362313753) (lf 4362313753)) (node (lf 12953575583) (lf 698136016963354636) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 8781695088973470040072) (lf 140752589668572) (lf 140752589668572)) (lf 17248821441)))) (node (node (node (node (lf 872488965) (lf 3326217) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049348) (lf 6641530511643681980440) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9445602264933595545776) (lf 1071941932861472780) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 8707655913298387664908) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 8855301932278463594524) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 1130531059885998102) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 8707908119275567382548) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190661) (lf 3219847) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 139651667968076) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1130537658700693552) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363537) (lf 8781587017975575740452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84122707067016) (lf 1835104) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548467) (lf 8855392028460266979400) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1108016360619688046) (lf 1728667) (lf 1728667)) (node (lf 1153056760913526968) (lf 8781713129760258621496) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 116558433779736) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 1130504671069667342) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 6051198666989325418510) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453707914) (lf 3342673) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959783715651726) (lf 9371765731446508404766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 1130504672546062372) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584177088541573222) (lf 8707655918795945803798) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 47832447049751) (lf 86871619387416) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 8855256905078282829868) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 1153022670079524920) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818463007429755056) (lf 8560081975002093977638) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 33537050976269) (lf 109962840309806) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575925) (lf 698139315229851656) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 6789077433839769534472) (lf 14832804045) (lf 14832804045)) (node (lf 14093889002893308969022) (lf 9076861041537218084932) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 7822284261949826400280) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1892487) (lf 747682760227078164) (lf 1892487) (lf 1892487)) (node (lf 1958119) (lf 9076861011850404134926) (lf 1958119) (lf 1958119))) (node (node (lf 11745353871) (lf 3211625) (lf 11745353871) (lf 11745353871)) (node (lf 132504104607917) (lf 100067638165556) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712271) (lf 1153059504323035172) (lf 1712271) (lf 1712271)) (node (lf 9372026984762366017710) (lf 9445795897723312766998) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488007) (lf 95667980976156) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 9371810776238875213870) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1044949473161969744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 9076861025044543668262) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014031999119) (lf 112162400469046) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 1044920334828765192) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 8707691939896383438856) (lf 14967038111) (lf 14967038111)) (node (lf 70927023743041) (lf 9076870070726705397868) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 83572078723204) (lf 3391797) (lf 83572078723204) (lf 83572078723204)) (node (lf 130303739076749) (lf 105563585773596) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 1130537656821645332) (lf 15638077641) (lf 15638077641)) (node (lf 15638241481) (lf 6789194534027151147028) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 112163071557696) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513271053890756680) (lf 1130538757541249062) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084186161) (lf 9076590807967389319204) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 31337759301641) (lf 109961766567966) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974297) (lf 8855337975369133785142) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054011318296) (lf 1130537662458789992) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 16577781975) (lf 8707800048277673082928) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297071879068287000) (lf 131954818023496) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114325175) (lf 738675560435449868) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 9445795890026731372552) (lf 843877) (lf 843877)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p35756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4636019913ca31701440ea8142a3130144046800ca30f0cdc11491010ce546164339183922620ba8c0c013001e05928bfc00f02cd45f6113910f00e945ee3268055045145e60728175066a08a40a2917790d20cae47a8842864f0cac1cf8326a2eb16e42e985f4a07b01a481e517382a6177c2af5171823a17042a2516f8c161da446c891f121d45b62f086d10f95412e201904a966f0f141e78b36a2d700cc03f816d802a02f20b4c16d002e05a28b4c03d042d459e075812c8a27144c3f985faa01316e42fa46b5803202b480446b18d6a183c3585165925221ce4808872a2c71e2479251618c86087a8afc5370b49457634486dea2b7024c05c515987460e742ec81e6869f035400d4349869e0d241dd515787fa100411b515587f60d828a9c0eb02cd4546306860f0dbd453e3fb85faa29b18ec26486b4a297178c0f34ff99ff20a7a89dc89d11cd21c689d8870a2931c843d351478052096c106514581d604c28a1c1290649450604980e0a27f176c2d2513d812602f289dc925126540560d890150b4944ce08b91328bfb199411b41e58bc607922fdc5fd0b1217ea89cc5bd21a924ee49d889b8736229c44d5137868644d649a88879236221a899c5c11fd14136200904ca2630d7c3d141cf835e073a897c5d90be944b626486aaa257024c05d5129836a06bc05d4905923e2412893c23f0035449614880caa2470cdc1145121852226f288fc3f5083944760218544a2370ab4173511985b243c288bc85d120f23d4483511587460ed414151138cc21862888c229221f3fec40a510d8cc2016c119510b80e6216642c9109923e205a883c8e110f7244c43d51058cde440e11391019ff6237245ec8d3117943fe48e8876a1fb247440a50fb92b643e60f78972a1ef34ec1838c7e9183246c46050f58072112a879c1ed13111d2630c87ab0e921692878c95b21df2654876c1ed12e543ae021844aa1d324743fe50e787c6104a3d8c5ab0f6143962c885a30999438e19b8af2a1c306e44ad50df83aa25ca86ec3cb0f651d163d58744a1b71884233843094db061c2968a6ca1b3123c26650d784da0eea86ac5d50be91d163a285a4a1a70c1c311802d041d4346310846b0ce1433e1bb8863123a2222866c23d01320382061c5e5080a1f4205fc0bf0022030a800c3fd2001432e2df843709992ed61e7869d0f6d16060d881e48963175c5da44af895e160425850c98b661a5c49c4bb58f521fc45cac3f90fa104d609a8b950fae2e4a09ac7e50fb62ed2097c12f002604d2863c037218b1904213c31904391096213839d08490226044800f010d430e02c8086a183010c2234803801a200c40044b5812e12d405e501f85b2407a833c00120cd42fe20187d2a17b18d422250bb8c6e1a0a85cc6ef0c9219ca85bc623041942d63338232907b0d4411a480b901620f2859c5350a761692858c65b0465202632486eb0ce51ffe444888d0ffe202448688e3215f1dbc301867085f30be41dd50ad8ebe1e8a855c47f2153196423050a785e20d8a852c0430261428e021853f0261428683a888aa13f0c2c790508f9012231c2bd4009801200048478376a13b09241725063835e418a84dc0eb02d542660ac8a3a8fa71ea43e9509791ea223284ac0450035424e28c85a4a1231134280844aa11f042c41c888aa11b18ec2628444a11718ec262844ca11316fc2d25087a0fe19c241cc91f1071421646e88ef923a23ba484c80b1211420e26b84db0aae1692840cc5318a2169283fd07511bd41f63218045089141ee46988b0a0f31ccc1735077918a41d648f8858a0e715342bd507186de28d2430c0ed077520364068860a0df232c083880d107d41b60da809ca0d70a9415083baa0d3409c21950678af640b4219506591ea231a831c5a5074a0742830c5bb091e140c266505f89be417626e82bea0b703ac0b250598a1a17d2426c5bd1099415e1ee81cca0ab049c08b801aa0a7044c090801aa0a3137c68641cd8b820732827c5bf0a8541362f181b101be079a819c1af2065412e3d485e10dba1f42824c667046d411e2dd850d09994116456882592262092821c8af208323d441d48eb922623aa81fc91f115540f63338234a0770004313869f207310c481bc8eb122622b281ac92510e140ce2e183d7039d40c645888d310bd40661ea9018a05f15ec816c8ab123e23127f5c5c31fd51f363d487cca05700043108431205319c4813c8ab123e237a47dc6890d591c3647d870ca04b220448d8926a04708f415d492f902224aa47dc92f126223ea47fc12b0886152a407c80f11fd40461e69010a0433fc4490501f87aa10727f7c3891fdd40761d782c2a03702cc0e75019847a0a22803c3e1200d21264928848a02f4034209501581e6079243fc92510fd404e34c8262a02316dc34c87b6a01f0bc411e83d90775403649188a0a0170f6c08d8fe8a013073c0e583db0261401e1768342a00b16dc3da50038246069a800c1b102a207927ffc63f08953ff642b8ffb923a218a452c93b0826204e40988a491af1ffc46b860a9ff31f0c49b8875920221d27fbc0eb00353fd60d881e69fe714642a249398e1a1edc47e8923924a248a428c93911aa21427f8c931125d3fbe1e9841c9fdb182c46e891d11ad3fae0d780b7109b0f740e74811902221320e6c1af023a07327f4c1af0399) (ReplayFast.packedGroup 6 0x1e647918f2103020cfc32985530e821dbc48a891911ea227440d88452331489e0348eeb00ba37240338eb300923c140bf8335244e019c02e80691dd63724782804900c6392c759817f2222194c791878b1e421e3c792833524523bd43288f1f0e3a1964147922b0efa114c579522b8dbe1a243d78f1ca4530a44913c0772443443c111521587f21fbc21151a181ca05dc296802f0215410e0c5852f0af52e7631886890e261aba48bd1a10281152e8219210812b02546e48f1b0cb2120c230854d0bb648543cd87930f323c947918f210e822e740cd91d3010a3bac01c80350a96194c7868e71116222ac29688d3123e245c46292210ed12e767928eb30abe162c28c85f3173a021401c80351e1a39c4296817714cd2e760ce8e710a5e17b45ce521589063c1490a8085006a39c40c68a3aa42b19642418461242a3c140ac903d1dd643ac4ee52159e0a196424184610bb63acc9128085007200d47868e7102ea48543c5855f0a5a14645335225a42e06828fac65323c61d043b791f510d9488e0cb8084a4431f642ba454b803a00e48d78f0c8a8f151c2c5854a919314b4017857b118a232448f88d31156245c21986030edd487e90d8e71243b00d403f521b81ca14b40a2857b108a22744655219806a021290bc035010548567388f051e420c9c1858a52a427061c73852118056039429681b9020d483e2e081caa1ff43fc431520d805e14b40728433028a22a4905c91d1081482619a8228a0e700fc8395207891e13b2263c4c7232943ae19b833521d63c8a902c8ab0a5a247c462857ea4071a1c34f52018f7a1afa0f2c1e5228147fe73880e5028947f601d8ff6898f19646648cc7003a00940108f0d1ce218d423d84490896131c25c84610a6e44fa8fdc635007e11ec224844b098e006c28e85a4a3d70a9c85851dd8c6200fc23d9073899211221aec91f115646ba04acf1b06ba0252151c5ed0af909b6151826d0132091a1aec6030bfe0d7478e90731e4647ac775804f23f63c143cd87991e4a3c8432c91dd0c56207c40e8f0d113a234c23d891910d61184113854d051e1da43dd87bd1e3e1c4c8ae51fb809e0cdc1148863123a20548f6c19500ed47ae839861b23d647b478251eb8cb601ac1b6819500ee2074469888f23d61a042308a3b046a47e60ac81a4a3d7196c30d82350d060cb423d83791e1a47ac3ca862b1e41448e25b85a4a0e7186c32b87930f163c1479081950c5601dc786881f113a232c23d907286bb180c2ff86250c4e3c84786878b0f323c8c782819500ee207c40e889d11a62464435847b06ba3bac027912286bb196c230854d0ede0cb411a435986b20d741dd51f788f61a0a8f6c7991e42196c11a883d070e3acc0c091ed1e1a11ec23090990bb6469c53351ed830201348f651f5913a24628f9c91f11b2182a484c909116147c648e890ca3df064403851ed804a47468d7910900e146b600c80c0812b3c6c04a863123a23c143cc8f2123da3bac02791dd102e207c48f889d1156232c0c891aca3db1e4c7918659107a3acc11a81810aa60e1c520844f14754746318819500ee205c40f881d123e227446988ab119621ac8e88eeb009e46b4790878b23c63c8a8d6c65920e611ec7868025235941ce230909920e5474632c91d1046942662929098a3a3065403b881d11a6223c40b891f11561964318832d06f24744341847b1e1a00948f584330a561e5479051eb881e3c928f4c2930522479e78f84eb1c95479602791e38ca6448a03cc6890d5d01de03b800100f147861a98234a3bf0094219509b8332426a8ecc40b06f1474639287291e4a103477a40959e363c7404a8eeb23b23c143cd879923a1477632c8cc9198e01dc03981810316007401291951d6639c4786847b0c6a112c22484610a3214f425c855b0b4947660278659032a01dc40b881d123e234c455886b23ba0cd419b8eb31e4615748ec51dd8452194c791878f0f164742875c55d1d65025632c80951e0a20f47598235009a0604196835300ee3c8c40f8553113a232c48c857d0eda1e6c1c383851e4a1f8451c40959e3a025481e50998a5614bc78690eb1ce11dc612283ba812b065432c832d0ee23acc1ab835b012a3c3423d909908c102560ca8025012a01e4884d109115502560ca8cc9198e009421984310a5a01e429284ad1ce2207470b80eb11a600ec447801b06ee025417e83bb23b7070c0994771865a06540268077102e207c40e8815123e2274469891d1156232c447884106f2476c79185530afa07d40a3476d8ee2181c3b651db8cb21e0c8ecc78b08c23c8423d8f0d23af00948d751d583aa392a8e9c65b1079474679287af1e41473e37f840d05a944460bf8335222201da8e6c291044d472e045801aa3930e1c52051c7855242c28e2c4050bca16028e1c8e50ce14706867917aa37f193419a917b220246da8dec27904d60eea8ddc595099546e630b86dea36f187433851b584f246ce0e1915aa3630a4c11351af8c5646b62958432a1eb11f487a51ab80d246a623e91a4a34f14642af51a58072020a8d1c7430c7e18628d0c00b0191467e2968432a33b11dc48688410c96154c3b786030ce22394469881d0302466e0269199828a001403a5197867e45ea8cac023003e385a8c9c8e500ea4646469881ca31f198c1b4c05d08c10d9e1b383a706d1)) (q (ReplayFast.packedGroup 6 0x471e027804d1dd63acc8d5c3512079466632691cca2df00ec00d513b812e169288ec6210c921bbc33750bf8cca4782345c68b0b4942660c280749e3743f44154b678c7229b634486aa91b3207c89d866e898f44ec40f44918dba42fa04ac6fb0cdd021e78d809508c612443cd87991e4a23647598067010e372441f819b1ce2021401c8f0d0a8e17ec2f68a6c810f124478d8793012a118c32c88d91d66019c3cd846d1e1a18d434184610a9a1e647908f230e82021c3298f25098e3bd438e87291e3e3c7434387bd0c4a45ba263cf1b0922331c664809508c6196446c8eb300ce11b478684610aae176c31a911d1ce2062c2638087009e15343cc8f210f263c8c3a086530f363c94037881f103a2274469891910d61da48e687bd23cd23662488f1b0f323c843c98f230e82021c329809508c601542a9833f0ede246444e8845121e39c446c8dc900ba20fa46cc8d91dea124478d87931e46021c19f87991e421d042a98659012a118c2368f0d0c6a1a0c38e87291e3e3c743129244921f03940bb814491b3021c02a84911e361e4c7918653067e1e6479087410aa61dbc48a88f510d247a4115483f833a48623b6c4e90b491556033855d08c1021e2488f1b0cb202542318eeb00d208d42aa8dc9070e021a2aac4911e361964034823506a6025423184610bb620f42af846d0b16166c28c851f1e1a18d422590bd0c321a0c01f923e89233c6c32c809508c63c1441f8eeb09220174230854d21d6155430d86350c6618c47868f211e3a14ac3b68f230e822d9c329876f121e247c46c88ab0c161a5421a4b67803a020a3b6c83f1dd63c1478d85550c663c8431a8f0d0a56025423186590922017423090eb0f06485c52b4555907e3bac2aa8f230ca63c1478d8659012a118c248805d08c243ac2a6876d0f2a3c843a0876f122a23d44348229044a014c72584eb1e3e0a4c77a87310d051db641f8eeb0aaa3c8c3298f051e36196404a84630922017423090eb1e4a2d9c738803521321db4114805524463aca84cc1931e092d9e792883f1dd615547918653012a118c78d86590922017423085db1e0a43ac2a68cc9031a2964759876d0452014c72584eb1e3e1f2c3de8afd02b2291a3b6c5551e463c1441f8eeb1e36196404a84630922017423090eb0a9a21b4431889d123a2464444876d06f21ef42068f1f24863bd252cc05522f1155604a84630922017490b809508c63c6c3c58f2121321964248805d08c21e0c2aa8f05107e3bac8758a57007243d422485bf0a89295e7908f051ce20c9c2a3830b16cd295614991e694a3002c0654491907e3bac782809508c63c6c6e4804f14a2003c0338eb3066a124479186530aa611b447991791e1a3c8473886350a7e112a248ca51001e372478d8659012a118c6648cc708da3c3431a844b089216fc52a85550ab21dd42d284910c312956528800f1e36372404a846d1e1a18d4231844b089216fc3c58f210f1e3c9478280671d6605fc41f8eeb066a3324663848f14aa139c2f985a50a6e39c419381a3061629642b38a5694ab013c78f86510452218c48e8889081e0de2528cdc9107e3bac7828f1b0cb202542318cc9198e11840ca854d21d6176c52a8f2111e63c8c2ae85550f0611b47868635223a39c419381a30616294288ec0430896112429e924094ab3c1441f8eeb1e3637242638195009e1e2c79191e3121b218c48e881500dd23ce02791f4907f3c1478d8659012a118c03484610a9a24341198235065a1e0c79188f31e421d0488e8e71064e063418591ab1ce23c84786852b0a8e48f452a890b02b22274759883f23414476034921691e70a3c78d8659012a118c3ca86331e4a1a0c37086d31e3e193c3de876d0d8a245447a88f2921b3c6c32c809500d23c146e48195098e11b4786890d238e13ac2718ef51c96012c037881d102a234c48e888f10564474065828f046e0cb48ec511d812a118c78d865900d211842ed8cc9198e022c046924a921b3c146e49199249249347918f1f0c9e3c843a08f1b012a11b4786863500d2065432c846308c215343b78919113a211448685190aae112c7598043009a47fa486cf231e3e193c78d8659012a118c03484610a9a3c843a0876f121a2474444846d1e1a18d42ed911d1e3601a40ca91eb23b23bd2924cf1b012a01a4231865908c2473e3c1903ca3333c6c04a846d1e1a18d403484c71e0a0654231865908c2176c6648cc70f2a1e2c7928f232492471c27584e31dea392c025919900de0cb419c881d046e3acc469828f0dae155c43e91130b4a473c3ab908d1e39492678d878b1e461e54792809508da3c3431a8f1f24924936196903ca49747ec70b52498f7a193c78d80690cb2025423184610a9a1db448a88f511e642c4341828f0dc21b12923c40d06f1466678d8069098e06548e38ef5081a466288ec4ed0b1a123c224911d2179491632786870ede47cc487519980de46641bc52438e3a1a0a474c91f11d1490624785a4a47f1a84268523d8c5614c43aa523b83a6059a867c337219e478a91cc0cb246f247441548f1922623c291ac2570c4e12b49015233a1fe0b4a918c6c110da227447c522f83aa033a916c257095a02a2915c00b028122464988891073546668cc888ca44f210c8ccc8f51035025678d8095009201a4033805d1dd63acc6e492270f26) (ReplayFast.packedGroup 6 0x18848cf4143813a15343ff8ef51b92021c782819502860124027804d00963bac7598e4b0cce15741538f23046e0cb452a889d103e01da0a1cf051b920654043809d028609b42ab855d0ab63c8c325868d1e1a138c3c2c043010e33246638671236e186c30f8f1d1e4214fc226908b224509b67828087013a372475987851e4609b422b80691dd643ac3c18af284db02740438f051b923acc3c28f230cc606543ff8ef504da2004324864d1e3e3bac1548783046d2006043868d10123c32136cdc9032a138a0a1cf051b92021c04e854d1ce2426440f881d113a234c43581430aba3c8c8f18a5503bf493477541698ff63c920a1c09d0a9a37247828195010e39c484c8815123a210440e88d310d61ffc77a8eb30f0a486484f80e51e463bac196814300d217f415391d4813b3724043809d108a223c791864b02d2066407580672356426c775832d009e08a4436889d11ce48fa0b4c845013a37248d58eeb009e1ffc77a80871b9239c40c5888f1e46192c3468f0d2132207c44e88e70ce246dc78e86730dc2187c790914d1c2e2074469886b013a21148d58eeb044e0a3c114832d102e247c400806700423324663916302d605a407180f101e6178c006808d1c9613940ef85a50a7609b28b1c7ff1dea0e3c173488f908a02741aa888f1ce2019c84d488f813a21146e480870cc6019c3c6883d1e423bac30f864d009e19c42639098908b3acc6e48181013a21147758077010e193440f881d113a234c473886b0ce2465c30f8f230f1a3c82422cdc90302467404ecdc9010e3c140ca809d1dd6193402788451e46198c44748459b92013c043864d032a1ffc77a91e3066e461c43688630dc2227448e88e7102a22248db807506f2211478e488f810e1a344478f0c8d1b00948c990d089c72394469881d00ed09b60438cc9198e19c48db86730c3e3c743708f2104da471c1dd84c504f61ac2004ccc9198e1494004830b21663c8204ecdc91e0a065403b808722c63c8c325866909c6019c3338461091a37243ff8ef51992331c40b881f123e227441188e70ce246dc339861b0c3e3c743708f21229a385c922919501d6010c29f801b211611340458497093202a48e3824909d21ab4346809ca48b37247828195034e25028e3c7450b4a03cc291514d84fa45328b1c0870cd2138c033866708c212346e48f05032a1ffc77a91c71e3e1924447d16300ed138e6e48f05032a021c3ff8ef51d6601343c28f2309c63bac3268335243246fc43688631e3a227448e88e7102a2224339807506f21b84422d195081209f417447858aa62112271cdc91e0a065403b80870cd201a43338461091a372478281950ffe3bd46648cc7103e207444e88d311ce223c0d291630bfe192433a8f1f0dc20aa427384e30bfa0cb43c283770dbe0bf430786891e3a1bdc79287891e420c2c738804322be04bc098844d0b8603bc2d25163903e227447388088f0b021c3c287c70daa3c9488986f70c763c728afc53d22bd20260438671236e187c78e8f2123461a2478f880922c5211619c817f14aa22744224a558c962952913c29d044d4866326920884db1a3413651c7855244b6032835f0bf91ffe6e481910ffd42be001807294ab239c48c90ae8fff372452a87ff010e11dc2a691c7225a466e0438477207a46ac19692191d6622740c08845903e21148cd52199232239c043832d06a63c8c32590ae8fff372452a854d010e11dc782819524323acc2ae8f230ffe40f477590eb244d1ffe043854d1e0a4864759855d1e46192c0ca8477065a1ffa913c64b0fff1ffc8ec5219810e11dc0269245032a021c23b903d00ee0cb40ca881d11a6223c8ec509f809a4264913890e94ab021c6e48477213e471c90c8eb323563bac3268a5510da218c44e891d11ce205484c8e71033203ac91fd0d10ce23c3430f8f210636428a90cd1c7010e11dc0c0919d22592956043864d044e466452a519da07a0d4c7918553239142660109098a1fb1e5c792509f810e372423b86691e0a065490c848d213e010c87e8eb300ce03ac8ce804f00963bac72586670466479e06b801aa33b03ac0338087233a3c8c325923f1dd60cdc8c392290dde479a91fc0430cce08cc00d828f0116035c03b8e4b23eb48e440a519da3c244b67758077010e207c40e889d11a6239c43590b92332479a87ec195010e11dc02691f51dd640f4896832d1e4601dc87e919ca3eb01340438477247d44b6331808700d208cc1478077103e205444e891d11ce20ac85c91f51e3e17fc15b86d30dae19d472586fb01963c74046863b225a385a8fac087217219c478f861f0dae468c790509f810e19a490c848d1b923c140ca84771ce2427c03391f5009e012c7758e4b207a199c11982b7065a492e78f9249a172223647188f5111a47628fac0670042021c6648cc700ea207c40e8815113a234c48e88e710d620ac85c8f1f0cbe13ac72591991dd640f411991e106b60d5c14786d305623c8c06583bb0c9602348db8e171e3a0a048a6509f9b9239c401080870cd248642468f05032a11dc75981a3009a290403a8553103e2074791889d11a6239c435888f217247d478f909f248b3bac91fc64d2221427e331903d04660cb436b83772346427a90ccdc9010e47fe23b8996a3eb021c03480631dd6466472551e986a640f28f0c35f2079))) (q (q (ReplayFast.packedGroup 6 0xa742ea85e109d23c1419b91e310da218c44e891d11ce23e44448379081220ac37086eb02d115ee30086c089d301641a6c19b0109079e0a1800b00b200e48c780870cd2331c66484e9054602040cd87a2801303440a1800b00b2118432f8f1f231e3c8c043864d198e00247258053069a3c1419b8801230e478c0f386e10dd6218c2ea85e11e4a247444487fb08120de21a6c05903360214009816b02ce0d348a5400981a2050c005805908c218348c78f23010e193427484e503ce077c7828337100219c446f891f115600240408035106239c2004c00b0286065c0de8e711e1a002487a41e7998e050c0438cc90c3e188479082a31e19077e0cd90c281a3050c0058059198e0344775866703be00d407581970036113c8a991570bc603540f341df82860344775866703be021c23e8f0d08c639c429691931156247c462857b0a9a1e147868e710a5a002c0a180870c9619247918f1f220644b41af86dd14ae1d0c3c34785903a021a068c463028611f478681bd01a20a8601a82a08a9f19343c282288543050c875800a81a3118c043814308fa3c3432680d083bf077c0a1847d1e1a118c227832d0286002c02c888f037b021c326800b0286065c068c81d1ce1002e75981bd1e0a05ec0de8f051d6603440a1800b00a2392c333828d1dea153c02d84610bb613ac78f82a1010e1bbc3248cc70286332441d8f0d05463c8430f888d0cd920ee043846b2335153e1508087037a3c140a18eb301a2118c00580511c96199c1468ef509d6492a146c05b054e08ca143c28707420a322a5c58d09d90a8e01c863f21ea112429d8535248103460a181bd01a2021c2358f0d0072002c231880885434934005427b81ee06820deceb302fa021c75981bd00a2392c005814300b6199c11982a71dea0adc78f86ef22063c8c2a9864b04f60224231847d1e1a1884833866b0a56238c79088f5118e0a8a13dc00b02863acc81e832d00b6440c7918553033a39c42a58083010e192c0a1846308fa232478641bd9d6605f475981430016440c7918553207a0cb402d81bd04f6118c23e921f1e1906f60058143207a0cb402d91031e463acc2a98087033a39c415091a91e19002e759817d02863acc77581bd00150cee8d7902d0afd06f619d8e71006a06f41acc05d00fd0cee0a181bd00ba050c2a5807e837b021c02a814306b211f4786862108c61934662819d00fa39c4072852d232600bc45888a9115e234c48e88f511ca1ff4420883b001a4844083808b1c2e06dc0de81bb01720cec725854f1e3a09f477a84eb12323c7a2a7c0870c9a021c0a1847d1e1a188423184eb1e3e0cf6371866a867701540ea918b0122023c0a085510a9e0cec19e88998b0e0e6c44c88ce921f0154487917722f50d660a18359033a39c42a5884380ba020a2a5c143007200cc4188f0d0a96385a418c143010e007401c8f0d04db11ac136482b8d821066300866c86b302240a1427b84f6050c02e8087107e021473880391e1a0a86310846b2419051e377866c8017050c7598eeb00aa0174043864d1e0a034419a846322f62194436886310d2247c44e891d11ea208c46588891086060c235837906ee3c3417e803904f645e40a381451ce2038c002800b03ea07b42bc8525088e04cc24c80a7003602b470b427b84f6050a068ceb30286021c782818301a23bac326833522f621b444e88cb11ce43443388f0d0c3611f487a85250af609ee2a68553231e3c8a068c14300ba199c8ce903d04660aa415380d108c2176c276859b0f06157a068d0e9233a199c0a1805d04660a9c72582a5051e40f41968eb31e0a060c03e847d1e1a09ec79183650aa60bdc00d808b03aa051c42188f51062034213dc0870c42199c0a1805d04660aa478f8649054e392c150828f207a0cb475981831992331c1ac827b0cd6237448e81d5105509ee04386e10dc61bac78e8f2504f61064174482b905621048c4d22b01a143a60a1805d21d2372478650e9a33a199c0a1805d04660a9c725807f1d66050c043801d006a00cc7388e1701ca09b48c490e91151475614083baa33b3c1477a86671d66060c0a1805d207a08cc19683fb23363c7c15b8e4b1d66331c27381e921bd466e9248086a32b02340655193805e09b28b1c64b0f0a465a839c63b20e5403e1fd900ea29b00e4042489991aa2262891c2fd0261440e02d90bea1fb075451250eb80b201fa1a3c347077520be489882f019141ae85c82932205410e0dc80a69b9300e403f42a38f2e0a8c7924a55891e134248cc2930dde4412447c16b002601fa422c6890c31207601790d1204e09b2404c05b010520068f18785a20219c23b4d15703c11ad611a8233068e41aa271c5c30d69050e6e4808708ee02766e488011dd6013c04388011dd6193404e8dc90ed239c40a18eb30aae156c2718f0d0f0a1ffe47288d3103a1a360c8807689c7021c0c8868c828737240a188011dd6021c32687ff1dea06043468f0d09c619c433991b70c3e1b8478e8f21229a4654404807489c737240c084e28ed3372404e814310023bac043864d0a9a062c84c881f113a232c4738919208615f433886731e42180c4228eb30aba3c8c3b487dd21f921166e4809d0286200477580872132207c44e854d1196410c7908809903a234c43591970f1a3c8a400c143013a15348cd8dc884db) (ReplayFast.packedGroup 6 0x89c147829d1cea3c4c0de8e790bd61c844cf914f05cd3c4e78c8e6f0f1217ac78a852f0afd39d673a81bd1e253ca6029847d08c63ca47848f2d1e2e193490981bd2026065c73b4f2988fa118c7948ac306ce0cfc57bc55315ed3ca6329807d02e2014c23e805d032e453419b91e310ce21a48c1909706f210242f58f29133e0a3c28982e69e53264c065814b23953c8e028864d0cea3bcc31090d122c6153c4718eff20ca1e3477e852b0f223c042f4857f027215d278ecef50e0e3c72416c675105a3bca33acef50e0e3fec33a482d8c9a014c31090d1037a153c46e832d1ff63bd4756909b1cd504f678781831dda0cd4028921b1c3202340158953086220b445480c9027a1ff2527cf0703063bb419a8e4d00a208a4432886710d240fc478909720ca0de42078f2f129204dc78381831e56293c3908954949f3bb47268f29053a1b043438f270e5a3c8c5274f2b86ce1e24795862b0a5610b427a857ea46b04f4401522b8ce219cc30f86210e063c543c48f189dcf18843384e6d9e0e19348a6491d8b76132a416c82d230640fc43384310bfe08a20a1c91d1dce3c1c0a18e6c923b06347348e091ce6193448e521f82d6074c196882ea4373c8425380531c32484e310854e905f3c3c7748e1500a61934114808d105d484638185e91d6713fc7598672a41f061c0c98e6c8017032c005842ea41b187c3384cc9805633228f5c7070ce5474e3158432a353154c796519d8aa63bfa8cdc039233318d4224417b82f607548cc4a25944a43a45215199a03e24fa8c9c2911229462e20081e0a30f017404249fd93fa02228c2c1d5144d08c60f083fd080208c28bcc3d71fd145de1fb81e0a2db00bc8d74f2387f63c8a8abc4ed091e025c05d514d9e0639b40de8f06a2970bcc07a49fd93fa451e02e912d8066020a886c52d1e093c8e16183af06c13c362e181ca9ca317fc21849fda0d23c8c0048f0d13fa3942867c5950be927f685d89fca08b0aa48864ebb8bd6129c757c02b19923aae27d8b7d90da22b24fec00920d23c34791805d231e236c72589fc95873ad47578eb11d763aac3108053100127f6004854b203e41140ce836713fa2b0c75d8eab0bd60cdc5be5045a08a2b0e0ea85eb158541167078eb51cc2433c758808d1126009c2539045014d3c3602e90a91e193946720805d231e236c7288e43067e154c5bd838706cd43ae22484470c7e151233ac8dd0ce719d42ff8672a1d317640f150cf9c1e06e473050c38c7629527ffc53f1ffd42ee02e90a8a0d301748d25067892641b2824c32b001940a60ea8eb4a03f178c0f1501b83aa3aaa809c335066e3aea808c4a70861401e31890058e261a0a791c05921523c8a792c00b01913c8e02c8e4b0012244c01c8f0d0a96288a790ce11094e3ba278fd0271ce13c768808e70905f20bc4334f0d88e211947874f059ce2188401790689deb014c8cc4eeb8c9a089a759c8bd11c939c6310866e9c97197c2304e178e0e1bd479449fd9e0e17ac23889fc9993129c86d4cc78f4e1d0c3d24cc58c3e19d25cac63b0891299e07588f294af125c00d4a238bd62c42498c7f70849249649989232021247e2ec8ff4923b129c01586212052436a48dc7eb0bf524662de81ca922b032c8c2822692270164041454ba1aa17542a54901855223fe330823291f3178c2028ff491eb410400648f382ce05ac1fe88e78bc63fd246dc66708c123560bb921a91a719348c348d18c9a246204ac61d0129233e326906a90031934400476983621da2466c04f219d23260c39210918f0f3c80948bb806601fa45bc04b233122d632a924291630cdc47948ab8dd248d2453c04f239922762df88fe912f170c80d41c18356070244ac36f200d07760d681dc912711ac8c940e9914e03a2427c8a7109d223e46a88b690532274414481f913a207a446c9011169201e48d88069103246c4404833924a20ca431c93110c5220e4988882911323d448a486d922622ea42ac91310a9208e48f88228ffb24743fe460b91b6182a2c3c8d10b0d218e4668586873722541cd4835912e0e6a419c893073503a641a80e8900f20cc074400d900e0032402c80500191ff63fe800c909b06bc90748418b7a44ba41fc629228d20f63d4916c90770fd480f48318f522e52415c0651079207632d90ba8fa306bc42640f5836603d23a6c7ab0e991f2e3d487ca8f9f1ea43e747858f521f420e4c1af0391072e0d781ca83a306bc0e846918f5a1a420f1c1b103c507a60d881e883c306c40f046dd87a24012248c5e1092115563318554854701948e942a180c247aa061c7a9018505a60349048828719340de40d1897e1122043c1490035002e91b88a8801300240b892130542050a004c08701a200240b486dd01a2002c333855502860164230855b2356021c3348cc719920a8c3d141698016199c0a1805908c2056481e400981a200240b48f050286002c0cd8059198e021c042883f007200cc7388f0d1c2e14b423581b914ce483c51146dd9e1a11ac51d41e7833601648a641698016021c775864d028601640b48085007200d47868e71037b11ac40e41698016156c2ae8cc70286021c664816905463c3423581bc82d30db404386690f450026068814300160164230865f1e3e18348c78f23010e3bac326800908d63c3401c8449091e079c72584ed00a6)) (q (ReplayFast.packedGroup 6 0x237c46e903f1ff6224c752819d032e3e8c1e18edc9c231bb42758fde996f13bc2148cb69c0b00dc01a80331e663a9471d8cc913fa22cc37687030e0e20347ef8fe51f16434c1568e051f45293e7e78fbf149e00cc65bce3b1587133c2538998949f3f3c7df8e5f00a618843268a4f1f46484c0de8671066a3a9446f8edd032e40fc66488bb1c75299e0188433041e14948914a4f9cbe3f3c03f819b0bd63b744cf81d521d225ca517c64d1e39221640b881520ea3fec107820d044e08a41e3830304760fa44198885068513560279098899f133c2c684d4945300bc70846a98d521cea47fc2b711fd056e00d815b01c127f678f8cc884070e0c20e413d827a016c33389fd04660a3c10184831c9a118c0048a29208a1b4c7228707134128a600485eb14ce393a005c08d094e002a50ec7070dda3bea4c2c2f1064123ce2c9859b09d9033e8138672819b033c00380cc90a703d400d482d91be19aa309c2950d8113ee3188a6c850314fc22642718c261aaa101c203001226142f58009027a016c4fe848308fa199c787903d04660a3c1fd904d050213ec019882d04e23c1a416c05b0cce08cc82691ab22063ad481491a902fa28ba138c4630012064c2058271205220b48a78a2884e3332c666835722a623cc739801901c614b40178ac31c3606dc24c84a501823c9c13891d4850304f402d8667046640f44fe848308fa3c3c03e904d0012118c140902910a60e1c2058f06850305c41fd82c500b6065c0a58e73003614b401784970486386c15f84a50da60a04793485390a6261a140c1711996333402d819706ae052c73983bb003614b4017906d1c360a0424c86b0930b0024101870713fa118c2f58eb2917301449174203801227f409e805b08c6293c241847d207a0cb44c2921d02e23bcc77b85eb196e261446a81971d5a01440ea8a1d040513ee02d8463090611f43338e191e1e08cc046802b094e0a3c82684fb105222e40dc92371ce603348a9902894cf192437684ff117221b447788e10d8218043354a4f801204f402d89010bd6152c4cf4a4da04e19aa0a1c3f7084504f600489fd0286390c09e8e4508c6120c23e8e4d1c9219343838a319ce22896470886d11cf17ac27f48bf8d0226820a1c13d13fa118c0048a4f13fa120c0a1482d9462462c526417b87ee239a0a1c143117e04f44fe84630012017423e817b144a3c8c416417b827a27f423188bf00b211f40bd4985930a3bca0bdc137001220b47238a670bd639cc0c3852d148639e451f4143827a22fc4fe84630012017423e8e6114ce05ec33a814282f73bc40bd8eac9cc300242318e47241e39b44c285eb0816290c8a78a38930b3bdc4c28e6a917f04f44fe8009117e118c527cee5090617ac77687071d6522fe4fe813d1cc2120c45f8a4e9cc3120c231800908fa391c00484631cc23bdc783840b0bd626548a7899e9cc3014c3268675037a18847788e6b0a9e065c19a8eac9c8f3bcc33a8f0e9c83129486d4e3fa1b62df65be84fc9c3b152c4c3413d93fa120c09e4e1b8afe40b42174e118a5a10ba48bc5bb0be5080e0ea8203246e482c48b4e0588361c841734a1d811a3c94664449b8c3a1be4335413d93fa118c004805d08fa04f47768a1d117617ac24d4a1d93fa11f477480091c86118c4c28e69032e406c7954853a29e25f224dcee91c223c84757413d93fa11f402e8463001204f47268e490936391c42988bb1d763812429c19d130a38fa24dc64d21a206f446f88dd1c7e40fc7fd8cc91c0a22ec0cb8e410787015490c42038bd605f442988b91186080c10084fb0afe15f41e185b50382126c29385511439383e456886d1c1317ac27d49858bd6061c46a48bf93fa066c0ce8985117e3ad24c2c17108c600242f588bf11aa398245fc00903aa17ac80f8985130e0e342a985fb0baa40244bc87910f2e260c3a98f38905313ec0538829117d2b0e837857e949f27f423e819b1d62075400485eb1d62407c4c289870aa617ec3c88f16943b218c42348d5a40a224a09ec9fd08fa118c004813d11aa017445d8a1d149e2b0c512ceb520522892561c64d21a2237c81f8cc91c1e3c4c70d879124223872527ceb103aa28960be85eb1449287602e88bb00a628745278e19011a00ac2538ac3115222e421784fb0ac215bc5204ac3a46e1ff406480e32475293e326862121a206f42a788df065a40fc84d8ac2943b017445d8a4f0bd603ac70a8e6f030e06e452189191439293e90f816691ab27f423e81710336067402984631cea293c7878f2d1d6a46a4739833f11a9293e3268a4f0c4206f42a78e61067e39da527ceb11e2e39bc417c33f0aa6243a09ec00913fa118c23e8eb90279050e783817b1d6904f60a1882f00ba014c03f8033006a39b47048f0f1d6a04f42ff8a4e9c13193478a910124552b0e6648e08905f050c5618367105e3c0c7848f071e2718848b1482fa026060c51b414380ba01fc0098033006a059c0b581d3065a20bc0a189409d7327f423e846300123ca478980531d7240a4795d01f12e53ae64ce81710c9a48ac90888dd11c63fec8328229203e25cc09f8eb11d7a1e242f58eb90a5615fa78ac64d1cda486475881bd1cc13c4e0b881971ceb3c4c3268e749e2700247878e730bd614b44cf899b1cf317548044e7580a6118c004922b242223744718ffb20ca) (q (ReplayFast.packedGroup 6 0x22e2843cfdf001a37f4027865120de397c8da82e11d4a0a3c794917ca0df19440278529853a128e039910f044d02461de800d1bfa003c00e803f007a00ec7df8f331d4a18bc32c8f2901223d7c027904900e90246317800d1bfa364415090b1046a0a8c72f828f065a3b7402580e500ea205c40a903f20ea200c90589ef086210cc1078091011e05142e781d9094614a41818898a093205c81f919ea0531ccc174501ba036404c7df501b8c6a3c7a809c00d08da37f2804c46d1f7d3ce637a84a709f93cae26f8e5e9e5300340c58dfc9e4b129c5144f23811a0a740654f1d801a37f478e8f21801a37f415181951f453c7e231800d1bfa11cc7e786591cd93c760bc8edc9e2b019413d431584e60c5410b4f1388f61122787c65b1b2a364c35ac0690d69393613a8e4c9e1321b427e4f0789de129c2678acc9e0729342184eb380a63aca75dc02904a2083275cc02f060e083a75ac05524113ace04691929d6341fc3394eaf85a6441c3394e798b12157a727c14d01e9393631b821a9c8f41d44164a4fa3563e8a512c519227d27be02892372416462241bc0310c5e467c183882991662034107480b8816064c102480584a20cc60dc895c80f701ec10741e58ebe151a006c00d00b207947c58331003a00e401b803500663efc7998ea51c760a1c2968251100a20a47ec90a90aae156c128862f1b2a364c118820d08ca202c42d885f1f9e397c43d907b09ae137421a85a51fbe26c424c82950b720b4c3708514905311ac118480588c608c2198c00d00b207947c5891308c611f424184811f7e3f647e787070ce6237c81f8893149e3a92083c30721a601ee850837a801b003471d803300ba391c0f28f8b00f619247ef84dd1f9e1c1c23881070ce501ee0f28f8b00f6118c23e84811f7e3f3c31087070cd6041e0f28f8b0e0e289203dc05d001a44b471d400d801a397c03d8106846318bc10690310865041e02b809f03ca3e2c0418039006e3efc799828704a2202c4d6407b813e11f42408fbf15863f3a006c1070662003402e803500fe03140f28f8b00f6067411881e11f46102c7af840107ee4482006c1d303ca3e2c0468edd1d4a03940bb802700a20034402832b23060504063832d051e0a440b48f5e8663437c76e427b8cb618dc11a8233043a403c10d424b8c860872083c08903ca3e2c062809f1dba041c7528035033a3e8c20581d5106e25f421287d504960f5420e825587520a22125c1e51f163b740ea840b12fa20a479980c51b2209ec12a824b06623fbc10b433187be0fd41f983f912ee25ec4c58295066224ec3df483783c2078c87483f70bbe27a44f8856713dd20a6062809f040e0944143827b935645dc4ba410782e207947c5808d1dba0144072802704f606e40838f3304a20294391c8251009041e76e80e5218e3f8429788f5020d07960f28e5f106e3a943918f5f00b620a42318e4d196e020c0448fbf006e00cc7998e3b011a40f446d8159070e3b747d18051060e393a726ce4d1f9d39de45c8edc9c9b39344144e75891639b63998682996f00e424380829547190c10d48298e463d7c8228fdf00b620dc75288291c7600cc041847d090612047df8fd91f9e1924376910c90531c8c7af903d065a016c41b8ea503ca397c04680271052120446d80890a9a05c40ac8edd00a20394824814490533f3c2f588371d4a06e40f28e5f1f9e1c8c7af8027011a027c02d88290932129c7df803908fa111c46d884d22ea2a8a391c7231fb2120c65b4e6984ea086a65bccb7132d1c8e3268cb703ca397c41b8ea50e463ccc01b81bd1f7e190c10d827504e6398671d8ea503924382391c64d00a600b43118e61216e092433888dd1ff6089c147829d05c63f7c39087231fca17ec2f6899e9cc319348434cb788c632dc7ec846b20d23efa65bce4d1f9e118c0f28e5f00a620dc7528733196e3efc296805d0cb2020c3418037006618cc7998e3b1fc2151c186808d1c9e3b740ef832713a5393e01780e511ea468265bc05d196d393623181e509de11c42328fd91f7e01748548635233622d470ec5db240d20de01a88371dba0164527c19700fd20de41b8fcf006a017470d4837806a20dc7ec88c980ba381241bc4710bd6079472f84ef03aa04dc01a805d03ca020c23e8a4f1ebe41141188e1c9017119421cc4df1f9d105e820885c83cb015c20b8ea503ca3f641508f5f196e3efc017852d087200dc0198f331c7618bc241808902e2202c7d18307041e217482081b90219202e317852d005e077c76e80e500aa232441b880b20821ff442f88af041a028421a4cb78072122404141e583ca38ec65b84171d4a015c0de8fbf0072020c2438fcf037217ac4ad8919133d105e02b80350106105c21cc0570872391e7ec8e058906020a65bc6470c9a0a347af443983ca10e465b8fce8873015c70d41e58066015c04181e5082f11f47df41e588723ccc02b80330106118c7238fcf03ca381420b8f5f0c8e0a3221cc0570066020c2318e471f9e024c13a80bd0436183421c828d1f7e38147af4e4982360f6c2e18fe89c8f015c721c0331c37120404144178062188c33788df207e41d4218820d093209248c641e58e0e3e2c02b86ed1fbe0ab48a087031fca1b8404980331b2601fc88d8417010e0792708c6230ce138163268e0500fe386c7088e709c37) (ReplayFast.packedGroup 6 0x41d44368fbf15863ccc13d803d1e7238ea561c4df1f9e00346fe847300c639345618e3b1d4a024c8fe40cd8006137c7e7800d1bfa11cc0664e7784a20b4a066cfdf01223e2c0068dfd019a3a940108f2900de20547fd83051ebe2064436881720ea000c26f8fcf0dea018c6ca8d93117e3efc79c8e3b15863ccc01e827a958700346fe80210c5e083c75c830d158522fe40c886d102e41d426f8fcf00c636546c9863508f642a427284fd093242f483e8f13144a3ccc01f853b1c763f84410c62d1d75033600184df1f9e018c0068dfd1b2a364c45f80cd003a008c012801f1e663efc71d863708f6112c83e90a90a7a12e451240cd801a37f4039881510323fec43d80cc8edb18d478940cd9fbe02447c583051ebe000c0318659019a08ca208c4e50ed90c1632891b0819b02447c58fdf0006137c7e786f5051e0b5420584111f461e6c7f2400381223e2c7ef800d1bfa397c14a80031f460c147fd9237019a3d7c1518e768d8b13f4361c86d10310c160018fa30d7200346fe80911f16012c40a882100e601bc1828e3b011a1b0c7948ea48d870c1471d8463001a37f480486b90c6a010c15284491e66126412880a8860b118c0068dfd1e523a9401d90131f7e11cc31a83048d7300346fe801d004600847998ea5054b18dc045c3170439000e0068dfd01223e2c7ef90a11c76022c00e8003004600947998fbf0c6e0654152881500ee118c239830581a23f3a152c00d1bfa0a540259238811700346fe80911f163f7c14a804b20f2205c40a90751ff623bc0668f5f0d8a022c36186e10de620747f28f330f2a023c7f040cd8ca2229a047c3090549022e0488f8b1fbe364414a800d1bfa42840259079102e205440c887b246e0334065808f22021bd47e786f30dc21b140458ffb20ea38ec6ca8d930ba20fc435c87c1239a24cc7af8069103a3ccc26d84d723f63efc317820f060a0bfc419510188160b52362c00d1bfa012c0488f8b20f23f7c40c886d102e40fc231847f08f63f3c7df86f5235e13fc7f085e90f2a3f92361c6c30c0a1b12850c00d1bfa02447c58fdf052a012c00f808d23ea41e60068dfd20530654037501b89321ad631784308a53194400f8528812300346fe80911f9e1ad4579c473132d0a96316820e84f30c1c5714091801a37f413c80911f7e18d432c87cc812300346fe80911c76007c1528af31e5722cc40f91ee95e71ad4399800d1bfa024471d801f235e3f8431984c08d6b1ad47998af308c600346fe80911c76007c1528073102e40fc7268f1b88f63efa726c62f20211ad632c86370d6a3f3c39986830d6a2bce23f8fce95873f843cc8fa28d6b1ad47df80911c7613bc56146b58d6a421a3e6c733090a1a0a35ac6371e3d130632c8682882b0bc41b2426b803e01ba048c00d1bfa024400e80231c9a3cca048c09115e61ccc1528fdf001a37f41358f5f0ca2105440a807508c6196426f86831cbe18dc14e8f330d6a089a20acfdf0ca202441528ffb044e0a74795426b84d63e8c0488af30e660a940068dfd0cb6105403a881b212e11fc81e881d0d060cb4799863306ee0c247f044158cb6118c40e86831e66186c319903d1fc20cb4184820f062b42841bb42a5801a37f4027804b1ebe0a8472f426b81222bcc80d826b003a00fc01e803b1f7e3ccc752852d04620924814838f054909ae048901b15e609ac152c47f147509e678f846d062909ae0068dfd082a3a94010809115e61ccc1c7907905d2092413a826b1e660a947af804f1e3601ba135c0910e660e3c174827922020244260800d1bfa1054752802115e61ccc83c82e9049209d413587cd1e663b741518f5f0586013c78d912b00ea16f42318514a20300346fe84151d4a0084048873315e60e3c83c82e9049209d41358f330f9a3b741518f5f05863fa40278f1b225601d425f90088f9b09d47998249001a37f40108af301ca1e647f0862d0a5e0c341068417882e042a20ac0910e662bcc880841508363f943e6838f220f29143eb8a46a20344040488af30e660ba44a0800d1bfa09d479980231fd609240e18af3039a066476e804d0f323f84316820d10be464403a846308da43047df510181222bcc4a09101220e0e3c88c9078a20f0e3c814510195e625041c7904d20f12bce00681911bf91ad60068dfd00462432048cfcf001a37f40488fa30d6a3d7c1508e5f009622fc0ca8077102e205481f923700d242c414780cb00062bcc7f091af1f7e421e23d899695e700346fe819500ee20644368fdf11ce1e543788fe4917f00342398dfc8d6b3f7c0068dfd009e194435a8e5f053a089c43391830196000c239906e8d6b3f7c32886b491730cd457946b59f4600346fe818f08e62504049800d1bfa013c7d1911100ee3b7440a805f1ff6089c14780e1034e05248b740919f9e3f7c45c809108363f9437888bf132d02467e788b91b2a364c0488279210e3d7c32d86b4a10f00346fe8fcf1172024413a8f330046092402780731e3700346fe8023102e41d4106862d1e1f1e647f0409181223c6c8638f0f210e3d7a863c00d1bfa0074011821b1e65421e7ef8651001a37f402782e1051e128a78ec86b232201ca78dc67d05d122e60068dfd08d23c7c18ac6351f7d02460068dfd01220c547998023210e3d7c15082a300d2397c76e90b11e3a012c14780751e36))))) (q (q (q (ReplayFast.packedGroup 6 0x46bc78d42a58c5a0c340378859041d034618e8fd901f23e8c07180030cc20a9479980d1056308dc7df42a580820a9211bc63523ed034618e8fd901f23e8c35c800d1bfa397c02580d110be4644236807281a30c747ec80f91f461e647f0862d05463b7435c800d1bfa08340bc80d101c610e47c58003148a0b2451982b5063a3f6407c8fa305463b740688e5f03c243f207cc0d1063a3f640068dfd1cbe10e47c5804b01f23ccc0119079102e206481f8855046e3b740bf912105623efc17e83070c5e3a943b490a3025d08de0068dfd031e08da533c62f14cd08de07c8f331cbe000c33084391f160c747ec82b1060e3a940758065001a37f4011804b20f2205c83a808f1fc2206c84b80d10f2a3f94923832d046e416c0b582b513df177c7fa40f9801a37f421c8f8b01a20c747ec80e31cbe000c330804b1b2a364c40e847b1f7e009483c88171036208c84b89ef00ca3c5411a803d00820cb471d8ea5011a0624522837906ee200c16680f9014927be0068dfd01a23b740bf894081a30c747ec80e301a227bc7df51218c6a0ac418383091d4a3f8429f804308f6112a4f7c635000619848fb40d182e200346fe8e5f009600940688fe100de205c81f846d235d0346068831d13de3f62851c1b703aa102c0ff49ef801a1e640d24769801a37f4012852508da10ca068c0030cc2019406882348e8f1d1c17d42b1801a37f4011804b00de205c83a808f1fc2206c84b87951fca09ee206837a81a300346fe831d1fb20a8c7d1806502e2397c0258d951b260cb406887691e6609ec00e82b08ed300346fe804b00460ac6037881b212e0dda068c35706b6019400186611b2a364c06883bb056208ca068c14b065a00346fe84391f160c747ec81711cbe012c0688fbf004a01bc40d909705463e8c0b891d881a30e8417e831d1fb20a8c7d180651b2a364c31a80d11e660c241838fe11d4a010c29f89ef0036419c226431d801a37f472f84391f16000c3308417063a05c403b88151036425c0348233046a0a3c19687691dba20ac8ec8fa293df00ec8ed476983aa27ba18ec00d1bfa000c330831d1d4a1da44158fa3031225023b4c00d1bfa0c747528edd02e6250218ec417001a37f421c8f8b1cbe000c330804b1b2a364c3b4806501d608cc11a82b505620d441ab83bb1f460c7479980230c4644840398817207e41d4533808f041e3efc7f082fd21450c76020831d042e0f748b3476980d21da2890c00d1bfa00ec0218e3b1f7e4444237885f2322402288dc0410c820c7c10e47699dba00346fe80030cc2397c3b4817921f9284e4ff844f1425446601f8446a223188c75d51018c86011422650c784a22632071c0030da6038a347c87b05a5038e0718002848f1a3c1234fdf804a01d2527c4dd1f9d10e6001815b8552038e33080690465000e00180e31cbd000e0018fd91fbe056c5278f330c46192486384390cdd431e0ad800d0ffe37f2850c6230c921bbc7238ebaa083192433840e380063f645278f330c46056c0718e3b1fbe19240068dfd09cb1394804c01f009601ca21cc6ed0871293e804919111ca056c0018fd91fbe19cc3768a4f1f9d40260ad8f21801a1a346fe4a4f9e423efc23c8a4e9e4346444728fdf00063f6432490d0949f000c7ec8fdf232223940ad86490c8641f402284bb0966112c33880031fb236546c9861f1fc214d45274e71808a112a46cc01f0c921bb446c8072949f136c2d24417801a11dc6fe415b801a37f400184771fb1038e0018fd9001a37f423b80e281e7105c10740e3801a37f4079804d009e3b747af91ab001a37f4079804f1ebe199c0258e5f009a3b7402480031fb2038c799862320123f7c3248d951b263e8c0ad8f8b0dde40f4119866f07f60d5c15788df077641d485b90d304923a9401d91b282b700346fe80f30096397c049804f1ebe013476e804900063f640718f330c463f7c32482a702d2056c26f803f00763f3c7df8ea50dda39c483f8eb881e703cc0018fd901c63ccc31190091fbe19240068dfd09ca01d2082c499086103ce0018fd901c63ccc3118fdf0c92041407984e5a322470a082c00d1bfa01340278edd1ebe063c52740f3a01200340398dfc81c700346fe90a11d4a038c72f804b2132038c72f8fdf00063f64324881523223c8447788e51f161bbc33786010c25038e01e80630126006c07190a11d4a40240068dfd1b2a364c26f84e5218e3e2c13a913d22b606dc2e184cb0822458407982fd1dba01340b98075020a410440d50c79fbe000c7ec84df1f9e1bb41628f38a14300346fe803d2142397c0318093003603ac76e804d201201cc40c886d01de000c7ec8fdf1b2a364c26f84111f9e071437684fd093244aa850c03d2012431c8508f8aa18f00346fe804b1fbe000c7ec86490dde0a540398819232221ec47282d31ce219bc1248fbf0c3e458418f8fe0a14300346fe804b201201cc790c03d232223947905013853a3baa804c00d1bfa008c0128f331f7e190c794900904ea431a804cfdf00063f647e786ed1e731cec4d04f2988f20242790cfdf00063f6432482750436186c3384ac38c5e467a45fc635090a0242068c04504f503360218ffe812300fc0684003800602447c58fdf001a37f46ca8d9300c6137c7e786f5019a0004026804f1dba3d7c790847300ee205c40c88bf207e) (ReplayFast.packedGroup 6 0x29618e800d1bfa397c02582b51f7e009403988151ff603447af800303fe02941968229044619341478291055502960648205014a14f47fa85e30a7902961028171063a00346fe8e5f00960ad47df802500e6206442a8817207e46bc7f08333014a03ac3b484a904b2206c83282d500ce3f3c2f582010afa074c2a6816e85573e2c7ec871d05cd081600681a51f4603447af8edd066a00346fe817f0192397c0f0918481933e8c0068dfd1cbe03447af80c9031e0aac1028edd066a075480f8a26840b03240068dfd1f46063c15580a501d60c7472f804b056a3efc012807310364194033820502d50aae0068dfd1f46063c064831d1cbe012c15a8fbf004a01cc40d9065014a03441b383fd01d6019c0b382058a9a0e6c2be40c9801a06940b881ff1f460c740068dfd1cbe012c15a8fbf004a01cc40c8855102e40fc05280d11ebe03ac8d78fe1066612a43b4839b04b20814100840f03a63f94064832d24261e547ec4259814a06dc24e81328193000c102880b081e3e2c7f282ab019107fe7d1831d001a37f472f804b056a3efc012807310322154204818f04b20f7c20b81fe8a7b0294272c0eb00ce05920ffc00d1bfa0c7472f804b056a3efc0128073102e40fc0ff832fa35e3f820ffc409014a0cbc254831d001a37f472f804b056a3efc0128073102e40fc1998433086216bc0528769031e206442a90751b22083410783c705fe13940ff82050b96075476e80eb026600ec2938e3b0942093444c44e5849212a40068dfd056a3efc012831d1cbe012c0398817207e0ccc2188499014a1da424e80a3026646b471d44a986660c740068dfd1cbe012c15a8fbf004a01cc40b9075014a0bf4254449d801a37f415a8fbf004a0c7472f804b00e6205c81f843120ea0294020803b1e6638ec051820c84b3029424e80eb026e00346fe8fa3031e102418e8e5f00960ad47df802500e6206c84b881910aa205c81f91af1fc20ccc219837904b2105e0db8205073717ac20b4333856a3efc052862f065f446c799425981a23d7c1978333056a3efc2938525063a00346fe8e5f00960094039881b212e205c83a80a501ee36441bd82fd0266010401d8f331c7608341268259011a0e6c40388028953083c18f8f32893b3e8c0688f5f1cbe3b741b381e108730cd40ea897a863b000c0068dfd056a3efc2348a4e853704ec40142978c46008c326804b102e205483a8ffb216e083c45b8eeb04520bb41e3829705360b3e448886f04c50ad61678e3b056a12747ec42b5801a37f423b8f2101a23d7c0068dfd1cbe012c40a91911ff623942548fd90c9a11dc18e8229056a10e47d144a9859e38ec24ec0a50086000c6ca8d930c6a11ec789844b0972139c8af431da32223940688f5f001a37f432684770ce10b3e052804301a23d7c72f800d1bfa0b3c7ec864d063a3ffc7f0861f08ee139218ec0d11ebe00346fe82cf1fb2193472f8463201220547fd804b045246444728439063a3e8a21cc0d11ebe19340528043066a3b7433880eb0c36188c30f8f331fc20c7c29f821f22023fac099431d81a23d7c0068dfd1cbe0b3c7ec864d20124644472831c859f18d405280431e26123c0528635008611ec225853d1e26000c04f84dd09a10ac6010846d233d039e01e821a81c7224449087b281931f2420340a59d4a03240528409001a37f40718fa30312008472f804b00de206c84b80e71e660dec17e830b1fc206fe320821881cf206c84b800d1bfa0624183837a8193092405284091d4a00346fe80e31f4606240688f5f0042397c025806f103221ec0648f8b05220b3a064cea5001a37f401080e31f46092472f804b031201bc40b907504123ccc05283d504ea3982052cea5001a37f40718fa3031203447af80211cbe012c15885ff05aa3f3c0378817102a464483a8ffb11ca473411382291f160a3c14b829b065e03241728249014a082479940c9800600346fe86e10e3a3f6423a8672814b00346fe8ea50042038c7d18e5f00960624037881b20ca205491b88171046364412482751c76023405480a510061264253849d095206fc07380fb1f7e226c83e858708c603242e785cb0aed0826183820885630ac420bcfcf05ab137400142b19d4a00346fe80e31f4606240688f5f0042397c025800300de205440c91911ff621ec47282b10dc20b547c5871d1fb2193423a866e85ab1b840688f5f1cbe000c77a82911fb20b5438c840d1fc90ac60068dfd08e6038c7d1800d1bfa3a940108e5f009606240378817082e3f640018655207e467c1584417801a37f4752802101a23d7c0718fa31cbe012c0c4806f2322239432684750ce1038e75280e31fb203447af864d001a37f40108e5f0096105c039919111ca3b9c7df831d8ce20ad630d86230c3e3ccc7f08045084d03e63218e7081c700346fe818b001a37f40718f330042397c02582a51e1d038e0018655001a37f40108e5f009618dc0718f8b1e3e1e6c3cc8fe51fc2062c2978071102e206c81f9065235e15fc7df85e90f9a3f3a071c00d1bfa062c72f80d11ebe0a440068dfd0c6e0084025806f102e205491b8a51107200346fe80211cbe012c401808d1c7600f410e82fd0632042c2978fe081a300346fe8e5f0096038c18e8fd901f23e8c35c82a30f323b747f080d11d4a05cc1528f33103a118c0388817207e)) (q (ReplayFast.packedGroup 6 0x2fdc20781f712b9493e91f820d17fd493634b8b3ca077095c1d183b50512263243ec3b5249a0a3c92183a3051221f400e903b0dd2493c5db8039006e303c91f8bff0c4e0b4c1069259a0ea21e2927c6e904ae0b4c43c88e920ea22ac41f922da45a011401c8bc6a45b2f5c01b8cc0a077168c2c88c1f17ce095c927487d876a0eac92682bb057e0a3c921801d10fa48fc92c8629041a216c43d82d30dd21c0492f487d876a0eac92682bb057e490c1d182890b4606cc2c881b5212a134c02081b503664254147801d036240ec91686e924b6497412b82d310f221f44749191115601bc635817102e6062464a8d2724c30d448c0525b8dd206d40d9909500e6205c40c903f10f64982916cc1f1a9e095c928503b836a06cc84a800724b640ec03b8817103240fc411887b24c6307c9168d4ea4c71ba4930c2d304ae303c5fc8627056140ee0da81b3212a4984026903b23560654931503b8dd21a1c5fe903b1929498e37486871816349c81dc257095a40ea930c04d18f632940c491ab1a6d496e003925d24b6353c234925f89be359a92ecc0f08d2137c609525b8dd2095c1698879104602a426f9248a4b3007491f8bff19a61ba4169887910fa23a44119191115633040218c5b24ae01bc00380a90956137c0045257836606c40b8818902e632f4643925586a20592926d24d07460ed4144923f1319494e14a82d2a49f00e426992511a9d493692183a3076a0a242d181b3035e16440da90950082134c9268d4f183e31ec2568257151f06e4547524da48600dc1d183b505121a1c374924f176e493485a8c02a4a312b44d7524f84ae263287fc2930ca2013c16990ff044d49361498651009e48c69188226a47f493491f8c1aa49b094412b8ccea497492c14a829119ed492e2d185990b22167c61c82932101492692484ab094a303a924cc13095a350a723ce47216d491e85b9245a0ea237c3365243836606d400d523f84a62ffa350c6a10d4a18620f2c63b0c72150204dc5c10136024c2d283a5039d04ae09581e4a47707ec0fe893ca47305740b0801a82c70ff42ef81630b0148be1fe815103c148ae2ef815303c5487e2ef81530b01057e1fe815f03c10e5605981d084cf166c2ca855e84c3099c1ca8260a40f1414903521d92ca07bc4be4717891e134a03cc71700f1486e08d8326a4130f041639208a43318e435686178c2e1d8210fc641043d485620182c18ef617743e742bd85820ea415e52118bb605342af520f823a21328e8c3db23a120f63f4877b107912463bd8490a41308ec13152058b7a402a8fec3f90fe247628fdc52101e947de3fb8a26a3eb0fd41eb91db871e476a8d9c38f2365476e3fb842083bb17441f8876703b946d62de91b4a3b30f4c1c48420a3ab0fc42e887c2a3a7125c83651d1823607228d4c6970e1b13d438648ff8c7a086a427c3cd11fe1d4c427892d235146e630a91b890a316cc3db42cf84760b3a3e2c2c91e3d077609f87c510a20772437c89110de097a8e5c38b0841086631e8218a3871fd47524303860607028b7c7f922dd24be8d4892f0381412e3f6904aa36b1fc42eb85f6a3670f5c21051b187ea0b7421151ad84760b2413151a98d3a16cc3dc51a18bae1fac2fb4bb58b662ed28c5c5bd1ffd462624784caa30b0bb48aac75320b51a9e11691548d471a9c3518618a2fb0f9c3e051778fe645be28585fa84070fcc1014931871e24c28b1c057010945861e587530f69453635d90c8a27f06840198912a26b0b7c90a51238d761f0a890c63b0895442680b87b4a1fb104c80687b6a17744d43e050a38246151283cc5bd0fa23fa401d80ab021e006a82dc3cb1ce21ed2812c63f08913ffe2ea850b0be93fde2eb85f49fcb147407a4fe1871e10727ecc5bd1e1d3f3e1fc87ed07aa0e3c2104fbf82360c925cac3d505b22e527d1c45b0c313e2e16f8f5f8fea3cce1c784249e43048c1924f1f8d761c3278dc5230639201e30888069e2b16f43fb8f0f8baa17da386c70d0f853b762ec900092771d9c176893a9d4b0fcc1c284209ce340941884e618a32150272fc3a9050938ee81086dc9bfb04a47f44d95a0421ed26c8c7bd1ab5223e051888e927724ec3e24b9587ea108a528c7670f81293e3fb889a94670bb44484a278ba617da447c42b11fe223c25748ff878e16bc05181030381226e2dc85f6911f22344254855911e24aa41ac63b103b0a0c12086aa9017010c5ca48078c2e1aaa3e4c041042d1da62de81ce87070fcc1c184208d730fec1a382c28aef18bc75d453d8c6e12a601b821a893b120c85d4417811e0c2418a440f809601ba1cdc1891d720cce42c8076865f00c40479031235d0c7601d8133035e07142d242d580be3fda15ad10b1d7503b607682fa801b188c0118817102a41d47fd90b7041e3bac1e3823b00190aae011910b22210036326804f1dd60aac1144003801a13ac00142ab85da09b61f4829f10ea20d212cc64d0c461c1c3374205804a06548e8420180424264884826c83ff14c48e940d180c223fa064d19111ca02963268670801b0c740068dfd1cbe012c15a8fbf004a01cc8c888e501a202947738fd8814b00346fe8e5f00960c7415a8fbf004a01cc0528817207e0322068c0a5063a00346fe8e5f00960ad47df802500e6205c81f80d11ebe19347ec80c9801a37f40128799065d) (q (ReplayFast.packedGroup 6 0x4442442c07906660ed41d5888517ce137c5dd82bf0e0922160da81b3212a0ccc1da83ab08de353c26f82bf18821c1614a898e8d1b061403b4079866606cc0da868d00f22edc5eb9095178e4444850907517ce237c4424079866601e460787050ce642e43838d4f108b13746a14705803e23948c8807700e606540c0804f1a4e32548d58ce680f30ccc03683b503660e8c0d781b5212a0a0c03c8bff0c46008c38288df11ca41d48c8820f00ee0bf40b8818103162ff45fc804322cd1c1633990b90e0e493c60f40798e0a06d40d990950c7621148c888e50ce642e43838cd3001212f403c4845803e06cc0d8807700e605c40ca8181009e32f4643925519651c1688890a110be41d48c888df0ce61c1c4a9468d866601b43468817232240fc47286730e0a4342346c68d1089254e4a98c131ace40242758c4492a7137426f8c1f20123142422c845176e2f4c4a9864b0c9a2fbc85f8bca92a700ac31081b3035e19c40de88df177e40fc83a8433235e15dc2928beb178e0c6c0208132908b18840d981af108a19c40de88df11ca40fc83a919123da2edc5df802b0aee10cc8d78bc70a4a2fac020831f863e04ca422c64912a6205c46f884523da221633987071109254e0d981b5207e41d444987050ce623948c891ed176e2efc2bb8bc70082006a422d1ed17cd1c16326864b0c92188437087070e0a21145f3888589ba2f6a422c02523ae10c424c88451b3213746b548458c7221145368d9e908b18e43a187891b4634043449112866701b460383331a2222146828953179e007c23b819500ee205c8c8903f20ea23948478d090c4246bc86892491a3a191c3248d210c721d0c4228d18a11f06cc0da923f0035254e442908f12a63412847c3331a2201b44cb846b24d249ba4a9c193128206cc0da807d003522169218953066634442cc859f110a338485f8d212356323c2af908f08c6236a847d251211e4922442d251003a05c41b681a90c9a498c647819b03322f3c6318477009e01dc10091911a1223940229249110a32e24a9c3331a2201b40d981b112a6059c0b2832d06a20d546708d2124e649ac928854f2492013c46f8bcf207e496a939d26f24e3113c4cb495392a6490a937c46308d611c46848d0d24db18ec7834953991e0ccc688895319c2498e931926b88ee11ac5e7926980723422931c64d24a219c4847c8df11ca40fc8c8925b179e060403b4953991e34444a98039006a440c92d8d0918c63484457846b0a5a05dc2a9908e92a7323c2cc859f179e060485f8d210abe154c4a9525b807200d4684889318c5494631086231a12011465c52498c9619c291fc045008632e48698c62a07701cc8c888e524193c1e25e8448866706cc0da833300352e660ca8074866701b41998b478cb21a16393863108fe1a0a199c3331a122d1c5e7846d003a01b43188c071a1a439425386590d0a1bc63898a6c8d0b2e6468486310762167c68c86810de21e543c78d1d0e9a348431591af0e82186432788a90d0a235a378cd0d0b32164469285f30bd21bc45d64b999a1a18c42cc85910d061c9469285f30bd22e625a3c33300da342401a8c63180e16442cf852d0a862d1c68690e5094e280a5a3c6310e4e122c260433380da0ed41d1804505060cca43ec33715bd0cce23d8039179e0ccc39384bd0d610cce5798d0c80db490c0368d15180e21f41998d08966b1b8c33643338086318c01c8bcf008a32e400e818b066611cc68684df1876012c41f885990b201ba199c039179e010c631818b008a32e4199883e90fb01b46038d152486168c2c8859f085212b4269887d04b632e40208c63151f150c2968a0290fb16442d1842909a601b46038d1507460ed414492508197129c4d7406d90fa0e8c1da8289248640ec6a5806d17c600dc01a8c77247e16442d184d31836032c26e8d63094e2a3a550c4df1899032e43e924300da2f8c01b8ccf07460ed4144903b1a96306c2bb885b104a007491f80351b12032c1d585910b3e3c1c6b184df20be313414a92650a8610ac59a40cba14235dc241899680db21f41d183b50512490c81d8d4b183600740368ccf0082032c6bb846f154213ac6c486ef0c9227f49244aa190fa0e8c1da8289248640ec6a5801d183601b46678041019635dc2378c77189a012c10040cb9a9611b463b9263102e40fc63b8d4b035e16442cf8543145214b42538d6308fe2d1c0518aa080db49a42bb885f20f6464442b923700da4024726925a80db11a40368d6309ba137c6c48c4d011a0a5406552698aee217c8c88077081e11a492d503b803a011401c8043247e333c5f18c772076498a933c04d02e601ba931c18b00ee103c239925b989a492626f8d62a077306c40b9075041a4444104862d1aee34cc3cc8d8c90fb490c1d183b5051221f481d92630b2200e42d184d324b600e412b84dd249226ba931c3a3076a0a24921887d2076496c26e9262a4cb0234054526384ae0e8c1da82890b4616442688bdb24bb12ac4d7507fa0fe20fa547c1af151d496e2d18591176e00e401b803509a648fc26e924917f2303c2c8859f0a8614b45a6524f89ba304a81dc87d2076490c00e81b3036a13746098701249e425460792490c4e11a45be8430a49f40ec609870110fa490c00e83a3076a0a240d7923f17fe18a4927885b10be21ec8c882d709d6) (ReplayFast.packedGroup 6 0xd41988c6e856b00dc921420986122b2207dc6f509f901e63828079066606cc0da82b50036007427f8c1717be357c07d8d7b0dea1abc84a8043199631cc1288473031601dc40b881920ea21ec10482d31a5e0a3c0b4832d06a20d4c64e8d810aa6427a357c33300f21c1427f8d5f01f635ec37a8bdf182e06d40d982b5003600746a38469094e15dc665804118e61abc3618c9c8d5f06d40d9801b003a305c6af85771996010463984a708d246ac69781890d5d1b0e02681730d8503ee199870500f213fc5ef8d5f182e06d40d9801b003a168c0d7859101f613346a384a70aee332c0208c73037225a22bbc4690aed03ee036868900f213fc60b81b50366006c19983b5074618ec84a828319960944359804318e62f7c60b801d035e126422184eb189226c44ae804b011a499407d872289ff0ad4382806d09fe1c2631886890e26199c2d18591046e133435544ff80da06d40d982b50036007438283330b4616642c8859f09fe133438491ab207a42fc2af90a9110a21e464c8d6f0aa606048e4487988c616642cf855f07561f4c43c8d4f1aae325437a8553142628543928d9090f316642cf855f08c60eac2cc87d310f2309c6cf8cab094e1bd402681810d8713f4361807090f3118c43c84a7183e2ff437a85531426285439287bd185521e65028553194a1bd443c48858b32167c2af85a30b2213345db8bdb17ae2f0c5f784a70aa62812384c4ff0e121c14442890d88da11cc6a14709932e1a041998705121a168c2c884ff099a0e8c2cc83ab1452107c2f98b330e1234ac69b8d271a7e129c37a85e917591c268f681af103221ec3848d671ae61bcc2068a9e8e132d2c37a87091b452d2e40c887b035e2a7c2068d5b094e2c7254fca9f1716028c16b4b338b2216642f98c13183e302c61586f5081a17a45c94a29921a13fc0da81b3003600745148c0b181e47b440b903f235e1e546114a29921a13fc0da81b3003600743828a291a8634ac8f68817207e46bc3ca8d6a94530ccc382890d0b46164427f84cd036a06cc00d8a291a9e1bd44d04a29894e00741998b1d0dea34dc8f68817207e39345148cd3008231ea486c9970b461c142c884ff099a0ccc5db8bdb17ce2f5c37a84a710f31a04504487785061ac2362c78306c91abe362807689ff13fc843457b832a319a27fc3330e0a01b415a83a3076a06d40d99095050613fc486847b11b606d40d9801b0086425400e83a3076211cc0048c6f04a215ec15183211a560c1c4d3457b831616642cf8c990abe0134152878b1ad513fe23d88db036a06cc00d84290cce2edc5f3922d04a240f411b8725107a1e0c5f989b70f7a2fba15ac705066606cc0da82b5176e2f6c5e586af09fe2f9c14986510dea221484a8bc700520944169887910ee41d4477857b041922165ed846517ad13fe3578463110a196427f46af8e0a0ad45ed8bb70b4606cc2c8859f036a1abc84a801b099a2f5c02084a7151e2efa357c06d110a2ccc38986890e0a18c42d183b5074616441419167099a1aba599c2b517961c145db888506660ed40d983a3075606d415d8be705262d2c84a847b05062f1c1288b3296972f6c5db85a30b2213345eb84a715ad1bc631883b10b3e1a2430c87990f261d3215ac3330e0a221403686310b46164415a8c03009e33f45a584cd1b3201cc40a8ffb060a1bc460f4b4b99fa0ad4601804f066606cc0da90951696254c60f8073221e0c1267ec2b50e0a24362398c12856b0ad4442865912192d2e4428659218e01b2486c4630e0a168c1da8599075606d40d884ff0576038427646bf9a86330437a8e768c03013c486830489ff401c03642b586661c14442806d0c62168c2c882b5099a1bc400f81b3036a13fc00d80410c02013c0398817102a40fc7fd83051ace353c7928c7a8c0313fc0da81b3003601046758cf719ce317c37a84a70d8a1a3227fc01f09fe33ac6738cb30aef15dc8188e4c89ff007c0278073102e205483a8ffb060a334c2bb8d4e856b0ccc382888500da0ed40d983a30b320eac0da909508f60a0c8b382b5009e01346758cf71966322c37a82510aaa2d243e98cfd0e4a2d2c3de8d00856b06d40d99095003e01cc40a881911de21ec436923f19d633dc65986f504a20ad427f82d7169218042ff87250d7e1f84680523f803e01cc40a8ffb036a06cc84a830519a6094456551678cb2431e3898236910b1c1403c8333076a06cc1d181b5182e2f7c6af8cef110a351c84a8283218e332a442d1671af6013c00f84a708d201cc40b8815207e3fec21885ff114e22128b3c04f003e06cc0da86f505260c14433886b10f64644169807304a211a466590951a8d1c16199807922260ed426e83ab09be0afc62487051af5444e32c868500d9423e31882710d05366600f8025181d321e6438d9913560b244f94d99858e0b2c4da4c87934a271c16689bc98a33ff411349538046007c5ff488589d6312203cc88509ba01b4442868900f20ccc1da81b3074606d4628863b212a0a0c4a98bb7178e0944014911110b620942758bbb24ca1264359495388ee01e2442c079036606d44428953212a3146628846f08ea350a628cbdb08ce2f5a4a9c079066606d40d88477176e2f9c5e386ef04a2444442d887b24a60b4c5dd828f01c1221603c8477110a0ccc5db8be7178e1bbc3248623248a)))) (q (q (ReplayFast.packedGroup 6 0x2b5215ac00d1ac6088445f8d4b076a0e8c1d585910762167c32d823320be2454399803d00761a0c6678c770c6636341948549061a14c44e94221801a358c26f822117c619640368733046e352c150c46d132d08860368733076a0e8c1d58089056a0884145851523b60ba2110c7330b460ed40d983a3075616440da84d3212a18d43e6828b0caa196c09dc2c305c5003609d800d1836088401f8297836606d402e801a82772f8c2398221001a306c01f891519e62f8c1508577189a012c09d8ccf004606a4039906f052e36246bb865f0e3a08da150c13b001a306c27783b507460a8248ac1b3036a01a400d422189de16442d184cb1a9615dc626813b199e003460d8221225209240198be308d2012c46cc62f0062442c10645778276333c0068c1b09de168c2c881b5036215dc68a82210492018c46c80e11a96132c14782ad054e00c431791291b1233cc019865117c6013c628820c91b3003460d803f036606d4442c063003515de09d800d183613bc1da83a3058a0a8614282218b4606bc2c881b5017e02e401f84ca8277003460d84ef0b4606cc2c881b5007a04ec84a84cb225104ee0338ca100c6313402e8be3009204ec1508cf3001a306c27783b5075606c411082751a2a0ae41488aad15aa115c56c8181027e48a209dc57700ba04ea150c0690275088601e85a3035e16440da80c11546132a0adc17f00ed04ee0068c1b007a490a006c00d0276313427785a30b22027c26881b3035e06d403190951a96129c540801b0082056a006c22117c6007c09d81a9199e0a846bb84750c462214679804f11b201cc155800c910b04ec626809f00c201b41538a148543333c1508d4b210e08842bbc47317c50a861108be3003e04ec62684690aee393468a88b30542207c67985ff809e01ca110c13b189a13bc2d18591013e134402b8bc300da0ab41538d8919e608846a584a7110a35dc2ff8e04910b194437687fd88ce27f22ffc03518ee08846a585910b3e2a3a09dc5ff02762f8c1108d4b094e118c2418d771c1e33222ffc4ef0b46164404f84d102762f8c2cc80c50442352c253805d00da13b40d983a30762167c0da801b006a00dc63b8ccf0bfe35dc45a86331b1a0ca42a4830d0a622dba2ffc4a708ce2c2a110c05d1109056e0dc8c768277027c09d815b00d201e20adc13b018a13bc2d1859902b613b209dc4732012443c046804b19e604ec6c485ff1942007c27785a30b22027c26883ab0762402440b8815232240fc06388e50522345432f8221045245ec3298d7700061c743c98361046e2bd42538d4a844313bc2d18591013e134419a8221067e34cc00187931aee33246a587fd1c22333a3fec5910b3e01143219101084f109c10e83170a8917fe679801f009611cc8048817102a40fc2ff8ffb04520cb43fe45ff8bfe19343298d771b26155423d90111a951ff60d981b100ce49c40b7413b853a194448a40c7a46e3fec11180c702761ff25fcc29113812f0e0da81b100ae03825dbc61d0cdd23d658288f5150d2eb62f4899e969734346b3830519d52cce2db83d10f6d285603490b4914721cc45148f583da261a2fcc1af036225cc4ad85f903de267a2fcc7150b3216442fc48058b461664276470985222b1a361c29324660c1235fc6310caa4012198c0790662018c5dd44ff92e607b44ad410b91ea042a198c07900ce2f0c5e7806917960a441d580c5076a0ae40d881d512ed032e318868280f301b403c80cb06660cc2243c05323250cce31d8039090e3c1a198c079035e490c01b803506622ffc8708c5a866301e492183a3076a00dc141898d006a0ccc198825117f10cc61d183b500f2490c01b8283006a0cc419981af100a303c27f807d0d5f11ac4cb44ff981e16442cf8543030e14b451f4331836606d400d807909fe305c19983b5074600dc01a8283199631cc12881af066113fe88980cb80f206cc0da86af09fe168c2c88079110a133406583b503660e8c0da801b006e0a0c50a40cb8d86032c03686bf0e12305a35fc3330d8601e40d981b50d5e221460784670e0e06cc0da801b110a303c01a8bf90d7e42fc613864b22191afe01a8bf917fe0e8c1d88c0b06420c1c4c840cb966601e43618333036606d45a580cb1826359c6af86ef216a006c147803700121a3e888868f10b5032e03c81b3036a1abc19980790d862ccc5a585a30b22221426683b507460a0c9218035216a0a3c5d680cb1a8e33046a786bf24b244425d6cc17181e119c5d64b4b856a2d2c4428879176e119c611cc1704a2332a5dbc88510f206cc0da801b003a00d45d68251094e332c70b8e3e975b305c60f8bf90e0e19248864b3380f21b0c32d8b3304692d2e6098251001121e643c8c0e96670eac1d8849d090602241c38a9f82b21b12514c03503411b0e38286c28e4731241488cee8d8701e444286c3076a0e8c39182830b4606bc2c884cd14091b0e1da83a30e460a0c3618079066601b42d181b30b3216440da8c0317ee13b400d8039099a303c5148b9d145e305a514c5a30b2213346078b9d08ce305a50ac1af1409284e4fb8967014626b2502c95b1332028c4c64885836606d401c801a90f309446604723856a01e2382c3b5075606d40d880e109d60aea361c079036606d427f86af806e006a27fcc1300f20ccc1da83a3050600241289243035e) (ReplayFast.packedGroup 6 0x27415581b3036a0e6c665803d00350e6e1558259013a33bc02782011a8e00940398817207e06bc46c86b50492126405f4259813a0aac1008d470362245401d803d18e6332c317839b04b234bc0268c9d24c205c403b8817207e0ac212cc09d055608046a38915007a332c317803b18e600948248072820b08046a3862f004a06bc0da807311b2205c124903f020a0302100c00d007e1324894409d855601ac00681af036a0964100801d004a008c399882501821ca413f809c8403096415582010af621e448a803f108915ee15582010af6245401f803b007a34246a786ef0f8d15ee1558259040215ec00681b3036a161c84a87290012359c6868ceb0c46200a2c3cce70e0a013c2c380728e5318ec79445879a12492c2c3457b801a1ccc007912884030964155800d0af60804007804900c603a4686872919d508062bd8259040221e626e8ceb009e226426e84eb0e53311478e88b6840315ec310842904b20aac3948ce11a1a013c43c803b0402318a43cc0e900191ca6382924b0e52012c0398587902a46447fd88e51dd6161a394cc390e52200e02788d08af70aac48a803d0076188412c857b1006318c637911d09ba31ea401c915055600ec01e86210af6096400681af0d1a205c81f9075100621e426e8009216e092405f489989ba343243cc3b5075621e415f8a1490f30314394911d20a11ca62d185990b22167c92f90808af7003c0d888df11ca40fc83a9191086601cc03b804d02e21ca462b92610af51ca639492568f8f06c46608c6b0c46353c324866f11be239483a919121a601dc9338d2702e2498464a47298202083a12cc259055600fc277806b0ceb12344cb45f98e0a30ea12cc5f9055600340d981b5122a19d424c84c904b221e40398817102a40fc7fd87c721b6339c45b801b00c61ca212cc2ab0bf219d448a825910f201ca12cc00d0992126440b9191207e23943e390db04b2339a43cc1b3036a012400d4675a2520aaa2fcc2ab001a06bc0da8001003a00940118723122a1c1c41284c90182092413f8cb30d8617e433a84eb0e5120960eb8cc09007126420787328f8f126426184c91a1a436c6844723835e06d43914733898613246a145f9835e06d46a785f919a51ca60d781b5188217e461a4723803a00940118d09197217e6264827f018114a6326804f20d5149e24c840f8c4210c2155c079001a0ed41d5806900c60ae42939115055614a4402898f0bf2263416489a0855701e403485270756018c1da82b90092003c00684dd0e3a103c6778cb319c2300c1558ce68e3b11e4936440f80f201242078d191af6334c60f8d4f055711bc155440f92a6445403c80490b5e21ac8c88073081e0a74563871d10f211bc611471d9a2211bc68445af8ca20c14113829d1875161e6778cf7223a339a2bbc4790a61103e624846f188105e66228c99182633ac0bc801f011a0a44207417980ee40240bc4529875601e403183b500d20ae4033800d19c230ec6888c07191e3434326801f08ea41bc8048d19102e20548c886890cbe40fc7fd88e51992465c6848d212346347430f866f0dc21c0c36f87c71a49149e03c85271a2214a468684750aed14a6603807900c630ec0348ce1009200342c3852909ba34622c3c46308de3424298c4bd20f9149e03c806300d2149c39185310aef114c4cb4531a49611d426e8ceb05223112293c3ab00f2018c1da80690572263a0ebc03d03ad06a669283ab0b321e6469082a3191e196c1da85910b3e01a450a89150de201e415f855f20be00fc01d90510352154c2f485f30a822ec2014c0450051128613e84c3017d0c7e484923c82f305e45fe42ef89be0b0a0edc15903410766394865b0195075e31e827f043506a6631852d1a1103a6261912881430e1c11a406d85860b9a014c27711fd0036014800d1ac615dc2988d4b00da333c018802908c60c7c8f7831f0e3a31dc0368ccf001a358c014847f1aee14c46a5862f0062118c1dc85a3036606a40d785990b3e06c440b903f20ea10cc218820f216e14942d7852705fa0f1c18e8c1b049a128405180a110060bbc26f8c4d12b2076407481d70b0d07660ec81db11310c7e006831f1ac51c760068d63005211fc6bb85311a96118c100831f80962a82036c5311a9600a4231800d1ac60c7c007801d007a00dc020806d17c631dc23f8d770316224c459881f09aa01c4679804b216a0a9c626431f801a358c014831f08fe35da18fc029001a358c18f857789022f8a18fc5311a9618840148463036606bc0da8025003601240338201194231dc0c08075102e40fc21991d70a4a0c7c6c64531801a358c23c8029805214c40318c4c81e718b418680f28a6300a42988067194114c60d890de881f031c40a4221866a105a0c2c29102fe0cd4910840e814f18dc7364029844235dc01486af1a9500a60da81b3003614c460d81b5036642546678029001a358c01c804317c631dc2bb849909be3134046804b030a06e403780a7104a20622bbc03917c60ed429883a3036a06cc84a828b183608846bb81af08ee284a2a4c9a701462742298c2211aee00346b185311a96490c0198be308de265a298c03f097e44a215ac3b5074606bc0da80bb017e00f4142422184420ad48968be2856b088415a8cf3001a358c45f8d4b076a0eac26f84dd189a3624161829d08da)) (q (ReplayFast.packedGroup 6 0x732394c5e301bd0a0631f82808e47011455147058912466a378c06911b51b561fb921e8d7f17642fb468d9fd2073c04990548d0b049c0e845fd87e21f022fcc5cd14a117a62eb83ff0f9d037e20080df03d116be094875f0a89168e86184cc8b3f0f7483c45998efa0d92085c5bb0a0617ca013c08d004e042a2bdc5e5080a1f3a2a7c5890b26130e3af90a2897705441fe8360890b1b4406143b58db21de43e543b1891e140c268439b8daa186219ec50514a90cc624785a5097613b215bc4b7098a1692158c04f1dd50aae3108a4d23ad0a9681f907514cd0a0602182808537187419e4297893a176c241863521ea466c2df8519248109ee31a847b1e2601a422590a904f316fc2478a2483ff07ac0f9896c83530c341074179866a153a074c4bd0d55012600685a3076a16641d5817901d207fc02482b9053613b2024c049035203a45ed81ff066200348ee8bd708ca24540eb803b178e2efc41b857b17a507fe02481a901d22f6c5ef8471179e1c1c0bc8bbb066200340d781b503fe24545e58291145e3bd45eb8867099221ec060824905a507fe5ed8bdf08e22f3c38383310b22167c007803f00762f5c2468bbf0a8628bc0ff852d17962e7c782864b0c922fbc5f386d306a617f2074c179076a0eac82e80e904f242c413c804903522f3c198800d17be13745f386ef0c922454394803b17ae2efc235910c84f301240d48179177600345e5805317960cc45e7872909ba2f5c5f38279168e2f7a13cc62108d62342074c1a900920cc4006800f01d105e6031870509be0aac0d4804917ce2f3c19881af17b61bd448a801d007e00ec01e8bd7177e2f1c232852d0c5e08c42198179049222b481f8beb017e21b446f8499223a13e45ef85e90f2a2fca0d4c1a9052d06163178184840305bc0d041ff97a60cc41d183b1007600f45df832104f22f1a0d4c00f006601e20c2c03104f505e60ff830d10510276018862f041901260d4809d001a168c1da859907562454024807900c60ae414d8178809306a40d981b5110a0124231800d20e6061426e890c830b168c2cc817989da0124231800d013a19640824049813a012423f8996809306a40da81b3003605e404e800d23ba06a448a8201076a0eac024806305720a6c0eb81848537196431882a4830b0a6c0c28d431696009478e429b835e06d46698d4f004623640398249102e030481f901a830b06bc0da86f5030a0924060849905360c147848866853732cc67380231e561ad20c2c6c31966236467341798352080403c817905620124006809d0c620ed41d58659122a019c0318f1305723664039881709860a6c6018bfd17ee0614605429b87620eac1b081b1056e339c6458c39094e02344c0829b13bd0ade24282b7192a0e6c61844c3801a1bc440244859a4e30f41cdc4a717f10ade1d583b106da0cd40c283611882129c4ef417980922454033806302f10ac603c82010352003404e8631076a0eac1588659122a018c15c89bf24960a9634487130dbe0a9430c42b1a1ca11ec04e42ab836a06c415b806101c10a962cc83ab0762167c3b987cf0f2a1d3213dc4312062083212cc48524d9080613d84630402018c61d81a9122a3384027809d001a1afc68c85af053a219c8c18259232a301a12cc46323ba342423482591a1909ee1008063187606a448a8067191e338402781b1030209ec6038077003e023440b845d08a627ec91a897e84f708040338c8f03020eac0d48915076a018c15c8ce1009e027432c800d0c62166439191dd00ea342440b8815207e3fec8d785af1a3a346434487130dbe18643a187950f9d080692181a9801e01e401f82011a1211b4007807900760804631803d197200fc684809d001a09ec0d488371a0909ee100800f003a02740068ce104f6346483785f883531e6c85f81a884f7003c13d807884b31c9c261908e8403003c03c809d001a08045a3804f0cb200f401d803f003a0034318890d04b20a9462d807311b2205c40a8249207e3fec35a830509322e7463d42a5807e2434027801d00e6205c40a903f1ff60c14158803d001a18bc669827b8c621a2438986ab016a1ab212cc90d009e00346358cc10316426430082a5102a353c6a98ffb0d1218643a18d570ca6229c2758c408403027432c800d0d0a02740078079007a080412c803f003a0e6c2bd818b00ee205c40d903f20ea425c13d8d27158632f213dc00f00f200fc01d803d0556167c2c88543003a09ec660852d03fe335c3ca83a30b320eac2c8841f0be6337420685e9171d09ee183868d011e354c3ca827b1ab51a363178eb88b0f161c4a380ff12c1161e0818101127915ee2cf8591001e01e401f803b0a8606bc81e899b12b603fc081894106fe26421cdc09d001e01e4100803b0b321644637839b18ce1e6c64185f317590e6e0078079007a00ec62d803f18d618bc637801d013a00340ca8077102e206481f907510da1ad4106849904922e7463d86f511cd0aae6a18c6f001220dc69542598402003c03c803d007600fc00e8ce718be32cc31790490d19080604e800f08c6196403c803f001a2434082c7270195027604e8477013a0aac006846320e611b46a3409d813a0964677804f055634441008d47004a00340d781b50736003c0318105189201cc6658817102a09fc81f8ffb0182473424c8e508737) (q (ReplayFast.packedGroup 6 0x393645b8e43a042214271fc6390c2f185c355483385da20ca708c5c1039d383e32087609c0b00cc0d3435595f22bac1b78b0481e302c408c81c8813315ec1eb8c95080a17942c0835518ce23e406181af0f5203c41dd8099237a0724160909a9bfb0c1c74e4da3806e01fa6cfc019002e03823a5c5e109ba20c2078c0f105f71d2c17d426d847609b26ccc6390ec116162e181190b09229645285f89b270f141b788051b2340348734d8d8ebe3c826a7c23b1a9d352e09f8d4a8d0b055c02b81a481cf0e9c073424d8b820f74058868481c70f1c126830905fe038a2c2c0b303950a667f88585053136261e287b69b0339c43dc4d7b88ba006a690c7750efe1a8a0a7c34f029e006a3a4c6630e9120ce11d83c71065050e1eb81428f730f2c3dc46cf9a421b3a188c371062135de47d86891aa535ce2f185c30e86123c80a87be9adf18f43554a3387d228ca187c2ed061d35ae1fd90228e7f006400980ba82031d4c2d8810120b51ce639f84e10e71359e1e588509ac71d448f94d5b87ee3f826abc0330175354e30686de827304e46a548958ece2252156c0c3055a23e2159c6590c31026615980989a9f0fa435d85cd1275352e1f58767226e17e26a3c2830c7a350a10ec6370439350e01b821c9797143c5e54d379a12166c8654d338b6e040c8aa4d2f82920bea695c6570f0d092e022824a883f0b741fa841e9a4f004c00b807e9a4b1d6c30c416b9a3a05ac05e4d21889e1452131c3c104c5347600a800f0179346601988089a2b0f6c6864d1199de00dc1904d0d8236039c8e84855895e21545da47b3a07a0b0a0b6c03302da020a127c24f0f65342621b904e9a0b18e43564d0180ca0af267ec24323a533de24a8a2499e745943d94cef8642335c10d4ceba2ca0992673c63d0d5908be178875d0eb208ba3b8c7ad0ee1338636b86db0c31327664e82be848f16fc84940998132091a1cac5c307b60e525d8c5210b491efe2f187be922b1f1c1ed81af0b8639243a184e31762245266ec4ed092a3e8a5e3c75f178d039e66b80e70641335e1908641064930d62f18c34824b0f6c0928327007a0722669c3cf04c645943dc423986460eec103823904bd333e2d986970f710a661f48ff111060a6444847ef87f21fba665c7ed23b133068a0800f22b50a7e1f786bb053d32f61fb8ff4996716fc2654cab8bc6481a652c5e32001304e2ce858f0a851fbe3f78c12829f053c80f4ca191d6238264ec6db046a0ae2353c1550d4d326672f841e992b0fdc2104c8f8b2a322e055906c99071d7c848474d869e407a28fc51f0eea1d643a646918d461a4430c4c7b823e020a63bc0c30f222a3a639c2f106c131be0bb8dbc98d7178c633c58100be3fd2631c3d9024a02c40e44c5f80fe22ec01a81c898b724847f885f88f0b00cc04044bb926617e2013c52f004d0ed62f083b507361e12119c151046612ea52bc5e3069e07a4276814f14ad315e2f18581183e3fd2119c3650cca08cc03081e098a30bc43be8362989b0fe4210416b802605aa330c2bf05721984624c05b046931162318670988314ac7cb4c3d8b9a22da2d7c5190b5d30e661c816a9877445c3aa4c3985e603ac19047c1878a1ed22c2c5850f8130d61d382f30f7f0d3c7fa429985321efa618c153034130ae2ed86f0984f1d7c0918326984719743c3495387b2254c1904c1f82920d3a122c2450d21306e3a78bee982f0ea41454c138da20e62607c05700be067a086c42b095d042608680050211302e09182f312251ca60a98728980f12b47c74c038f5a09041dd4bff87b208543ae8322810f053c0434bfd840e1d3c1934bf980ae020a5fbc2150eba0c9a489c1491fc90d3e06d834e873317843c24341834e244c0d0429987320a641a04bbf81ba479a06cc0d9177d2fbe109811f064d2fae7ab8ed3066a3e721cac12507292f9e103832097c74504007913c8e5b0a2c396828297af17948004bd3a06e1a7a5e7c115024a006a5e5c437099d2f1e1ed9142978719840328232977f034c00d474d85ea1d3218fc31f22d91a4624a869097770bcc00d4a138b7e10dc5098540976f048c4b64bb1822a006a5d6c2bb17320afa5cec03f09192e3e7f48b8f039d2e660308234971f00ec05e4b4b839e3fa401d913c890b1fa424248f7917a23da5a3c3bb04821862561c03f08992a8e00c816a954310dc2654a8f8bca10143e9468d8b821a32533c501219529464399208945f00f473447c787b61f1a509c59b0995214634b885093fb048c2a349fb8e46086c01b848c92db10dc2a3422f8c321ddc117836292a70ebc1454781850e0a2c11e82e68eef1ddc3c086188d931b243668618922b0f6c7f446cf8bb613b2365c6cb0d9e18623e2c3ef0f890aae23b82aa921b19345db409b835e026a484c04f1731239e2338a2e91ab11ac46a48db88d6484a271c01109c522de1f791228b5f17042d745a3891e168a14dc649053509ee48a827a914f187c92441a98c5a06a244cc5212421225e0109266910b0f6c7df44d588ee13523e6c6350f9921e60279012846300c41184845805e467a41bc053239917f62e885fc8bf30fac2fc48298baa042a1dac5e107690ec62dd83b0904b017472146b580621ad2402c5b122c108de32c82368f9f11b48eb47c78b8237f23bcc3f7123d1dce80b90dc8e8706bc44b473387ae) (ReplayFast.packedGroup 6 0x18d43d78f9308da377c02e92168dbb1e2c31a878f0f2619fc31b867d0c6202dc58386dd163e2bec1b78b190fce444c5964b1f8cfa02dc583878f0f161e4c33f86370c6218d43c1877d16621f6c58f830916333e5c7d2846d16312c7e31a86310c6e3c6479a846d093a290236ec67d016e2c1c31a878b0a8e1d8c58f836f06ea2bec52287830efa04745948b31151217343ed86dd164340848be4b1f8cfa02dc58386350c621e4c3c58ad71f2a04d458e4ad18f161e4c33e8635016e2b445838b230ea62c7c57d836f1f2a04d62368134963f1e0c2b18b28963715b44148b92826b1e3c3c587930cfa02dc7d48de10fce12743bd882902692c663d78de31e160c3402e92171d1d2c465878f9495a31e2c3c9867d0c6a02dc5688b22961f3e5c3d78f9295af3e847ca846508da12b47cd8de1104a38a2568c753160e2c742158f950ac60dbc594878315f52ace5d7842b17652abe2b087d915012a163bd8baa95032e943bd8ba09483373c3d78dcc947b1df45bf4a2987ae384247ec59b0b1a1502425cb530d3a2ea2212cc95084a0f5417144f193fe13c4504484991fa3f8a099c133242d1c3e27b89f68e1700247e983091f39183e8e786f0867714ac19d44b19452202205bc6350c6219f431b867f0c1e1e4c3c586570f1e19a425888290cd21e3c32b878b0f26183c33f86370cfa18c431a84b10e1628f44cf80b70ada265a05bc40914761a644cf884907aa32642d582c505b2290404f80b7133616fc2a3854101ee164c2cd8519196613bc38788318ace265a387ca8515b20f440e0884b101e1c3c35b86bb10622caa520c7170b7e266a424cacb159e159c2df8e6115a11c2e334878f0cae1e2c3c9860f0cfe18dc33e86310c6a12c4589870b165910d681884348e1715b42b38b23221e2ca2258c4b10e1621245898b23165a15cc2b38a4516521ccc36a8a3f951207bc559484990921a5c2048a3b147b1f8c4cf4a3b9fc63e9479a8fc1061200c4047885d0aaa425c76f888f83060dea424c70b16162c6c58b85730ace28f458c87330daa2a040f78aae8e171c2c3a9884914822b92424c88f0d2e212458887e311fb14ac7e04849885628fc2b68563165e1dec593470b8e162124447cb130ada2cb2424c6971fc63ef43f1842b16211c2e585856d163512c651d9113132e447c2588ae5163a2c5c3a9870b0d322b341ea8b9523b62b5c1fc8b1f0dbe1f5c35d8fe68e173f8c3eb8563163e1dec58c44b1a23e453c277911312620b142d98b0f07f212c48da877b08421adc1de83d5111e2c8c5738a83159e1a5c051870b11fa212481a8923038209841868cce911f158c5748b29150a2b4434b888e961f447c590842b161e2cc457786970ea63ef2590cb23164a2b9c34b87d71f4a3cd41848fe2961f10ac4d08a3f8d2e1f5c7e04a3b947e2c4c585869722262c3451d8b0f0ef62c543eb8fc11f4a3cd41978fe29477159451d4a4187a642642104a3fa22626645208b23147e1a5c2b58b210ef62c943eb81931f49290621585710ac6291452086970ef6441c7e05123948a2c8c2b585b90a821464594511fa1324762889c5b9222544562dd91bb0be5444e2a085930bed443e2df8e608f670e841ce867f09be1ecc16187830de1442e1f9838508391dce1df82cd0d321dca872c5b91fe5437e008800f00fa2a1a345c1e50d561eb4345413985da04e286ec50721a93c86178837f1e41431e166841299fb178c800896298a341347834bbb87023142271c1af09c5244e0898912835300b40d4424581ae33f2063c6d70489014602880c692770fac49d4b8387b62f3c5dd832894b7431c5c1856f14b5431e2b9856d14bd309e1e787b485e70e34613411182220bca2e5c5c90b96262a861cbb5135542ee2cb85a109d942d603384608173005400780b8a147199c30c5085807e1122561c4c915851a46842866c848318641208690a1431834230509f8eba186284dc1fd128142661d3839d0645425602788d2a127192c15540198032004c05e50879e0e3924556508187a6447a83cce99037238c2835c475214107fe2f381fea09341244cb505d979e3fa2808c4f1202141462aa87a2a09f18f435950498ae615b44a85037831e28ea80dc94b0ade27b2179c52105e5404e33386a0a02325a40fd89ea971b18d4225434587d642ec1a24a6194c2297c2b48b8c94c315bc2b08a60a01b26dc4e482c713e907fe0ff893f03f225620ffc1ff03de24f2804c98b03e6255a523ca470ade2c92803c94103e625ca802c1810c01393e34e823b19a50bce1798e4e91ef23dc27e40e18022003c0704fe193d207ec4b34fbf932a3e8e0fd895a968f0f645a34c07980e3e625a2c63b08892b0e31d8ac2856b12b45a24079856a01e2429c19d0336214a792c05d006e020a78ec11f02220d3a789d23b12ca07e44a54f0988c21854291406180be01846394f07a43a07ec0fa89589e0b270416389ae9dd7135c5124eb99cbe265274ecbbb077539c64ca81f512e52ab67388aac9cef162c07a4e7183e607f44be4aad927e07d44a54aab955a0b1c5554e6986e6264a72fce5f131d2a8e00a8aa29cbf0b1c4c64133802e003c0994d258eae3492670c4ed0b4a146c6704871a35a21c445b4e518fae22da558c3cb1c850866391821922d2133a543d053034d290e5438ab103d6290a04cc0990285)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae3c7879302163e7405b878b1f523e5c3158a850e02129421688ad115e23ac483812b0d3e18243aa82fd0442087478542218f1e1e2c3c98a851f2e02dc118812b8492094c29e8f0a821702dc3c9878b0f1e3ea47cb862b013a195c24586830e4e1c6c7d28fa702162094715410b895a00ac81c88aa816f1e4c3c78f97013a195c231846d08ca378c7ce849d0f0613747d384df1cb239b47b782950d06209462487270a0a38ac15e8fa5095a270204ec22100f604ac08580b70c6a18c431b867f0f261e2c32b878f0aaa127404e87830ef631241118465001200c41a184f717d63b4c7e98183082d13de44187af1da20cd47aa434382561e3c3c986310c6a02dc08582210cfe155404e807b093a1e0c3bd86571892088c232878b1f361ebc7ce422384460d0c27b83351f1e1bf47cb44f791063ecc27b84f315f2445457a43439e9e1bf47a442239d9a1bf4764422180f6042c05b86350c6219fc3c98657044608847c98555093a3b2c3c1877b18921c2c441422182561194111807b021602dc318867f0f26195c2aa849d0f061dec6248883013a3e647a983351d9d027604e807b016e19f41104223813a01ec09580b70c6a18c433e878f1f8211947e8822185ce0d0c174409d8c6a18c431b87930f161e3c111888b20ea02741108fa51e6a3f043d98fe28443027432b807b0f2619fc3188635016e042c24e878318921dec2aa8883108e02dc085807b0f1e1e2c3c9867f0c6e18c40958223111641d424e87830ef6220c04e865718921554232884904421bcc36e8f9909ba3e7a36ec3351dde1ecc7ae409d8cae01ec3c7878b0f26186c33f86370c6218d405b810b0256088c4459075093a1e0c624877b0aaa027437e88fc813b027436e8f18813b119404e46dd9f2e3f0c7bd830904a6082a111c07b0256042c05b86350c6218dc33f861b0f261e2c32b878f0aaa12743c1877b18921b9423282231216203436e46e58aaa1bfc44186e5108f3e4c765870b866a3d3237fcf971f863c6476688631e9d1b9637e86e50dfe3dc426e8f768447195c03d849d0f0631243bd867f0aaa04ac08580b70c6218dc30d87930f161e3c232822310ae1b764248847013a220c37286ff0dba0cd4447409d813a002478084dd0dd23cda04ec031013a20fc10782531c42209438548478256119432b807b093a1e0c624867f0aaa042c31a86310c6e186c3c9878b0f1e08844238f3514760b3404e48478aaa1bcc423882509ba38e475d8f30909323244248ec51db61ecc75b48c99dc63b1c3d98ebc90931bfc46442238256119432b807b093a1e0c624877b0cfe155408580b70c621e4c3c5878f1ff6212411188fd8dca1bfc36e8883111e0cd4464c7af1d81223e7a184dd1e79220e57887df15f9088e32b807b093a1e0c624867f0aaa042c05b86310c6e1e4c3c5878f04463d1476186dd1e023e34431c183066a0c241bb42238aaa1ba443182231dc2137476948639eae13747b142238aaa0154111833517d613747d3422395e20b2c1114849a46e3fec09584650cae01ec24e8783189219fc2aa810b0c6a18c431b861b0f261e2c3c7822110c63e9479a88491ec23f8c76f83090eaa181c75a42218dba3be47c48ebf1e8200c40c1822090c7195c03d849d0f06312433f8555021618c431b87930f161bcc423882509ba137c7ad8ed91c72397402a808d2249211e0048f991f9a3b3c184840d111d1ece018808e80f704ac08580b70c6a18c431b867f0c361e4c3c5878f00f510d688b820e80f710d403d8ddf1bfe1f5c3f28b090efa1554578903d1b860cd46e8407b88da2c447e08f111f7a06543f28023163e01ea21ac43508da2c440ca87b31f863c642aa80231d9a105c1968335207a3d3a3d9c6970f6510d634c8697148210d43d9c7e30fca2bfc4148b04886b38046f5852b013a00c421a46dd9ede3dac36e86e509ba3db236ecf6f1ed61bf47b34551861a3a2224fc17d1b7d0d0e11e86310c6e209426e87b3051504d60188210825719fc4cb41299266248c599410b8cfa19fc589810b0dba1e2c3c986370cfa18d405b9099160e04ac594878315f604a490d8a89243e43ca095c5630ace2cb489182f3164504a61b98a4482171b743c7878b0f2619fc31b867d0c6218d405b8b11021604d4236812917220bcc09588fd15a21ebc8c38dde82532c442158b1b1715042e3c7878b0f2618c431a867f0c6e19f405b8b110dba1d8c5c28129173e2a1455787db17462a045d28a3d0aca29a490d8aa507c22a143ed8ba50bae145c2d883c5064e03dc2958fa10686042c5cd434383561a7424f84ad169207045ff884705d6220c4318551068504d63c7878b0f2618d44648135150b31047d441358f161e4c31886370cfa18d4464856302521b7419387db16323e5456b8135150a2aca464c6dd0f161e4c31b83270f1e19f431a863102522c3c08f88c916323e5456b8135175123267cb846d1192378a587cb230ae22912094c6350dba04ac3c587930c6e0c9c09482f30cfe19f45878f95164a11b48c38de0961f18d436e812b0f161e4c31b832702520bcc3c786310cfe19f45878b2716322c92593cad1164b29a40fb8aa495a311b48c38de28dbb19f4576867f0cfa2c4c36e8ad0963f2c3c1848f190f5e3c4247ec8fd15ae3e545c5846d0b7e32cc6f0882509a52c663c986310cfe) (ReplayFast.packedGroup 6 0x2bfc34e82d6910700ac4414ad1894a129c63c81d717f52ace320911b0632304c3b04aaf832e368a552cb0d0ea62b8a542c037062e067469381309503237c14d4a6986c6438a529ccf10ec60eb41d98d3106c60cdc57d4a4597ca208c5e8408b8082022a521cc792236363a520c7ad0f561862466c191119928f62d0858f099a075c265490383fe290a476c57720f9182e19a840b15e103e623180f91e4a182a312c29315b503e651e8a3b08c61eb42d083b90b2e163c23b8d490c86092c83e835f0e9233c46c186e9005215dc6bc80f90c4a240c6bf46e99476190c1af8cf10dd21c8a2bbc5a10b1e00a406584d081f311dc51d8a3d1a921bf432f8d7d0b2e163c3d685a10772190c3a48d8306be33c4323846301f2092c2bb8d790d0e240c4768d7e92070bf488d831918ea34c40c588cc91db149417e87410eaa235c48148478d0e1b8c34f460b947a28ec2318be117b2092c07c860b0c3e1d7c5f6460b947a2f64321835f179a1bf432f8be90b2e163c3d685a107721d245f8864704960bf4231804514762f842388bdd0aee211c5f288ed11d61a1c84b860b0e822fb488d90c517aa2f0419b818d06ed211e37e865f17d241f424c87230492190c51d8be1076e0e942bb809105122f944239202920f2fa45e683b7075a0aec4838bd0947b11ac51d846308da3c945f04a3b8c6e0aca483c29315a50d7668f867306ba237a47ec6e309ba346a44bc6f90cde237c472903f232223dc6368897192d23de0128e4086bf1eb43d590a282b734a46a4864b1ab219cc472919102b6325c2ae835e91eb1eb467386ab04fe12645dc802b081d1e1e3d691b70ce61b843328787217235a40748d8a8f0f1eb468b80e91a1d199638386ed1a350d7e3d587a90cca0d7c3c346ff88de1eb42d083b90b2e163c37f8cff0e9218f43208cf519f61bec464c0cf0f9d231646f86728dff11bc31080250f56192c92481bd11be318481f83170dfe46bc2928e0f19f51ffe23a86fd0cbe33e43ff90b8915f11c45ee41478dfa051c30f88af1a3e11d48f546ff8c4211bc8ef4147828e11d433787070dfd051e687865f028e35a2459cd0f1dea0c146b484eb188d22be30e861f1b1e15dc6b648ab8c421eac18c86410ec2149421988a9a04e02922ffc66f098f131c2ff4487809e137426f8d7d18961944182886b090e464485746e984921bf40278d130cbe35f44548c1904fe35e437486c291531bf432f8d7d0492013c68983b7074a027c14486c30aee1bd46b042b38f5a1eac159488f807a09d489e48238e5e208a445c01f00422fea431ccf50006013c23b88d290031bf432187ad0b420ee42cb858f0e92197c4008da10dc6000a400c6fd0cbe218c6c58cf90c3a013c23b880090c7190c21486e30dda218c6b291e51e5221ac60e9191003e11dc4844883895a10c2431cced19d215dc67a4849809e2002411c7ad10451c2e32f86fd0e15211e3d686e10dc62f94411c27719cd1f3626e8be88f6711bc7ef476d8c3a2cd2393c46b08e2351238ccf0711e91c2e26e8d448dff1bb432f8d1a8dfb1eb43d586430c311bce312852b094a10b2372c67321721c1c6c5871d1ad102563d687ab012a1864323865f1dce42e46a846dd9b1644746a640958c7a190404a864d19ea33ec37d8cc4812b02549068d8e8c5734d41998d2c8c03014c14882948aeb18fc87245598fc245f220fc7f50716107a27bc6990d3a2822264c3d7039112e6295862b0ea90d0e32a87190d050a56326910484f70f5416f84228463101466542238bb20fdc2c04221891e4222108c02d0c5a08420d1ce71133d042e02c8035244502de0d18940815314bc57340a7803e1802035c09d0f261e2c3c78d411a7e02dc03580a9014e195c23186831a8211cc7ce8f290f9a1c6c2aa827b1c563dbc7d38ec71e8e007c80240a988c63ea4021804500723a3c1938f0b1bc6062c18685550346251a035c78f0f26350405b8d3f00d6029e14b8de280d71e3c3c98d41016e1e2c035810b1d8e060423d822104f63d1c3b68499009a027432b82231f3a3ca438e84df1c563e9472c801f011a01c440b88230152096c12b8f0b014e3dba111c78f0cae1e2c3c9809d016e042c23d806b1d8e0604110876d09de088c24c844b1a7e350411884c909723e948af855908c2018c2738e591f4e19443738687053a23dc3604231816e027423d878f0f161e4c035810b1d8e0604110844b0cae1db411185370b7e013469f8d411c56295400f82b700e2156440a8461246e018c2738e591e463e9a111c06b1d8e06040d1894c84433ea40218045064e068c7478f0b061a294a085c0b708f61552065c2750e4502de3c787931f2e1e2c7d480cb1bc61f3c459881f004a02dc0858ec703020134038410b8f1e1e4c7cb878b1f52032c6f187cf1166207c01280b723c217fc7a340cb816e1e3c3c58793150a3e5c7d4809d0cae032c7b7810b1cea3e72085c10b0257153424e410b821617ac2ba410b8c56231481f842d235e129425380311f4a38ac0eb8f0a81971e4c3c7810b1f3a17ac3c7878b0f262a147d48f970c5602dc0858f9d019638ac2538eab0859032e3c7879302163e7405b878b1f2e00cc0958fa51f52075c7858031235e22cc40688a91ff6195c1108f4701963e9c1828055093a157446440cb8e26120c0654221a3c23b1c2f5817d0675)) (q (ReplayFast.packedGroup 6 0xe941d6858f043601fc15f8c43142a1804674407f812644ac03f801b021e3fa210dc2c50d260edc1d28289182212ac12b8b4e842b0814324803d0dce1a1c2778a3d01f2086c320821505560a6c46e88e111de21b419d8c43111e304425584fc86771b04147829d142a33a2155c0f9007a13bc51e821b0c8208541028649055603e401e833b0b3a163c2a084a50c3a00dc37384ef147a0ecc474903f240633244498249184a31fc10b8af5150a221405f433b8ea21bca168d03f0555085637386b70d2613bc2c7859d1a161cec68f84a50429086e1028037007a1b9c35b869309de28f407c87ad0f56186410d82d104ea342c39d84a508a22e6a168c0370436092430e803d01f20b4460884ab0536328442342d1806e086c12486490c3a00f407c84a5108e23a4155c8df0935081601b803d0dce1a1c34980f91a92189c25282051a260aac10d8a2f04922c4460c42ab8c8235fc01e8d49094a1b9c35b869309de28f42c7859d0a8214ac5d487370a561fcc112c5eb174d08166a486b7007a13bc51e858f0b3a0b1439d82050c8235fc10ac5410a562ea2102c0f9007a13bc51e8b9b058a1adc1d6835f13f633c4811829316c100f601e82ab040a28ec2564205844a0aac51d8d49007a085407c82050f9235fc6a4858f0f5216742a0852b161a1ebc6c3873508362c8c3fd86970a1a2c5a102c0250c4e28ec07c8d3105a233c40278909040a205c6bf903f0c82446c4418845145e382a168ca3b1a6203e450a835f054e19046258d7f00960812112ca3b055600f407c83b7075a0894689848719e10aae34a82ab0e163542155c695007a0aac16887cc8557009434a803d042a03e43d4835d0f9213746cd82ab0dc21bdc37d8da51a36106c3fd81910bce0cea155c84919f219341554849a07a0d4c8498da0852b013c14a435d8d2a00f410a861d01f21eb43d5858f0b3a0d7426e8d3910921864320854101f234e40ca80250f561eb430e88490c3219046cd833b0bce14ac3d488a90dc21bdc6d2840f0c9a1a6467c87fb159e0b6450a48498cce198c67c88491b4122a607c87ad0f5622a4320911b0c3231f4323910c915323246cd435d8d2a00f410a80f90f5a1eac45486470c3219041ae86fb118a40fc4558672918b03e4462435d804a23f41ae48a9842a187407c88a9207e237c33786fb11f922a610a861d01f222a437d866f115723948c880f90f9e47b441148a98f5a1eac68d865f0f9e18643208d1e904734a469d8893223631a23e4c7ab15651dbe3a091f28ea340fc54046ff862e1f2236ec28f052628545e6469581f200f410a86e3134214244cb452788162c0210ac0f90f5a1eac51d82151a9235e40eb863d104630641af86191a2600ac67886470cbe35f414984a3095b0b445f044a3809e128a10ac4dd042a208c6a68d8b0c920b445f280251a9a03e42078d8f223606f463c440fa35e409c86842d189023c9210ac4ad042a0b4468b840f204e149a168c0f90f5a0b446c58ce7105a143c4cb42d181f21924377911d11be40fc29382d1004a00ac5f2882518390b4629380f905a2086c32091af1b1d0b4601b82d08a4f03e447f882d003a149a256c0f9076e0eb46a68d511a1618f41af8ce905760a4c4678ad5009e12045ec421581f2085420786dd0c7a0d7c04a440f8c4203e48208d1a842b28ec07c87ad0b420ee42cb858f11be40fc10a8d1703ae18f4604835f0e9200ac671840f09322bfc395879d11561e9210ac8dd1ff608546c5863d06be33e477a84df18a5085646f903f0c4203e432486ef042a2c4c24082d10c7a2bfc47a8499004a10c2168cbe511260aac52142158dde19243d683b70b421eac1dc83a50b2e163c10a86630e921a8c32082891b1e20941558be4842b1bbc470887b11ba3fec12483b7075a1ea415482bb042a33fc00182930e562b7416887db1b550aa61db83ad044b417c50a4215876e0e941d682bb042a1cac1448cf5104a0a4c1588be4842b28ec07c87a9042a340c3de8b1509021e9437f8bcc842b1ea414982b115ba2b543de848117e900f607c87ad076e16843d583b90b2e0eb42c787a9147a351451d8d61007a08546b2863d0d562be4351835f0e92343c323865f19da0aec6b88d690526447456e8ad511ba11547fd8ad90ece089210ac03d1a8a28ec6b0862101f21eb42d083b90b2e163c34984ad1ada0aa46b486870dc6192414d88df11ba40fc4418c1504ea1cec46b87410ea235c457682150e910aa651d8d61007a351431080f90f5a1ea432f86950dc21bec36f8d0f04ea0aa460a8ced1152220a34ac03d0f561eb432f8619042a28ec6b084ad0492351431080f90ce6237c81f8883182a09d468786950c9a33b450a828f1d5d1a566b68d45207e3584310858f0b3a1504295842d15ce1a546b146078cd623748f885530edd12b651d8d611a8a1eb43d58641223618646388647037900f66a28a3b1ac2188451e80f9007a30544168d65095a220c81f88df0c0e35b4320835f159a33b434c890c8c0f1d3c303482d8f5a413a01ec03d043619040eb8d65147a181e6b68d450b1e16742a0852b162e1a74567431f8c4245b418f903f0c0e20b2588cbd311052c3e13a8af5042e402c05f4aff8f5a35ba57cc7ad0c7a09dc3594ad79a160e941d68ad71a5119de33b861895eb09d48b54ae38a562c3256bc41d0816) (ReplayFast.packedGroup 6 0x1bf407c8be5005228ec32f8bd117c219945f486dd1d5d00ae00586fd0c861eb42d083b90b2e0eb42c783b302b600ac5ea835f0e92197c5e6836317e20cdc483402b80161bf4333815b00161ba40ad802f040a075c334802f00161bf432387230492190c02280f90f5a16841dc8597075a163c1d987490cbe0d8c332807f042a341c69c802b19c9085610a8ce30dca2384472887b23220b5c7348076842b013c4698d230d863682102c00b0e46092437e8d171a6a33d432f8801009e1b0c6c5415b805e002c32187ad0b420ee42cb858f00522f9469a8a3b06be1d246bc880110c500f62bb803d22010256334800b0c8603e4010807f03ae000c63c88d3011634d203fc00b0c8603e400f888b01160252017c4ef00161bf43218693005e01fc51d80a917c21be45e883b7075a0d7c32f8bcd0e762fa415d8624819f021c07a40a9801611f4792407f9476002c27785772202092c32187ad0b420ee42cb858f015100be34984ef00161bf412586430f5a16841dc85970b1e00bc03f88ed0aee19e488080a9807a1d248564095983230146149095181901fe277800b0dfa28ec32f873a805f002c03f86e909de002c12582fd0dfa15dc880803d012a1b9c054865f005d02a632a86570cb6368469c88cd19f1025600584ef0aee440401e807f0c8628ec3d685a10772165c2c7835f0e92294c6c1407f8df201fc07c8b1280ff002c22886fc807b002c32180450b1e1674213402f8df21b9c6be400b807a13bc04a8a1500d20d7404a835f0c3600bc51d800b007a03e403f8d491a26009425284310e022df203fc02f001600f407c86f900fe00f401786f9012a0d7c30d8a3b001613bc51e80f90152056c216866e815300f40058d0b005e1be404a835f0c362854147903d01f246ac1a98d590c963abc44b82490dfd02560178a3b001600f407c80a9019e1be430e80951a1633a4300804f188623442758d50812b00f401780f9001628ec05480cf0df223dc81f88df121a025467140a9805e28ec005803d01f202a4067cd4919e2009431384a5009e3cac21840a9805e002c01e84ef147a03e43d687a90df218740548ce9121a0a5446e828f1ff6086c2558c11145e223c30686411886355443c8d510dbe1c843d78d5c815303e4005802f007a1be403fc0cf11ed00be51d800b01f21eb43d5802f1a9a35e4012807f1b16197c30c86411b1e02a467a864d009e40ea068c64d0e0e17fa054c02f0f561eb403f8d8b0cbe18643208d8f0016353401280f901a2313c0258073102e40fc3e7407f805e28ec6bc803d09de1adc3768f39005e00f403f8cf5142a1adc27782a680ff00bc01e821b1a9a129c60e8a3b1af21884005802509de28f407c804f20de2344627888f1a2d00be10d8a3b001600f42778a3d01f21eac0eb863d15f22bfc41686a306be197c01784a7183230846048c050c42200a017c63d06be00f42778a3d15f228ec00580f91a92121c685852919d100ae14984a2801728ec01e84ef147a02a4102800b17ca2f640eb8aff09362ee437086490ff9002e01e84ef147a03e43d687ab074a163c01b805d044a121c10a849b1b16197c30c86411b1e14ac0058c1d00fe313c015802f1a2e239c67a8a15051e09d410b82491d5d09d668b80f905fa0c7c63c83171a6a4204293402f844a121c24d800b183a00ac3d587ad1b16197c30c86411b1e188402e8037007a13bc51e80f912022bd413a8cf5042e02fc01782fd02360c7c568402b806e00f42778a3d0b1e1c1c5878d1680170894243849b0f561eb46c5865f0c3219046c7852b042a188402e803d09de28f407c87a90056129c664903f11be0cec37087070dbe345c275828f1202313c67a805300150cee07c866b0c9a0cec67a449b807a13bc51e87ad0f56075c31e8aff0c321b84323865f0ffa3082243c7ad0f5635346a8863d0557197c30c4225807a13bc51e80f90dda08946a6863d15f220b41af8d0b049233a41498eae844b03e4324803d0dda28c210ac58f0b3a304c88d8540840b02a401e84ef147a1eb41db87ab075a35e46a481d70c7a2be460c835f0c32344c2538cf10cbe35f415d8293138102a601e84ef147a1eb43d5858f0b3a081410a80a91a9235f4252865f0c3219046bf85410a5613bc2cb858f0bea0892054c2ab1aa21eac3d6865f0c3219046aa803d0df2187402e80f90b1e16742a0848719d2193433588e320ca126c69491bf192e2abc69483a5076631b466b830b0151126e01e80f9150a31b42f5852f030e15fa243c7ab0f5a197c30c86411aaa00f437c861d00ba03e481e9045065a121c8d590bf192e356432587410c0d121e01e86f909de28f407c8673085b238443d8ad686bb2404153c2a721750cee50a86d317510b4616886f2855700f4252821b807a13bc51e85970b1e17d42f58a06805f1eac3d6865f0c32190401e84ef147a1934017836d22922c72017c7ab0f5a197c30c8641007a03e40178a4d21b500be07c802f149a03e421685250a5631fc5428822842b00f42778a3d01f22f64252848d1615081601e80f9040a2f845ec8649042a2f4410d8bb905a2332210dc03d0d6e13bc51e888f2175085601e820517b2129437386b70d2613bc51e82c50e762c72102c03d0dce1adc34984ef147a03e401b8205042a0b1439d821b094a2c7210dc2c50c3a017437386b7076e))) (q (q (ReplayFast.packedGroup 6 0x2c15a914705050b463d687a90cbe1b7a15ac72715950a9612b82a51a921c9c0058cc31a9a094c1db82c5074a0a1456542a58b1e168426582c504ae00a400582a50c4e0d3432282b508721bec1688009093600c492342d18872002c233831b05a2336221cc00b076e0b141d282850f5a1eac6668d6104a612943808b4f05561cea15ac7ad0f560ad21a6c79700510c6e37d86270062094c72342a59aca35e423387971af2002c3d687ab0c8a363c15282b58c8e1862152c00b19a200c420742578f3600a20f4c2571801079e37881d1a356157a09ac7410c5a12e4485867d101a2dcc34c813480eb18fc1af402980ea36ac2cb83ad076616740f38d5d005232c42af85530de2340c1b5833f16f611ac2368d87093a2fd2014c1e71aba0744014846d03be2fd2014c0751b56079c0148d870cb21eb43d586191aba163c2ce86331b52150457140298016337c6ae862f006207443d5864b08d6103c0de90d11b52321446f831b01d6066481f82a5005200ec2928d990569079e03a81e90cce19646c3843900ce0d3403a81e90cce196421c8d03098e079c5fa434d83a211dc5fa8039069910e66d58d871a0632c42a9833f121e181c3ce41e980ea36ac0058cdf0b2e16740f48d870c4610e492488dd1ff61814658855f232e1bc4681460580ea07a421c81d103ce2fd4263882b1a05131e0058cdf1b56361c31192490046131a0f3c1e703a110e603a8dab03d2361c32581d10b2e167423b847117ea35d402e84dd0666137c2308da51b2e31542af876d235623746818ffb053a014c11341e98f5a1eac0f4407583a20db403a806b1b0d01d62aa8cb103a201d45fa91031a06193402a899708e211ac6ba8d5d09ba0ccc26f8da51b2e315434386e3053a48c203ac1d10aaa32c40c0800b19be008c23b804d00ea46444728623014a47a468141d18016337c6a081d117ea18146c38623087215546588477009a05e43078d02887310e43028dab0f3e361c6a0800b19be07445fa8d0323ca1664432846f20ea35748698607819a321221cc4392079181630287a10c660aca302c7ad0f56195c04e86188873181421c86f1075a0ecc36285550f49181621c835f1a82002c66f81d117ea008c31986351b523574047885f20f61f3a21cc3ad07660d8c2aa836083d318d430c41d18c0a340c6a08597075a0ecc0e8805700b23154658836103d210e20e8cd410016337c1d2858f076644b40e880828c0b35040058cdf074a163c1d98d19101207466168035190a0c840e88307037229ea2ffc059244516661d683b30ec629a215acd5d1b2e002c66f83b70b420e942c78c2d0516134c12d82b48aef03bc80a839d1fd115661e880a3125d14ee128868e80f7195c03d86828a63004c8bf44f187e613c2294c37d214d149e2e488b68a1b0fdc13d44fd8fb22ed2278c37d082912be1eb8202895b1a6c3e2449b801600241298d0e890f0edc24340958fea0252244c62100623c0a243c00b050911461eb841c88670fe4219443589e213d438744338fda46ca216c7e70f81109e20282c0883f0f3c34c86bb127110363af89fc86f71e642a3435d880a487a1a9c8510d2e24a444684ae86970bc41ff8598868f0f14884433b8796405c402431f87ee472a18cc92310090c5e1ff8bba85af17242ac429b8b76140c86a429589c217ea144c2d9203109d63b087a6844b0fdc4f7421b8bb2085e2de85f6842b16247f442058c921db20ebc3d52269056e2ea85a4828f0f4c20f410980662e7207cc34b068d032e38088370c0a1a7a054c62d006210d425c409587ae46c203fc3cf0d3216ac3db40738a8640942a24045891218d445a402f897a18e4222853b0a6a1cac34585ef0a2900ae3448d530d5500a601884328017002c321824b0dfa0bf4015802f008a34b401485250cce1eb42d083b90b2e163c67690f50e922f744668d70805300bc015802914763582014c02f0056002c37e80290cbe35a2014c02b005e01146968073223631c40c6866900161bf4323824b05fa190c39180f90f521adc0148d0f0f0e238c84b906506f615fc204840d0bce35d43fd875f0d524402014c02b005e01146968073223631c40c6800b04960bf407c80cb005230546b2829b11be20e40dc810880e700bc015800b0dfa191c07c8d6d241a00ac017800b0dfa092c17e8d6d0c3e237c48287550e82198c6b84045805600bc005824b0dfa190c391858f0b3a0c640458d6d0a8a31c4880852f0aee343c51d8d610cbe35a437786a9071a061c537402f8016092c0178643008a320a017c00b005e190c045858f0b3a15140229090805f002c017803d808a190c848402f801611e4005824b074a0ecc19281230dfa190c39180f9076e14c40488289011228ec01e807f215a002c3918531076e0e9432180910512022416280f9206e00bc39a800b0dfa19743918531076e0e94321809105120b1407c8a4500e62fa203fc3a507660c940918089007a34d485687a70cba1cd469c80738dc62c4a01ec3a507660c940918d31206e2f82017cbf5148a1ebc5f6402b815200bc005807f005628ec37480291af100ae01584ef001600f4005864306be01fc03987ff19c501ce00586fd0cbe1994125807f0c860d7c2cb858f0f5a16841dc874900560c6401784ef0c8e03e4027809500e64644472814680ff002c01787230492) (ReplayFast.packedGroup 6 0x34646788363066e2da2037c597132e00740188d610016333469883a50b1e0ecc0368d490bea06842f580cd064635fc18489d480db11946b0403180160e941d9805d00da00c463d832080db01740058ccd1a620c1c90b8c7480630e942c7859d244a065c63a8fe9006235242a1852d13a500c663a800b199a0edc1d28039066607946bc84bf18320a2c0dc825b15190076018801d04ae00a40378be109be1374074841b0e6a077c07d806c81d3007412b8031005201bc5f084df189613746be82a919e2209468986511d663062037c00b199a008c0748d1308361cd43cb87911afe360c0c8862d09ba35f4327814119e2013c0378817102a41d47fd820d0636089a0a0c5970b3a079a036c3b7075a01b2074c2c5055233c43cb87911afe360c3a0865309ba002c666862d19e2013c16283b7075a0aec6be8293060a2b54432846d20ea47cc6a488210d0e030660c90731af100768ff80e9003a00c4014899709ba002c3cb879105a2068c41281e9028230a467f80c119b5050626e81e905a2002c325866d11be061483a8141196907a637786fb1b1611ac1998d50830b192c02e82d109ba237c46e90751ff63bd48cb82b1030a07a41699111041a3084000830485a7002c66a8cd90d0e1dba158c00b06660ac475d84df186d0ac62358c1083d3002c6518cd1033644443c28c1c83470b4416283b7075a0aec5e68bf117d22fb432686ef0dba1d043368adb11be47cc395868717c905068888c0481d3007401882c5055100760188029003a03a46718791076e165c1d6859d0de2157c82f835102d103a60d187a90c9a03a45e887970f22347c691874108ee2c5433888df11ba47cc7fd84dd05621af468d40e983d2265c326846b1a16017426e80390666346c68b876d11be41d441f8c09097e1e140ce81e4803b00a401881e90346106c39a87970f220b4c326899708ee03a404481710336067417382e9051e09241a6886510d241d4195820d00020074002802d17f2320462c8c2f03aa0cfc0a0434d844e015402984df186503a632680290e6a1eb45f68bf10e8211ac5ec84dd17d20d3483a88df0eda2f9431d80e8869b19340d48bc100861c745f286871fda1db218dc28f21390b4e0148791132e165c2ce846b08ee079c6749069179907a64cb800b08d611dc66190691791068e3cb82d08063265c12b80311ac211942398d4920d22f82018c029006207a420d8597075a0ad439382d3007213a42c081a285a7165c2c785f485a3002c311861f19b10ad623b88ae854f11c44cb42a5854e28520f4c4711a1d0306888864d248900c6060805d0062469406041e58b1e167487540fb8b2e1674881855f0de103462388cec818300c412b80290016034406081d101f633341298d7883a3002c5e4825317c903ee162802904ae00c406880c10636032e24d8d648183034400580c1019600246b28bdd0c46008c37d90b720ea237c336864b03a1032e06082c50102034438380cb09d61cec2388b4881970304162808103d2032c5de82c5076e0eb415c87091799032e50a8707051e11c475740c181f603440058ccd1ac235e45f087010c52008c106885710b63fec475887b05a60a3c0608499240635f42758c4b01960792060c03f058a02041d28447054a312c03180930d1a0302152c28f0522079650a8cf081f7034416280810b42163c268818501f635846bc925d183103ee06882c50102079407d41e988ea26b20f2c18508e226b20c2c00b030a07a4668418584a6094460e40fb858a002c0048d6517ba305437d91110a76215c1478ffb01f6285467640fb809e22ca068c2c50102002c3d687ab0c7641cc35686b30dc21c5480980fb01a2002460a8d6919da0a4c29d40d1858a0edc1d682bb01a2002c5e68cb519f241ac60240d1801619340c280d11792335460084750526007c25140d18c4609440688bb8830b2b2c563847505262fa207dc00b199a2f8460c8d7d19e2094487f408180160edc1d2828320e6121a018c25700161eac1528081199a35846a480fb049200c45f0846911b2012c0278c4b19e213ac3338d7d0d461bd44ff4031876e0b141d2800b05060924666862f0062083442f907b030a067463a846510890616019918681f7095c0408d491ac2119412b80811a92002c6668d61054a00a43d681e51afa061435984990d6a22b443680fa830b095c2c7859d0c7206120f2c7ad0b1e167438a88fb1a0a06160f28ae31afd020615282c50052002c3d682b50012351401880811ad2192437781850e4e122424c86b30c72103c6b64185801600246a28031049242dc83a88df0e4e4472040cd45001600243d6871501022f74237818504921ac468284991ada1ad481f88df114e07463c88d70830b11bc38a800b001200c43d68185216e126442f86ab20f618e43e78d6c8103020400583b70b420e942c781d0856b0d3415a41d1899a21da040c05d076e165c1d6859d05a2020415c86f122060742040c03307661674049885301010d3623385970b1e17d4511403b80760b5215ac7070016330c31182b504920944608834d19d210e45ec80d188ea008c068443999d2002c6618623074a163c01987270c02310c02b808122b606747f4434d8016330c15a825118220c6c68c8bd8863711d44cb42b58016330c38382b517b211d40118eb1216d0ad61db82c5074a)) (q (ReplayFast.packedGroup 6 0xe40f2899708e231c419984dd097e31e463e828b17f61b8c12d8b3e814b19343d5858f0b3a31b42a1846b11b640ac3b08b7f0c721a5c63c4085866e1e2464040558c9a188c869818d060e06f442e9075212e237c1bb80a5066e11c43c48d711ab20ccc26e80030eda3682003c001000e3394646818300aa318406686af19d10156869830710ba425c1bb87890109001e1d683b306c200040038c9300aa31a43c4882f1a7903a663481bd1a51015606686af1a51001e003805518b203343578c9680ab434c0c6830710ba425c1bb8789066e32b2003c6230b2e1ea42ce8183066a01541e188db02f22194434847120ea425c869837908121fec3c4855f000e00e406681e50a0631c2003caf71ab100060058cb50c9a32fc3d481351912042c62e818d037a330c01c81e509321e2466d833701d221a44718827045200040038053186e13ac66a876d19a241cc8218c0081d3425c0748378826b1934005833500aa236c66180cd18ba29643c4855319b502a6011801d00160b440548cbf196a193409a80c10216322419a80550786236c0bc8ffb198611c446e80090cda13741998cd50dc6334209ac00b197e32d409a8c8903060cd48e040a9803a008c05481358cd24142074c40905361fea054c01d0046265c02e8597075a01b427784dd0b0211ac0548ce51a7234a4649862b0c9a01543b688df11ba41d47fd883f044e3034147829d228230fa054c3b300160e9419180a919f633e46748309066603a467a40a980160ecc1d28323015232a46538c9706120ccc65180e98dc6275a054c64d03060cd475a88691ff6425c46e8377030a0c241998d9b0eda363a036c05d234a1c9a022c47103a100c62388d648047007401485970b3a00c401187950f1e0114060810b01d1011600e8031015200a439880230f2a1e3c09a800b07660e94191858f0b3a050431a803908961514085806d034600e4022800b076e0e941d688bf17f20a2c09d41a38b2e0eb42c0858f0f5217d43fd80890e66068a036c597075a163c3ca859d0c6a00e422585450216160438283b300160e9419187ad00da09642fa8feb034743ec5754141876600c401480a90e62008c3c7801d0f2a04d400583a50646163c2ce854115ce0ecc1d6836300160e9419181410a5634ec67d887d1b4d05061d983ad06c634a4674887d1ab104d600583b3074a0c8c1db85a10b2e0eb42c7859d0cb6346462481d90d060a2c1b286350216150426980c120c603ec6a68c1d026a14ac6c7413596762a640518b6e81f703ec9268b3881f71a7434c8b70804700c401480a90e62007400583a50b1e0ecc2ce802317aa2f2403d879517e20c8c5f68309011e196c0ec868317ca18d42a08bd90a5604d2047cbf117aa0eb41d980fb1799008e01880a900520074398800b0046265c23682371985008e39882370b3a1cc43ca858f0a82002c1d983a5064601ec0d1802305423552011c023075a0ecc184808f154a2b9c42f907b032a1f3c2b18a351ab22ba44588a9f207a33a2054c031015205020e8cd2d061235b20c2cd29061235520a0c029003a05043ca800b076e0e942c7859d056618d43188541050a074468f818517a2342c295846d16d907462ce858f0a82002c0e881a303ce3364661846d1549068e2ce858f0a8234ec0d18aa483cf079c1298d4d1b1e11b419741e795962b24184846d1aa907460058bd5179207441048bec834734a42368bd48283002c1d283b30f2a0c8a054c029003a00c40d180590f2a163c2ce80a90c6a00e422592230a8902a61d683a5083a1e3c3d5879502821eb43d480a90ff619f433b40a983ce02a20f4c40b1a5102a60058cbb1a3e348c68587410151079e1d683a5083a163c2cb85f500160edc1d283ad09be137415982bf0c62077e1428eb8834700a42cb859d0f1e03a20a0c795018200d43c785ff028106160058d0719760c2468f41418b3a165c074c55f0939030600580c1197e33641858c5c818343dc184830d18d1021619c8cfe80db1c943564031803a00a4018899701d2002c6668d311a260e941d683b3010a030418483071afe31d408580cd193e3524036841d19e20d84305408580ba002c6988d13074a0eb41d98323064200d408580cd010a327c6a48fef00da33c4639860a818303046a4806d02821e246a4858f0b3a35fc2a0852b15cd05066788d31075a0ecc6c180fb86c621f2036c2a900d90306689800b199a0204564825304a20302074cbe101d22bcc6b040e997c20eb41d980e9055205041b140e997c240f40a08cf11b062f84027800b199a34c48f1886b2322008c81440318016333400e8d3100521eb41db87ab075a1ea41d9803117c2008c0748cf1009e03ec0a08d8306c60cdc8f18afd10ca41d40478d7f030a186432f8d7d08e6358439a8a530d760bbc569418580163334011861b0c7e18e41068d491af211a434c8d610e6a2bea0a0ccf1001633340118d310aaa327c0bf83350f12105c6bf40fb803a00c40748cf11a620eb41d985991b06155464f8361117103a64cb8be101d203ec2368d4881f70d7c6988c9f02fe01340058ccd004618fc6bf8859011d03a65f0855506be265c2368d490c7e1e8a018c031011101be82282a4806300740188d610016333469883a50b2e0eb42c783b300de065c1908c751fd217d418385eb153606e42aa8c191b06) (q (ReplayFast.packedGroup 6 0x2ac043832d074e03d40a745998fe61afa2bbc1cb092902b605680868ab3092c2a34117822e34222a2c2d90716420229ec44f000114ee31f84448a531b2452b4527891e299a268c3f70bbe1344112415582aa072a093c1c3024e0eb4031868c8a370fdc1c790df18ad13de3af8bb689d311740e5c0ad0166006a04dc1cd073a487a04bc093033e303c019801a8053177c3e385190b8206bc04d8ff31fd2150c0e5875b073a0e9421f80290b02025c91c409b8bbe146408b8127075a026c22bc45700350eb62ef85190b8206bc0f18ff5008a48e41d6913a85ab035416a445584f2123c3d580010416115435044d180761602265cc63069d131e04d849482871fd416f81428973054c08d808e89632ed41638d90822b14840ae81152295128e1fb8c5683c3100406c81e08937088428e834e892b415442640c987ae0fdc06444898fea0aea243c2bb013111d62b1899688d31f54233c0010b4910e62028c56885b1124155441789de4352040c3dd0fa202ac7f480b10101103e2238445001e4282205c10f029d0ee62de83dd0fa200ec7f443b78e9e1edc3498a12873716ec82c43978926414a1bcc69716650dde178838119ae1ddc20a43658e9e309a18ac45b0b8206bc227845d0002289424a849706290d86340850f09190d7e03190a886b712f45a243578782431a16ac5e3091e170c1a78357075a0e942c082d51fd10d5e0d785770b4904b600d812d026202ac708435587ba073a1a8c23d05850d361d3901c80b301b402c434b8cae027473a433f88ea01da107c30d1876083a19ac9eb12d207b44c043338416166c684432f8392072c1ce832d8b121602195c7991df903ce297802d01e50c7e3bd8a8e863b0fbc7fc429f84760a7a18dcdb304b637fa18acd250b8241547f9430586b60d5c1dd4215842a1602152c2a50a7a18dc24e865909061a0c28f824085e7118c33940f381ca03ca177c03900ba11f404142d38a360882168c69d10a908be1c0822e841716fc105401d8f56007215fc5b50ab10aee1e9831e82730dc409c420d8b72083215ac7dd0a4d03062ef80c085630fcc29442ab8b723982154c38106950846186821080631fac01842a58c6e350a14cc00b197501fe3f1807e81c7096c071429587d20a62149c3c71a9d05ae551816a845f0fec117428f8bb63372142c5cd127509ae1ed905c84831b241204263871a363212cc3f90fda0b0212bc2f30e461032129c31d034d09461768d4a8493435426f922a84531f642fc42278fd6030c14a88f882030bb408042238b5610b2106c5d30be5082e2878aa08413141c8a741e9830e06440c98db683cf175452741e5830e06440be8db483bf24a449688731026098c1cb841283b310ac1a941d18b7a43720d1c5d5113506162dc91a0830716e42f941798baa141c2f94169860e434c0c68314828313dc4d78697136902ee00a800f017504ee206907d05e504d6178837f064902163f5877b010a13742fd408188020202074c5bd2341035e16390e681a31f547ec40a987ae16f43b480a91fd1032e2f180c99fea319c34640c18a4205742af40a9844600ec3bc40a5847a02ac06b91d2811f0e340d040858bba1f2a040c5d9123e0b542c040758a0e17ea037c6d9073501b63eb87e51611016658387db16610156310804f01921eca01dc093007501167fa839d039d00c63be85e8805f1a2415540298e8a42cc3b04023809609aa00ec3b3074a002c1908760800f00e42234001932e0004011801d000e11dc235802f17b1001e014801d004600042388477000e1d3c00583b3074a0c8c334835f0de218ec02a803100b20ad403780cb0012343c6b4804501021bec3d18b3d0f061b4c0b4405989ba00bc5f440319b161374018405586be18ec23b8055005e2f9202ac64908ee0154003874f00160ecc1d283230c3e1b8c343802f056a2f2426f8309177a1db446f88dd20ea23bc41f820b0c262ee41248bd1097e1cd407d4055805e0162003c477000e00be378903d01120564258400797da11ac03a8bd88003008c00e802900160edc1dc83a5076600044cb82b500aa0164003847717922fb42358bd90c7e0334017809106422f045f28bb905160c1c12d8ac880b311dc5ea405588ee2f32003c00b07660e943a78323075a11dc5e48309011e15541b08bc5066a2b7a000c0010052001c39a802300da265a003c01d0016008c0148001132e001c0858059075a0e9420e86e1010a029402a840b1976338c63286230c9a491486940a580160ecc1d28321075a2bc457083630f120302042c3a50b1e3fa400583b3003a0c841d6841d004600a43d4808516122b8453f80c1079616dc3a787b50fe624845828ff11e0e07e42fc8a39243e2c0a042c32d074a163c7f4800b07660c841d6841d00aa0dbc53d87f303f60d5202acd0708e211ac0f48cb71a59001e1d683a5083a0ecc1b08993000e341c23880551a59001e003805501a20cd42388c9a80ab002c1db83a5075a1c7c39582bb03bd001e671833519210006011801d00521ea405480010c46001c085878900aa33fc6728c610c96434c0c681bd20ea041c67488df081200e40f286710ff6140c0684055800e042c000864d00aa03a401c81e5132e11c4696862b09ba12fc69c8c0d20fe1db202ac3b3075a001c085800b074a0c843c4836300020edc02a8085014a) (ReplayFast.packedGroup 6 0xb242ff465f89ea1aec32f41018cfe00a4347894503e625dc4e485df02c603243ec89bb1386040434ac48913711a3e4a2868d83f2257a33fc67f0d1a1f644ab468d8cfe00a43fa90070576058c2ef80410d1a250c11d83cf176a255c4a48947127a24841f782ed0356224233fc029200e177c33f868d8192198a33fc1f9089e15cc4b3467d8fb21f8c5b2467b89961b2233cc971014626da33bc7d71c990c4689383108817046420541fd8fca07f2237d1b908dd190e1ee864281fb0f2407e462b871218aa14fc2c9053d0b4e3d582d289870f94261460187a61802339c0571175077e1e081de8ce31f943b9466f8c9e4802336c041135d07f634b8d8880532ab401481fd128a3c4c0b1802903fa01044a48943129e1f9c258836f128e19962d78663889e412206bc3c101ad12c61e284b0805300a4556465f879e0b24864402992963c4c2b9901b005227a232dc69716a903b65048a0b0d762702022cff5075203b402246578a3e427a237d151005d015623780548cab05047bf43eb87d61952226c039089919561f789ba82c30bec0b046538f5a33da2a8ca1b09ea282a194c63906510c2618485508c8744cc055463d807200d42a146299efa11ac7b842718c1a09c230ac6150d0506ce0d988608c1720741434275998e09d22d4c4d90b49161e22e9140892f116c3414311803602ac836423f847e125a07ec2ed01fa0c422acc47708d637922a2c7e70fb21f8c5cb451d96f22ddc2158b7489971d7433e87a6811f054c9158f1d011d130e1f383e1157d124e560856f145502be1a780ae822f06cc5d840af822e02bc00d44918b0e25ac4a880fd13a5115e28e899086a725fc2b9893e86430dbc4f042d781560d520ebc58b1cf1045e08b801a82af124c82a414d86521e3419041438cf619fc30c412780160a2a08bd12720cd03b62c6906c81a7055c0a140ab8156045a045cb89100a2daa020c041011643ea04cc5190b7e130a045c0411fd603b410a8099155a2e543ea82d907ea08f41ee82590a8a1fd488585cb2012034c16d808b07e20f2c42889211fe21f0c35b845b1759022e0208feb01da085404c8aad172a1fd416d84f50a8a034c41d87970faa24fc2b783cb130614642e0808b0a82027c214835281db026407687d5172a1f9c093921513e903b604c862f07ba0734078809901da075c0fa89ed139a2014490856d1fe227a40a6849113e905360a685fc83af01044be804101da25e41ee81cd13060264402849112423fc41ee81cd0082260c0788099131615b416b8997029b1d8c052889908ad050e0a6801a813301040a180990996075c16d87dd04b240220ebc1d70fb24022265c09902863e2c12c8396884f1f643f18ac485b726240f9895484f725dc0f989448133010404c9006842b253c0f9898081a7251c0f989788133050c31480d302861ccc7f582591f1602642138a1082c3449c1dd414380822ab41ee81cd01ea07d4088c099130503d604c89ec81db03c4069c11123a202ac6bd40998ada49c2020c1b10bbe058c10a83dd1fd60264200823d1fea160406992390162318c0e483550082163c141828b07760b6c40380ec8133085407a83f702861f5413d816101320e5e3ec87e31435050e36a85df0192050c1cb822502c6096450889e70202132c4ec4397890e255a0a1c3970bbe08947f580c90286132c2b784279386280c4e98a0f0796390c15a43ad93be04044e843978daa2502126c7d90fc629d20b0c4cb044903d61cb80f50faa05840fe87e1084e255a0b0c7d5024e109c4fa41278f76156207ac397042a3fac1d681fd129e16a407a816312920f742ef8ff503c609341d4815d02c2254424b801b0162318c0e489470ea603dc176836f20b503d62658947024e25447f5894f0b52058c4a4836f01e9049e1ee85c106aa049c7f440f582c6252417683dd0bbe1d4c82d80f71fd207242c580ab01620d3c91c80f5074e16021d6c94b075a058c4ed85df1fea078c12683a913da125c91c8c63020227321d6c16313b6252c1ee80db09961a344e689ed02030dc4080424d849a0eb2265c115099515663f387d913e914761b78992872f0854078814e818303c491580c122e6018c2c5801b01260d520a7d21f074e48ac0a980d5029e102c8fd4333a43e0e9c0a989130e9908567df86d512b6082e0fc894083c3005c00781308293005c23040b99796082c19980b9072d045e058801a81b3147408b4087880208f41ee80f10292078406c8087191e3fd20a4c149021e08521dac3f706971fd48d9406f8eb60ed4037860a85131e843d3834b00f5022e16c823d07aa0a24141863d0116156231fc2ed1a6518de2de80f107ba167c7f4801508150e660e686d10fd20e741cc40f187ba03c2317c38f107512368b288c68877315c280843b00fa12322c2d0211009033e055858b019e053a056c5e30b0a170c16a901f015a01121bbc3d903620bc40a883fd245e300c78e837684e70e3c3f6842484d309a413983ba8c57046c0d04629823202c426446258fee2e5217cc7ab05f102062de80808c470ec489090608c3716c43a987b88c2723cc28e8bbe86c310dc1b04497892e322a305c789151d181e1f788328c0b31ac48a43b7876e1ed2300c3f90fda472a2ffc5c90fc646a2243c7ed090d17a635d91a88b371a64438432d98c6402c8e8811b0b16))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec4e082292042047a09dc1cf06060ddc244823107ee47643ea86d5133a0e245498a9515222a5c34b82291266248c3d88c1b0945048e4de86d5133a0cb41114061803a26e4091813b003a053403080c9128901864a2867d138e01844d28feb0d1901864e4807f12423fc434683d302be01844ce816b8bf226ea0a6c601024504ee00e86950245018603089148247007409289bc823f1f8c1bc40af8d7608ec14f401d803a2642047c5e307ae1d0c16a8cbc803b00740478231011e00747df838d023647447028438811f0074300801d0bca10143d481b11e2623e48e28c6707b635cc06a8029179e072404782a918c630d474e826f064a2e0c0a687970af5023e2f2816b07020c02017c2c907fd0076092802f003a0e3404786d5133a02bc18184a317de1d7c2b08a10815f0fdc8ec86d5133a1f54244838d0606128c5f7874f0ebe02bc71d82b4815f1584507408f805e049404789f5015e01044ce83d90bce1fec1878114815f151400e89ab13e6249415a408f824a27d43ec8125005e023c020899d015e04562b089ec815f0f641c6812318161d7c057826317ee2fbc09d83a705ea1424294408f824a023c4ce85e3022a27ac861892120023fc42fc89da822b023c4ce85610ace27b427b89e8803b04541fb86d5133a3fbc1c48489039e007417184a317de1d7c2b08aa6803b073c1fb86d5071206c42f383030426128c2f18013023e2fbc7fa8bf70eb21d7c00e85230b8a1042109c4890daa0fdc8ec87d506ee0cf449989230712128c08f8bef042602d43a789530d261ec2196c38907ee048c3af854f200625b444e8c6701050c0e24483f705c63fba0e7c3892016392408d91d1065a16241818cbc822b25941c6811b23a204547028c34822b0f6c1c6832d1a1900be092820b039e252c0e780c91e260e5408a802f049904560e781151e2603244f982b51266248c7f5807f135504560e789f4805f147c08a85df005d073e1e9838b06fa24f40af81cf07ee11441e985e3197a160463380d5179e1324447898518710df61fb80c90c0a256a0e7c3f70c09057e0e7802880c30fdc1be806102bd0c764b7895d063a0ad2220c96f00fe25720e7c5c322f213440e742798a7a09e21ffc5c90d761a6c38643458d9a123c16986c90d421104659433d856a27942fc8aa884bb13ac63b412583f6426c09289b912be12e43e3899d044715844e14125a13604944c8832d1f4504960fd909b024a269c4b087e7044627645eb80ad13a2115c25842238fce02b44e8869d176a24844948ff110e6482404f8ca5241e272c4e982290ada267422789ce824b426c204838d024a3e8c724811b23a2402c2d5858904460c0c7fa4223a3a2027c72483a7080a22144db900d14161d3c7274125a1360e3419e808f133a3e8c08d91d12016027c2c490010446474404f83db039a26742d5838d024a1d3c2b089b10d3a08ec1638cd2824b22140928c3484470f1478289af13be08ec1148933206a248c12e8bfd04450cf67248fa2861f0e343af82631e421e9c3d082f51a5502be2f1838d0362048c605875f113a0b4c5fb80af08be0902185ca110bf22782181d18d034d0b3e02082fe805f0d3c16792070d4a00ba180c77d07fd0bfe2b0899c859f170c274833c843f3a14183830b1df2087c7c440e3878e0fb4071413f8ba204fc3b3834484bf16dc1e380a304be2ed4490892b11222044181424f85da0f1c450824f10fe0c3a12fc69d014633ac5da424f913e22844488923049d038e11d869904be0bfc07182ce84bf21bc1808cf304bd11b6238855908d911c6232847108e6379a17bc0430891059e033816684670e1c119411385ee044c7f246ad8c0e24ca266c38723f10b3e16482ce8783110c266407188c601c206bc3c101ad1aae1f388a48d530bb41b78d4a8d3f0bc468a4415813e47421ffc3ff214e10545e187d2821b13cc086467f8b7a47da142c23b0509198e8108e508cbf0f2c1e88a1e8c171a743058bb48c5b316c5da460b94a224a206bd1ad1146035a298c5d10ced0d7e1af84ec8a1b1fe428644f1a0e228da1d0c3a104862e3a236cfab08da37b21d6c93d0146250a194c60b075e0ca21a9c0ab0fa107f62d981fc864b179420291c518ce30e2107c62d041d0c76810807e862f25c43ee896e862b0f4c75242a98efa0aa418b8bc3151d0b061d783a106490ac60d98130849b15a44ce422589e20ac4298806522a633ba064c5690052267204ac55d0f3900a6014904d012a0322080c45b1a490256080802903ea025411287d5049a298c3ee921514c9093601483f50faa0b04126422583fe0c5433141f98f1a075a080c1f30193113c1a94095805207fc04a8aac805300a412c810103f203244e041f98202282a064c101005208544a78225018a058c2ef85c903f225a433680c90476280c3ec83ad09122824076829f85920c72080c101005209ec4a285df0d1a03242b789c282030404014865f0cfe089406289570082255415a893710ea0a7c4a1467fa0121f642e4865f020201044a1868f05b5197e01481010cfe197c34f85df0192291a34fc7d90b92177c064804102821a7c27a87c513191a7e2b78a0e8cbf40243ec81f30202010416d865f12e919fe080867f12ae17240208943079e19dc4aa468f89ea12b233fc1f903fe058c4b1804112de25744b883e90d76) (ReplayFast.packedGroup 6 0x257a017c02f0186483c04f8733015e039c0768a09136a27cc305904d138d03b606181cd077a171c07689af0cee41344d240ed81860504907809f039a0ef439985c710e24134652801d190e26f408889ba81cf030c907809f143626dc111904d139100be2f180af0b8e4134800801d01ce06ac1e4822501da00bc4da89c7018e2792017d04d003a0f242e380c3005e19dc4d2402f89ea41342f1900107d600bc34d81fb137a146c12140ed935e03b44e0828513bd089650d89b7018a088c4e440e792e225bc4ae89690d1e257a062c679141502be05680e70b8e08941fb85e3209a32947fa89e7018a26a44f280af1375090e2e387c50ace26fa112c22501ce178c800823983f6276a112ccfd01cf413400e80e7018608941c784a321be20c2112c1fb035604944f989ab052626f209ac2e30845039e06185bf0bc6413400e80e707ee0e3c2518c670022110c0a78a8700661c5c2128d770f1229e454581351511039e0738124829f04842218546826b1d9c35d8d9d052629da08dc3bf0221030e061811b17ae02b409a813b209a121c4e18a0313c226c44f6836f0961046e08d904d003a04d40618a111362280c4e185c9078e19dc50783b513da12c46528320826b15844ce80c3012f48ac0a9814f0026046404b832e823702b4061c0c302362f5c09a89b1209a007411c81ab1406278411289c2847325ac09ac135023508063f782728237026408d89b112d606ac0fd89d313da1b544ce904d040108be36a899c844b08ec1f4825e828f0b1c088c36f0d55030e04c8111035607ec0a38bd7044a26c44e989ed13c20f341768bd713c223e406287ed1e66030c16282ad0d6e09b44e14225826a051e08881fb023626c44f683f70daa26742b389f9028e1a0421d4147942202644e981ab028d046e2b0856d133a1b5408d42019386329450889e10d5a0c2a0a3ca0f0daa26748268ca513860a4c4f0411192d6044409ac35d05fd04464b58111194a25c4826801d0daa267440289211fe217e44b1411b889e3f82088c111133a113c2b68fe08223049465281470bf224cc491904d100a0072073c5f91266248c22040c78c0e12ea05ec95103e6260a04cc5ab05fa039c04c80e1209a2ab204cc09905fa04ea04cc2251c920bf405e809923a2347400c811b071a1a7c2a68200817b089472491d102360f6c1c68111034e00cc8c680bd04860684117851f026a0894088838d0236068411791d11c9200640d3918d2016163407385e70d620e3436780c70db6195c13241359a1a40f41d381350571089607382fd02763c1a0a3c9db03f6258a092c97103f627d2073c2fd04ae038482682fd04ae03841fa83d301ce25d40ff81af071618040a390810842262c4c482c5079e1a6403f892112523fc4439826f133a08a44bd822505e21e24092823884df19940ff425785fa04ec87d8e490236132468e838904de069c01981d3889e020a09dd04d0039039e0e981ef03e607d4073813b1442421c3e3802914c104ee07381f502761f1c4f6813b03a60e3408d856d132e113c0d0869f045d04ee09d80e78c02095c07387c703ea073c4f6425781ce04ee0e98f0681cf07cc12b87c701ce25442b68997040e114c09d420780520bfa073c25703a60bf407380990a9a09ba073c2570236132472480e70282027c1c583d303a60fd4840811104de343416281a7075e463481e82c30d6e09e41f891d5126640d4491827b04c2081c1b2832684f719b42ff89b484f3286c4db855114160f3c864425783a607fc0f78257039e25aa09ac2c30e42132c365411182360f6c0d782f107f6044409a426f871a046c2648e491a3a006434f816f0c5509ae32d8b5084cb099408d83db1a22486c16083a7006e12a45df860d0cc2312417486d30585099608d83db05e20dfc68842318a020eda02fc05f1a0108be8e88e49003234740b7422585e20f4c112421384f2267209dc5c309c609aa092c00b064504463b8822e81eb264c2fc89a281c3026400e856903fe1f1c2b089508133267407a8061003a02640708041093200a407390fa81c304440f783ed035a1264014838907a6010412c8125023647441cb809f027603844da413b8082088c4c64125862e25bc4ae802f12e1038611d80e08223010412c8427131213d42e58975095a262a070cbb5079e1a7409d409981ea018400e8099022207bc09280e112d20104073412583de09641098e4903de01040924213941225a4336841504450386724804107120382092c31d12e1044600e900681330074109898101320442070c7f50996026428f8505089e04940708cc10896116c35084ce842703d41e98061003a179c1c582310fea10841d38903178e113c10942318052179c0208903131225d4819809f044708ec164848d00fd03d607a899c82772484494889110e60bac5f3826481eb04ec030801d01ea1f9c07a822303ea00a4783804123a225d404f860a81eb3c1c2d780f4844727ac0fa89808427124c2b68573145904ee00e908680c3018400e813b023e1ccc4e181cf8ada15844cb814d889e267209dc97703ea26f2092c505071a147c33d8e1c81cf0f4c1c6811b0696039c2644123a016163c08d81af07120f4c1f982f1095e09a44c2411f92ee07bc4af406184f60076030801d024a26e409189bd0daa2674118848906060ddc09d89c71392)) (q (ReplayFast.packedGroup 6 0x7cc014898b23860482047c99d091e176c22a81310a7a045a03fc07f016a01fc047807f01ce267400e83cb07ee0f5c2b080b3017a032c52540bd81ce26742e383f707ae032c535867714dd02ce01480cb14e101fe16d807f019207cc7f59033022625d203fc2db01c200a44a280bd00823fac0ab821500fe19dc1e58946813317ac0308109018600740d785ed022a07fc059856f13da02642b789ed0b8617b409c89db01b20ff400085e3091e3fd4633901501aa15da059c06103fe1b842f6811f0166297a08fc0610a4a15844ce844f14b504564de80c3003a0f2c08481151fd6321c2d585ed13e6107c4d541158b9201840648a5d149219dc5314109805227d2061caad00c3045403080c3209a045403080c3003a0f2c17e85ed005e0f542d581091266248c40287b712d63e2c6ad896f0d2e01ac4b441098bda00a44b880c3005e01044ce822919f9030e2f6802f0c5e047c2f6802912e2030c4b4802f008226742e385ab1f1628fc7288933124615842b3896b12ce10dc2068961079608c2061c5ed005e0f54020899d005225c4061820312c608a42b0893312d6248c2f6802f07aa0e3c7c5841d147e0e9c6b3820f0211030e1f78041133a171c2f682c505be17a451f4061819e045406185eb0bda00bc08a8f8b0bda00bc7f59057008226740308561140501862f6802f20ae0454020899d0b8e00a409a80610276283c508898313a61a5c33b86bb07de048c78f839313c204fc14881dc827717b4167802e826b17b40178041133a171c01483cb0ac2283c5088677138504564b285ed005e415c0208115133904862f68979127e04e44bd40c38bda18bc017406b891e01aa059c48f0b86178c0d88a630a0a073c06c8cab0002030c05983c081cf1b540af40b5811e0322035c5bf07aa0fdc0d885e309460b4c2c08121016a110c03584d31826435a04cc455133901fe0648957005300a42f6813501320f6403f85e700821c640ae899d01ce179c38c85ed013201044ce83d902ba045209ac135005300a409d4135805201fc4e681f512f101be0fe89de805300a403f8f13026a12140d585ed00fe04d45eb802903f6258c1b783e112de16ac1e58c5112be0b2c6c990fd12d61a5c0378968835701fc09a835d133a00a42b089ed080a23e462b85671fc2097486f4135805201fc7834029805204d4067909a826b01fc2f68135155a415c017415d839a2ab209ac07f0bda04d4020802f155904d64ce80e7005301fc2f681350bba0104014802f0b862ab420291c511f2319c18f815d03963c340d58519098d06ae2f6802f05fa429427090d8826b01fc4ce85e1026a101406788f918ce03540d5849503fe02cc16a41ff8192252a0d5c07f133a04d40678a60826b01fc2f68aad005e415c08a40cf8bda011401740ab941e0b344d840298bda00a4020802e80ff412c03f8259049901fe4a08fcf0156121c2f6802f128a02ac00e80cf0bda00bc04c865f1286088c1d68223013e01fc490823b127a253c0d58a331292058c4ce85610ace2544293894c819f17b401787ef12a902f62f6802f12860b6c111809f206628a410380bc81571fb43f783f901560f5c09a40ab8bda00bc0ff4045819e043c2058045002a02aa067c0f118ae0e9c1ee81c9019e3fa2022c5e30232043c205834f0089055e2e385c914e50366287836101b201740e590cb02ae34da05cc0b9241d086613a86150ec1084e55d81fd1571083e1ec826284031a5c1b790fc83df248c0fe41cf8a0a0d120dfc5b12309030e2f180c282bf0f5c0af400b801609a2070c2fd01c103260b880c882971f5c8a640c38362126a016c02d041d00be061814b0e6600bc87d414b839e266a089c09f044625da084c97903de2582073c1f5018f15844c140c3805e39c204dc14b022500be04d904d040200ba04dc02f090a026c01784050186031c277843501ce047447c920f18ae463401f810906f6069a073c09b017e030c0638435013200bc20288f901b603548298c5700fa039a0a7c21f1ed5044601f85470f2e2a1a063c0c3005e026c82682e5190e031a073c43f0a8e06fc02340c78d62179c32a840518ae23e428a84e118ee437a04dc0c3005e01be0d885e505a610140378405029e315a035c1511a5d00be017822f018e030c017899d0136113c03590111fc101ae061802f133a026c2ef8153234e117422787292456035426f8fe120a6067c0d0833300720db475c82e100d618a2063c02f018606c410940b9823a17048b885430eb64212017c0b90186031c9078d1d039a0e7c489839d023a1ccc01785e3209a1efc7fa8011007e00cc54385470f321d5c3ad879705c21b2426f873c818f02b405cc5eb131a02e405f802f01ce06ac08883f7071e3d7c3fa82dd192a00741cf89a30466031c051869d1c661cbc71e40c793be031c4e0411181ce02e409281fb13d6430c4908ff10bf232944ed40eda1be128a073c0b912d225c427e89211fe2039a05cc5eb005e02e406181b101320e3c7af87f505ba325400e83a50bc614141a28cab09363e7410c8009024237f205cc02f01720492073c5f919f902e606180ed12ca039c05c8b3281cf030c4908ff10bf2039c11c40ed8b56030c0768d8901731a4c05c85671fc103b60fd80c312423fc42fc896301cf159c800922f070e3f842ca90df0a1e456c86540afa09a) (q (ReplayFast.packedGroup 6 0x1bc07d802f01d216f401489d913a2275c4d383e70fb616cc16681fd0c5a43f449489cb06da203c0e890d500d6273c277809f05a211ac388406f805e16f47ff802f00321f4404f905713a2275c4e981fd0d2e24a444681d1021a273a02fc9cd003300bc01491f5005e16f47ff802f1fb200bc14d807f005e16f401480190f2e01bc1d082e900be04740e6920f0a8e0e7468e803f227a327202fc02f0faa01fc074805e80df00bc3ea807f01d2415c02fc08f01e9006601787d500fe00a42a6805f015a413404d806f0116006407b80a88033006448c40a981520dbc08d81bf015502a64f0856313b9022e04589211fe217e45ba856316f1026e08e920f0033347400c406f805e017c03f80e900de27d200cc919034200640b7406f93ce286c50889b706de0f843a9867080bf00bc3ea807f01d216f4014808107ba167c82b8fe901ee017c02d8057132a130c04d80a90d6e0af4162806e8153173404787c280bf00bc82b80ad0b7a0f747f480f70fa2027c2cf802901021f5403f80e9034a2654261805f058a026c037c11b0151017e26181370b7a017c35b80b50b9a1f0c49989351246221c44a806f13c902d620b83bf1402282c50d81d91421022e04588051ace2e42056c1d1005d02a64f084570675026e4f38457037e284203fc02f00fe3f62047c933124620144cd407f805e1f541c3802903a20a6c000806b00fe047482b816d034d01fe014802f070e01ac14d85bd21aa17540e8854d00fe023a035c9190ed2091408c810f00d5023e01785bd00520e841c383fb0a9a06bc00c8d1d225a069c08c81c3096a0be478d407f8baa0fec2de81af07ba08f42cf82f90776005c11680dd0a4616a41a6406b80360e7c35340618796104c1a38583049d00a60179205005226e40178f1500c2173401785bd240a00a44e683c505363ffc4e8867713ad018601780e9240a00a44ec404198b61ed2014c02900c202a431b85bd0b32321c35f87d501d201ac0208edd015a01fc04781cd023a483c1ce91591a3a024c8c6811118ad023e5b1811b16b101fe5ae807f15622d6a03fcb570bf22d7a035c061011e0106030802901d201ac03f85bd0d7e166405681d101360f2c50885cd008102ce42586990d2e2d3203fc07f00d600a403080e90b7a02a476e81d10d7e16643ea8c87100a364c49089e50ac63fc461e8b8080ff01ac014806100fe16f435f80a9015a07444f6809b839a0474907839d1a3a44b462b81a7007e1e5c2a3407f80c216f401486bf0faa201449388c112423fc42d887530a2e149407480a91dba02b40e8807f01ee14cc2b1851d0bf22e1a03fc5bd10823fa426f915880c300744e2801d00fe01841e58029090a28643ed8ca513c60bb41b78767028e0a544d9892120ae02ca03fc01d00c200a41da89f080c30074014807f0136285c0308a1881672014506409b815a2f5c04cc01d07c60f2c50b8a0713c61f9416585b3040101fe03f801d142e27c450c87d7187a1ccc4998319141901fe00e843313e101ae022802880c3007416587df023632944f140298052462c00e807f130d00a603f802908120bf4035811d013203a448c90570136027c55582e501662af455d8ab502361a6455b838700c2069c10986b10066087c0ef40b3823a246404f80e90136415c1e5898b131225d42e6859a80d701fc035897681371f943ed8ac480d701fc04c80e91316260c068806b1311026600e898680ff01fc04c80b501650266014840900fe02cc82b82e5190e047448c80e9013215344e487db023626ec030809a816700744e2809980fe00a404c80b3016b1fcc28982170bf6164c28880b8816701fc014809920ae10241728c87023a24642a6829b0135018608e80611231026e17e86b1028200645f18d1d1cae075475f816f070e069c019814e8133026400e811d07960e6450c87db20ae483c4d9809f028e182c4f18a0700c30e1c0304099803a285c00e82cb0fca06b482b920f1366027c071869901ad01fe017807f1386023e0e88563137d01fe01785bd00fe173c1e5808f05363ffc020408f83a211d203fc01d01d2267a014c02f231600a2030c09b02aa0682014c061005225f44bb89890e6646d44c1898b0b9a39443eb85848053018401489c7137a0f5c39991b5138627243eb88050fee24841c18ff102d500a62e780611e2a00a2020ca0f142219dc501402980c20f2c01489f30cee01044f5406b900a17343314061803a0f2c4f889c5130e285c39985cf0866283450c87530b6239443eb8d9480830a6c00e89f0805f00744cf402981d227d200ec02921360072014c0291f460072014c0cf003a17b40178041133a07d420485e70e32415c063401d803a082c030401d803a17b40178f8b00c206dc7df401d80fe413403f808f0bda00a401783d51ab601044ce801d0ac20bf4035899a8053023c2f6802f00fe0e3c020899d0ac200a44e1856701da26fa014c9a10052023c1c7807f0bda00bc0308041133a15842e383d10cee159c50180ed13ed00a601485ed005e01044ce807f0ac22844047838f0ace03b4500408f8bda01840178041133a15842e383d10b5a06dc0148125137a27cc4f682b50cee159c49989eb1fc2248c118407fa1f201864ad806100fe4134803407f8132018403f80b5128101fe4a080c90b8645e41eb874300fe03840d785ed011e) (ReplayFast.packedGroup 6 0x2ca0ebc5d3048d02ce14c8cb903ae002401785030a1604cc77986af1dee196434181d70012135c65c802f0532140c0998ef30d5e3bdc24e80d50a1618c43198ef91dfa14ac4218033050e02ca099c0390892001c306813283af0a6465c8165054e3bcc14b8ef683ab04443fe41d18012044405241cf903e01da0e6c78b1dfa072e29587cf205a02aa08dc689023507262758efa838721b40d541c189ba3bea08ac1151e0106fe8ff82a11dee05ac779419d878e387c1308e3d0382106c1838e2682bf07c44c1415da2de00ba0a9c3590271046e32e91a281c70f541c1409b8902038a045c38f003101860eb8a268033022c2278019013601844ac899d011600bc4b285070bf61f541c3838d123605744b086a902b5026e03090ee811701fc0308019005e066c0ce836d00ba020c01c815f066a026c090812708ea267404581ed070e0e344e6811b0ea6040c3ea8e9503f2289a045c475133a0db40428387071a262c0a9897d12f6022c4bc415f8032256a0a9c103071a25e2090c15f1305047674981b91c59026e017819d0b72026c2a185470b261e5c2fb409b805e16e403f8061003206741b68039023a01cc4ce85930bee1f541c3838d23421fcc4b9815d02b61d9c128809a80e716e4039406d80da046a062c58d024101fe14d802e803300bc0ce891900660064062899d00fe210a062c02f033a2464019800b1a3a020c240913880c300bc0cd85d921d216041ce80610b7a18dc14d8b4a80c306740cd802f21d201840df819b005e17642c0840107520e7401b803302a60a0c75c80c482a70b9c170850b0e5a17ea062c38d006e066c01785d90b020e7401983a905060a6c0a99177019501860ce819b005e3b742ec858108020f7c1d4839d238a0db48bb82e7132a070c01b803305060a6c72f86b1018a032c0a08e851df206e4186895d12c61f6c03041c3805e066c874819d037f06fc5fc40cb8d62050470f40c58d62032c0628e1e837f17642c083a721ba39dc3a641ad88c619aa0d5c4631c1102b623180ac833f118c217418d88c610c2055c463015501de2318076814b118c05241898ad6265a088ce17022104263d48108819f11dc067410180a604020bfc71309f505de0218449089614dc11080010faa05d6414802e82e729045a3416f86ea0dcc56f416d89e228e20b5c63505ed05962328996810b021401741618ae2265a0afc96b03da27b20aec9db03da258a0adc97103da27d20acc0eb02ca1e0c8a941578aae156c15b4155834a25020a9c54912c1053e0d781b1028f047c4be81eb12c904fe0d381e91281048e0cf8122827704ec0bb818b1b8104ee73181811b7104e62368674826f13cc4cb41358956301a099c05d09ae0354230413181d2388c2528e24824f10ac4cb412580322672091c1e5128104862ca85f680174814005411f83e207dc4ac411d889215d4223411b93b627b44b2863f139904662de89191fd21e1402b9158822b3be43d78efc82273a0c37c8e848223287477b410f8b76123c0ad410d821a062c0bb8dae821b381c0c08dac8213016400040db81b610b2080c651244d036e155804321c903562dc8a24817314b405c4097a45604040a981a5034203542278f1d01b6414c04b81328203054c08081d7049200ba080c791245600bc07dc4df0bf503de1ec828706520a0a078c5d11ca103b61ce8c1681d33e4c7cc84a71c4d039e2c690ce81c7075c86a404784ee011a054c0a912ba07ac4ba40a9815217644ae80e701d2038c44d40e981ce03a428989b481d325744d6857103ee2d02073c5d9149e26d428989ad0ae226c2071c7f303ee2d0a070c7f70575036624785030baa11bc27640d78b764622068c0d11cca3b140c48dc281a3034474681731bbd03460bf81751b75033e0ca80aa819709ac34c869d175d03261b882ed0ea63602063c6670519030e0c6801c818314bc1089077016902f63de864f017a1dac30486030d2219ba05ec64f1222222447888e3083219ba05cc46b205e224a037c3a91a8e01ba00ec01d11a902d600e8578815b00742be40ab803a15fa054c01d1365029600e84f880d701ac7f9409f87a20f2c4b0409b95c22b945768aef15d207f42e68b208133024c6ab408f817644b2043d0c10086188a03fc5d3073501be1ce825480d7194c080405f897e4462022c67f005d002e00580298b3e006422e899c8017002c00c899d00521dec1ee81cd010e1d8c00e89d513e228644c38a0d0fb616142fe40298032267400580f1014a22646bd400b808a00644ce80290f061dec203806b1a421dd43bf80f11fd60f740e681af0482017c6cf82fb00de1a142278447001501be6cf90cd00fd017e00c899d00521e0c078823f01a6017c0cf845d03a5017e22e805e80d700644ce80290f063fac035845d0b3d00a60788019133a0f740d780c10052367c2c3806306aa0724866858f03ae05640cc808f107a101c037408f8032267406080290b0e0d540eb81590fa23fac03540298032267407883dd047e034c13381d71fd21174014408b8fb606fa03fd141024e0582005c09d0f221e3439c800b0c8901be1dd87470f421e8c10e872c80d700744ea89c5013227c202fc3dd035e046408780290b420582014c119021e0c4200cc01d003248144cf4019805200bc8fa802f053600bc2de8fff0032017c0378b370032)))) (q (q (ReplayFast.packedGroup 6 0x3f4017815d0fee051c23a899c828f117424b81470342485c0d241478aba1e9207ec209005d031607e802f0fee023e03a8151071e00bc0ae87f7018a14940db8999024e3c3c2c585890b1e14ec0a383d523b608641d486390c820a2c047873f04a5051e0ae81b7133202fc0a086b1028e38ba0a8c38f005e0574498914f0fee082414440fd928205fc3a983c9133203f44408927199e05420bfc1eb12f105be0c2802e82c707ac4a0415782ae00bc2eb8a4f1335055e042899d005e1fdc03a847482a305744d0414d844e00ba0a3c98d0146256a0a2c1471281005600a8082827b1fc4626408d811a00ba09ac77706d501560b78054826306244ce411f843600ba08dc4b30086457c5c640e981d2268208ac17d128104467c982a11bbd03be84190b481d31a5c19a40cf8faa17c423340b5801e1182056c79b027102ae0558de90d5e37d2055c2a123fe3ed2052c0e9026a04c2050c0a11f662bcc6f540a182ca0a846f9409382c6047a046c7f7062901de11e83fb201e0ac2038c3071d3501560b68af106e22b82028cdb123fe38c2026cdf90d5e37aa01dc4df207a137415e4025811644fa011c5d51c96455a00fc02f0f3620a200dc02f041a174c48b90bc800b006c6e380231dee47fc01d8ead009a060400f8071000a0086283802e800b00ec75680231dee008477888151ff60f0c772801b1b8e47fc50a903d232223941798005001204e437c81111df21b5c31d8776803f006c6e380211de2008c77b91ff00763ab40c0801f004a384c779847900120144067852515863be437c813d05e501460c091ff039e232a002c01b1b8e008477880231dee47fc01d8ead009a060477f919d067202b446188cb2416207c0a2800500e1008e00d8dc700763ab402681810046467402880ad08f6232c779881f004a01c2028c01b1b8e00ec75680231dfe0084778833915e60a840048ef300a20d9c4c94051917e30ac37891a706b642f4027c3b1005d008e01d8ead0046006c6e3818108f6073477940238036371c0c08af3054201ec0048ef30e3622fc26f8efb1c263914307801f011a008c7728815053a0142010c01b1b8e00848ff8ef70cb22bcc00481050f321e6c08a402180763ab400d8dc70302013c00d8dc700aa39ac010803b1d5a01340c08ef7003a3bcc23c800900ee4674038881b2322419447280ab05e614bc37c81111dfa046c77c40778036371c02a8e6b004200ec756804d030202b4465881f00e1015600d8dc700763ab40c080771dee47fc04984791de6015477280690cce02844a040938036371c03b8ef723fe00ec75681810012024c19f919111ca0bcc38187911e01024e00d8dc700ee3bdc8ff803b1d5a06048ce80ad1196207c00d8dc71dee060419f40778036371c14c8cb900ee2bcc15081bf00123bcc31a80430966112c26d915e80ef006c6e3803b1d5a0604027c47b1de6072c195403b8036371c0c8801b1b8e02d477982a100ee3bdc23f8009004a00ec70984a7009e03bc038404f8036371c05a8ef3054201dc77b847f001200ec70984a70cb2019c01282991972012c0278e451dca2e6485882af060a024c0178e6b01ce17542fa9047038e25040a880a4807702d477980771dee053400d8dc7004a0a84038804b009e3914772803b054604fa0a6c01b1b8e02d477982a100ee3bdc23f80091032206c4369065015614b4735803b035600bc24c84a50a9605fc77c40b580ee3bdc00d8dc7053232e431a814d15e6002404884df00ce384c72284db09ba05dc8558e6b0a9a155c0c58331004642f440d852520ca02d20a6c07708f63bda077c1c3103102ce285802e80ef02cc03b815711ca46440a680ee82af02cc0c3801b1b8e47fc03b84370cd20a6465c8c4505e6187c30e8efd1df212f40ab84b7098a00248e384e70221061e326864b1dca478477f414d8036371c00f8e13097e00240c8833e81df22f48c880b300ee126400d8dc723fe19a407780710096391423c84eb03a103be00d81911b8d02ce03b84990036371c8ff8ef301de009431090d1204e063203bc01b0cd201dc779813901de43440de88e51cd6464400d8dc701663bc40ca87b30096137c72240b3803602cc6e340ef8cd2006c09c8649038101de00d8dc723fe19a407782811cd6062c23c800900ee3b9426a814d232218744728ef905e61b845b3811080ef006c6e391ff01de0a04735818b08f2002433491e11dfe192c03b8c4505e61874370811116ce3be203bc01b1b8e47fc472919100ed03be00d8dc723fe19a477e861f08f200240778ef1032a053477291312079053600d8dc723fe1934622813d91ca464419f40ef8036371c8ff91ab1dca193462288e52322135473580b3833206444a0401b8036053405940a5805e453c19a40938a5a061c055902d033d006e0ec854d027a015c00d8ef1011637240ec801b1de2024c75691ab1dca153409e80a50ca20722052c1d90a9a04f400480b31de60294709848309d6075477b40a580363bc404581d90a9a19cc09e40938166120c77b847d1de6006c778919d22063b9432681d90a9a002409e84eb0222022c02b87fd1176384a00dc1d90a9a04f402b800901660a6465c848308fa13ac77b8ef31df6044431080c30c921ff40d68e6b1c26238401a809310da006c0778411014a071424c8d5683bb17ec01741d98902) (ReplayFast.packedGroup 6 0x1abc74b80c91cf5033e7508e7d01930cdc4c940c7828e033c0638e6f0d5e39ca063c0c90372031a067ce190d5e3852064cee9003a3bb2063c0c7013a3c5a063c6af0a5a3cb419b8a9c813b0cdc53e4079826a196426b807f01660414341809d019e03741d180790f020ba2056c0fb0286146402e863d1c35005604e84c08023004400a40698a5e0c345b74043827a050c0348043015a04e402e844f242d03160ad898a815b077407c813d00b6113c847406983ba06343ca816d03ba050c0c687890c7201a4056808b027a016c064815701f2147c3588a6d02f2050c6188121027a016c4cc844f051e0314093809900123eac7c78e911f6203dc0b48337018e3d220b6c18d0c72077403480ad0116068461881db027a016c2c880370626034c0ab80f902da147c358827102e609fc1228406831b01a4056808b03420c9c152855d0f4501a6056813d00b6077407c80690906423a034c1dd01f202b404581a1027a016c0a1855d0f4601a430b40ad827a016c0a180ad089e2d12056c1a7015a0772021c04321150276319809d0f41061e72a86af1ca5035e7da81651f8d00be06b802e805300a401740cf819e00ba0c2cfd9005d026e04d802e80c301840174133826600ba039c073005d060e0eb802e8047008c017407580ea00ba0bfc91d005d002e005802e82f344e401740db81b600ba06ac0d5005d043e087802e82330464017416d923600ba0b3c183005d039e073802e81b303640174087810e00ba0b1c217005d05767fb802e806300c40174159855600ba0abd14f005d054e44d802e82a34684017414b9e1e00ba0a3c919005d050e8ba802e827b43540174137a25e00ba09ac5d3005d04b62ea802e81f716e401740f98fe600ba078c5d9005d03ae281802e81c71fac01740dd8fee00ba058c5f7005d029e2f9802e810317c401740778bde00ba032c5bd005d016e2dd802e80ab47fc3578dd280a3014437a870715e637da028c05100aa3d447e480a71bd9015637791ff1be1005e01785bd07ba3fa4017802900aa038c00b8391005e0f7411e81af01f216842cb859d0b7a17d42fb90dd019d005e0178081002e00a402d915307ba317c03240698c6218e43d14065805e00a4031405b805e00a44a0802f0052038c02a822d0722016c03280dc802f00bc1ee85bd1fd20154034802f06a6015400b852101d6199c11a8783005e174c2af406381ba250202ac02f07ba16f47f4802f00c600a404084e5005e02c407d807700c6038c014805501e1040e0818c6f1b89040e0c581811ccd03ee017802901c6018c1c840b1805e00a44a0405580aa05b2031c02f07ba16f40318fe880cf03144cc4063805e02c40178fd9005e00a407d91450fe6018c0338237005e1e54075802901020aac0b34067805e0fec014823d010216f40d7806706c61e8c1d9853f0a72054c2f783b90b4a1364161406780ce056207dc02f00c600a44a0807701bb064c0784077805e00a41ee805d18bd018e01783fb00520f7411e81af01ba03ec0d980770f36054c096806309ba1ae203bc02f035e00a41ee80fb034601da07dc02f01ba0fec01485bd0b3a165c07d85410f2e226a07dc7ad076607848a2813506d618343c8878308c205e401740dd805e0fec01483dd0b7a06bc06e8077228a0ecc2cb836b0f2217da06ec02f04963fac1fd823d01ba165c07d8791113503ee01781af07ba0be43d680fb0b2e14dc14085bd0f3a1f543f980010d1610f4145861908b2190a07dc14302d503760178feb035e08f41fd83dd05f203ec06e86a30c7629b46b5827d0fa10376017823d07ba06bc1a4853704960a042de828b0c86040c86a802f07ba08f42de81af0bde03742d284d90d71040e017879d117e17ea07fd0dd005d03ee01785bd0c1a437422440b181621f42078c191093d038e312802e81c342a40079198819318ec22640c5826e268205fd1ff054e3752054cdd715e63df2051c4cd0116117490b81da813f47fc1508fb8811f023c6af91ff17b5023e57982a717bd023601781e7011e023404f89cb079227840ae89a1005e1fdc4cc80a31282159442781eb133a26a44bd808507aa2e541fb89e70bf626ec21184ef058a052a051c08f011a027c4e589e102ba268401787f7133224c41c7802f0d2e213c30d89a912420f5416c8ff1027a32544dd89e701e225ea04fc08d02ba268401787f70062027c0a880e32432050405180a913b2040c50840a9836e02fc0dc87d71c79028e04f802f0fee038c0a8874f13320afc4c6409f811a05740db812f092200bc01889a10fee266475283d5017e05043588e0d1d4e1f5c33c408d811a00bc070815d1342023c3fb899912f60f440b1802f23fa47644f383f50a6226ea047c15d005e1fdc0d1808f02ae284404f8983134200bc3fb899901460f4c1c5842107ea0f4429889c28147023c4e983c9013e260c0ab8a11134200bc3fb89990b6a06dc29886970fae07ac4e1885112822e54494892b126205444d880bf243221cc40882c50146067204fc02f0fee03ec3bc408f805e1fdc06280e1013e023c4a0409f805e031407081570fee02a44d081b70a4a05c409780ff133216d404f8697019227643eb8ea704e241348ae89b90d763aa2054c02f018a03844cc86e10a1a26440db884f0151031601787f7018a250403a8160818b03141c581510eba)) (q (ReplayFast.packedGroup 6 0x1c2778179011601bc014802f001203c46528c31026e00640ee80e7133a169c02d87d500ce01f460f904d11f213b48dc802b1342308c08987a30e9e256c4c989a303760102004c00709de05e402b40078052002403780070116008402e400988fa001e00480eb011601bc014800700b90026045806f0052002400e805d007211243068368803b00740148032803b137426f800900de0da432386f1231e267401481710032066c03a8053030e0074357801e80a73dcc7c18e551f0e3cfc7b48f81066e014c14e822b10ca219c478807080eb00bc13840718c4e1a1c8f987650d8d007e7b98f3b1eee3de408083371ff6007c46e8f7b040a011c7ba406f825600244ce405d9ee23df47b380c31d0100a60cb8018803b3d947b4801d1cfd006603f801900de1d8c07180290faa01ac017805d133a04944d080c50b9a01d4074897300e2259203ac99922fa07bc499405d889e0172037c05d005201ac04d812521e1017602e808b2449010e017804280af01ac878402980fe407c0788581073a015c03280291695015e07880df00d600bc173808b0342407c04c85811e3a01bc6438a0501950066035818521e2407c02b806b003207740d08481242d01ae06e806b133a0494096807f00ea054c046847512d501ae017806b01fa03741c7801480d700241c781a50aba033a034c0b303b900b64cc802d1341013e0598042806b046401a810b22c6407a025c05b016100be059802e807f01a42074033834e00e41a0402380fe02ec23090a90c1a421409c80990066008a017c0f903b9001e03f8069000d00b634b8002804f0ba41a882e6803f1bac05e400d823605aa001c003001a10a4055400d8cb20034013801f005e2f94077802d1b861e6c0d28114805f00b4001801f0cb2009c214800d0faa1e6c000811101de063c0aa402d8296007e00182a1004e020407d80650166000c214801f1bfe26644d0812712d602343f289ec804f000c01381651bdd009e1508002803f016c07591888007003401680a3004e000c02d812d01d6123c027802f007e029431a8659171a05dc51290b5003e034405b4003805a000c013cd791a9a18d41594003814600b4006806b09ae000c04f804b08b6035401390bd010603bc040879c8097003404f907d09be1374378840f01c202740564027801a027c83e84df09ae035402f90c1217a38d474f8f271cb63f5c76a80e50316012c1868026800701ac059802d1f6a196405c8941018e3b2c0168fb500c226742a9807b000501860d287930f360182063c4dd1f7602cc00680ef216a15540328081010a000c7e087bd00b202344b840b98322028a035c06b01462bcc7d6406b814600b4006806b0172035485e80a480d7028c016806b0173038405240ad9e4e396c7ea8f591fae3a7c0808ffd035101ae2c680a3005a003403580a595e63f1a035d0bd02d601aa051c02d001a37a46fa8be50c6a028c222844901f6003c8548a2509ae04f2051c63517ca003409680eb091e013c01f844b030605d41a1835e805b00348ff8de917ca0a9c6f7802d1bf603ac04fc53b025a135c859402d854e37bc5f2800d005a000c26d85551b8603ac83e8dcb09ae020c207915f133a36ec0c480f2810703ac26b855501aa4304091402d854e37bc3a080eb054e37bc5f2800d20fa372c0418525005a36ec04ec12d09ae457a041d07d1b9643046dd852f005901e6027810f007e112c308860d0292148a03bc0fb00b64462026c09f009901c609485fc808f03e4023405580aa3dcc1508dd680db26544d082cb131d011e023827106d2018e0048088808f011c09f880b00c6423c09c40638102011c06e87d50002018c03686b100e200a4878407184e2020a036c04704e2020403187d5000206c40774063834a018a023c79b00e201dc138807909be1f5400080dd01021ac4023809d03c601b44ce90f1024a06244a0406d89ae020403b879706da037407187d50002117408b815905ae05144d0838d070e256c876806c813b0664041c0ef029e2502023c693024642d407781b1036a06bc024814501a6128402340798f3601c43cb827106b6202c31d80db216a048a038c13900d22d12037c39d00dd01a607d813c8087268434b8998806f04c44a04011859625da004c0690012113c3574009889e01a4334805d00f2039c177804302fe07740bc80ad011605c405180110106485c04b903d1aae00dc0ab80f90242019c7488f8f001202743c4852f1f5d01a602e807901ce0bbc021817f03ba01a40388fab089e03e4033407180ba01e407382ef008605fc0ee8179015a120c90b809702ae1e5407c80671d223ebc297812080d3113c02e807901ce0bbc021817f02f202b40088083242e355c01b806901ae01c4252899880e33a6483c810480d305e4073804302fe00446ab81dd015a022c3ca80f9064e019c00480711d123e6c052806880e300241938991061201c203cc2ef015a022c0b881d300fa00cc01b80351862068406380b91d0e01e43578e8a8173051c2a680c90172438471140c98aba032403c8f908193032403cc55700f103260a380f6818f022c0e98035034230c4019814700fa028c01b82ef015a05c42ab903d0aba01e406380c901ee0272082c52d150503de2968121019f03743d2409d828e032406781471f6e047404e8f4a819f13fc08340c9819e) (q (ReplayFast.packedGroup 5 0x3401b800d01160e1c092806b000202cc00c80eb000a02ec230860d0122001c173904d21e1001600084dd01d60034045838d070e01ac26f80b30de200640028007003e016401c400780d602cc01d806d00a9001626e84d701d604b403584df01661bc4125840f000a001c1d583a3004e00240a08048800f03ec05981090b490016075840f0496137403584df01661bc429a8537000a00ec174802701da1c7413880b4800b01ac173806d000a001c4c88e83061a3e12000c00d0de200640158139011e00840b8802f00d604b4011802d00b6123c000801b09d6003c009861305ce007402889a0805b0064006802b007e04e2000c12d00b605d42478a550b4605743ea801b01b200046708012804704940114013801e16748908078801f004c00784431e1100860068036803711a4053400d80c6003403f8032801b00340ab800d09be05ec035817501660e141c580630032006c04a8557230213940398e3f009e000a00dc00d008a0e2c0358063029603ec0978122801b006c0318135003205d44a0800d0272029c0b38999211a01dc29d90c10006025409d84ab0219003600c80b302ea018c0428021005a0004006809500a6027a016c08501660162010c0590099006e0ba8019026a006c01081530a7500860178085012a0164006401b812e06140318085009a01ac01789a10fae031200cc01b011600bc00c401b8f3601a404480198f3605d4847802c801b003400c8088801b0034050801b00423f2c5798df8804347fc1538df28037006c0ba80e0801b0104010800d007a014c026800101d6010c04f907d013a015c8ff8dcf1c0203cc6de40579fb63cbc0798ea280a72fcc8ff8d84808703ac041840e807b0104010804d001a014c2a9899d026a469c01e835b00be000c02180eb0a75010e0298553009a021c02140539c0647fc7ee4043808647fc7008dcf1b7a0c6c06040439fb63cbc71b8ea304b60302020c021009a00040068103019a06240c0899d17e6020c3ce4021801a05f4020800f004242aa020c00d008605f402082a1004202cc006899d0aa601ec701404381d64662020c0b3001a01044ce855300f63f12020c00d1bd60604010c061128100360208ed301d601047698021001a3b5c0208ed3195e32c435791ff1d9a04cc6e2400d80823b4c021848b025a01bc006404380823b4c0108dc5195e32c41508ecd217a038407d8eea808313bc0ee400d811232bc6588dc5054247fc7668ed7001a040c4a04039809a00ce0238043000500ae0458088803f0b9c2018026803b02fc0544009906a0a1a003c07f000e00bc05f84dd23fe376c4d086eb0dc637740238dd8800f) (ReplayFast.packedGroup 4 0x1132a000c4a08005012e001c017807f00062504002899d134226640fe89211fe21f9465280f4800f0534002c0031282001427f400383ee000c00381f112b1001e0178009078a26843f2807f133207f449688130006057c01780fb081226840f881510f8e25e4003837506ae104c4ba80170021000e01789a100fe266434b800902e2002c0fb896b00ca000a005c1f7005e00343e389a100fe26640fe892d102624847f887e5078a002a006c00d02e207dc0078960801b05c400681f7001e05bc4b8400f805e03ec03f899913421a5c001c003023d00360178375134201fc4cc81fd125a204c3f283c50d2e05c41f381f708260b2c057812d01f6054c03f8002801307dc017807f1332268400483c50fca07f4490892d1fe2204c0f889590017002c4b183e106e6104c16580ae801700bc4d08031012625c44ce8c3d015d002603280ff02c1000e07f8047006a000a002c06b001600bc0c2807f00ca03fc0028029004a051a003c00707e20f944fa400792fa0f9c4c54001800e03f40004007825a03740a980fd01ba001c0178014800f00bc035800d01120374003804d02721d2c004400d825a03740254009825a03740b189a1011a1f5c4b84007800242f429d87a6800b011c0a080028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35756 : (runProg 6 (evenMask 217) (s35756,get4 s35756 0) p35756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h99 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have good : Claims4 f s35756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R Z4867 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1593 93),Z6048,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z6882,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3566,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1141,(R (R Z5079 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u99 Z1851 99),Z6228,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u124 Z2671 124),Z7230,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1311,(R (R Z5366 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u103 Z2057 103),Z6446,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2856,Z7511,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4775 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1443 124),Z5671,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2299 45),Z6666,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),Z7673,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z4910,Z954,Z954⟩,⟨(R Z1655 u80 80),Z6088,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z6981,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z257,Z3615,Z257,Z257⟩,⟨Z1175,Z5150,Z1175,Z1175⟩,⟨Z1931,Z6274,Z1931,Z1931⟩,⟨Z2763,Z7281,Z2763,Z2763⟩⟩,⟨⟨Z500,Z3873,Z500,Z500⟩,⟨Z1354,(R (R Z5397 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6486,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2875,Z7543,Z2875,Z2875⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),Z5775,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7724,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z4946 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z7054,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z298,Z3710,Z298,Z298⟩,⟨Z1199,Z5270,Z1199,Z1199⟩,⟨Z1965,Z6362,Z1965,Z1965⟩,⟨(R Z2810 u39 39),Z7340,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z533,(R (R (R (R Z4735 u8 8) u20 20) u72 72) u84 84),Z533,Z533⟩,⟨Z1382,Z5457,Z1382,Z1382⟩,⟨(R Z2183 u108 108),Z6532,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2895 49),Z7573,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z696,(R (R Z4817 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1502 29),Z5964,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z6771,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3234 u61 61),Z7762,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1118,Z5006,Z1118,Z1118⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6184,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2614 113),Z7174,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3795,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5341 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2013 103),Z6402,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2840,Z7394,Z2840,Z2840⟩⟩,⟨⟨Z556,(R (R Z4755 u8 8) u72 72),Z556,Z556⟩,⟨Z1407,Z5555,Z1407,Z1407⟩,⟨(R u44 Z2243 44),Z6608,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z2997 u126 126),Z7626,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4842 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z6008,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6836,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3274,Z7846,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z4872 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z6903,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3581,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1145,(R (R Z5084 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1860,Z6240,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z7240,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z482,Z3848,Z482,Z482⟩,⟨Z1322,(R (R Z5372 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u103 Z2062 103),Z6454,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2860,Z7520,Z2860,Z2860⟩⟩,⟨⟨Z579,(R (R Z4780 u8 8) u72 72),Z579,Z579⟩,⟨Z1451,Z5718,Z1451,Z1451⟩,⟨(R u109 Z2313 109),Z6674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3079 124),Z7679,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z4926,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1712,Z6096,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6989,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3632,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1181,Z5179,Z1181,Z1181⟩,⟨Z1939,Z6284,Z1939,Z1939⟩,⟨Z2776,Z7289,Z2776,Z2776⟩⟩,⟨⟨Z504,Z3877,Z504,Z504⟩,⟨Z1358,(R (R Z5404 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2145,Z6496,Z2145,Z2145⟩,⟨Z2879,Z7553,Z2879,Z2879⟩⟩,⟨⟨Z618,(R (R Z4801 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1490 93),Z5798,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6708,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7731,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z88,Z88⟩,⟨Z1095,Z4968,Z1095,Z1095⟩,⟨(R Z1761 u97 97),Z6146,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2576 49),Z7085,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3730,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1205,(R (R Z5314 u20 20) u84 84),Z1205,Z1205⟩,⟨Z1969,Z6372,Z1969,Z1969⟩,⟨(R u103 Z2816 103),Z7354,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z539,(R (R Z4739 u8 8) u72 72),Z539,Z539⟩,⟨Z1390,Z5469,Z1390,Z1390⟩,⟨Z2187,Z6548,Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z7589,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4825 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z5976,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6798,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3246,Z7804,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3503,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1122,Z5017,Z1122,Z1122⟩,⟨Z1831,Z6192,Z1831,Z1831⟩,⟨Z2628,Z7202,Z2628,Z2628⟩⟩,⟨⟨Z429,Z3811,Z429,Z429⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5346 u20 20) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6412,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2844,Z7491,Z2844,Z2844⟩⟩,⟨⟨Z561,(R (R Z4759 u8 8) u72 72),Z561,Z561⟩,⟨Z1411,Z5593,Z1411,Z1411⟩,⟨(R u44 Z2249 44),Z6616,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3020 u60 60),Z7637,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z776,(R (R Z4849 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1564 29),Z6016,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2452 44),Z6843,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z908 u17 17),(R (R Z4888 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u16 Z1626 16),Z6064,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2508 113),Z6946,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3589,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1154,Z5103,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z6248,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z7249,Z2731,Z2731⟩⟩,⟨⟨Z488,Z3853,Z488,Z488⟩,⟨Z1330,(R (R Z5377 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2070,Z6470,Z2070,Z2070⟩,⟨Z2866,Z7526,Z2866,Z2866⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R Z1460 u84 84),Z5734,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2317 109),Z6681,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3085 124),Z7691,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3386,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z4932,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),Z6106,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2549 113),Z7010,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3639,Z290,Z290⟩,⟨Z1187,(R (R Z5203 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1950,Z6292,Z1950,Z1950⟩,⟨(R Z2784 u126 126),Z7310,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,⟨Z1363,(R (R Z5414 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,⟨Z2884,Z7557,Z2884,Z2884⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4806 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5838,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6723,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7746,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1107,Z4979,Z1107,Z1107⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6154,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2588 49),Z7093,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3741,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1223 u20 20),(R (R Z5321 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1974,Z6384,Z1974,Z1974⟩,⟨(R u103 Z2821 103),Z7374,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z544,(R (R Z4744 u8 8) u72 72),Z544,Z544⟩,⟨Z1394,Z5480,Z1394,Z1394⟩,⟨(R u44 Z2196 44),Z6556,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u62 Z2953 62),Z7606,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z722,(R (R Z4829 u8 8) u72 72),Z722,Z722⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5984,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2398 45),Z6813,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3261,Z7811,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3528,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1131,Z5041,Z1131,Z1131⟩,⟨(R u44 Z1835 44),Z6204,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7207,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3821,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6428,Z2041,Z2041⟩,⟨Z2848,Z7501,Z2848,Z2848⟩⟩,⟨⟨Z565,(R (R Z4767 u8 8) u72 72),Z565,Z565⟩,⟨Z1416,Z5621,Z1416,Z1416⟩,⟨(R u44 Z2257 44),Z6624,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3024 u60 60),Z7644,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4854 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1569 29),Z6024,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2475,Z6859,Z2475,Z2475⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z4897 u8 8) u72 72),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1647,Z6080,Z1647,Z1647⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6953,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,Z5120,Z1161,Z1161⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨(R u62 Z2749 62),Z7266,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z496,Z3857,Z496,Z496⟩,⟨Z1348,(R (R Z5384 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6478,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,Z7530,Z2871,Z2871⟩⟩,⟨⟨Z594,(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84),Z594,Z594⟩,⟨(R u29 Z1477 29),Z5756,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6690,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3093 124),Z7707,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3413,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R (R Z4941 u20 20) u84 84),Z1042,Z1042⟩,⟨Z1750,Z6118,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z7027,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3689,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1195,Z5226,Z1195,Z1195⟩,⟨Z1957,Z6354,Z1957,Z1957⟩,⟨Z2792,Z7317,Z2792,Z2792⟩⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨Z2172,Z6520,Z2172,Z2172⟩,⟨Z2888,Z7564,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4813 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1498 93),Z5956,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6756,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7758,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,Z4986,Z1112,Z1112⟩,⟨(R u99 Z1801 99),Z6172,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7127,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z343,Z3767,Z343,Z343⟩,⟨Z1229,(R (R Z5334 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u103 Z2006 103),Z6392,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2830 103),Z7388,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z548,(R (R Z4751 u8 8) u72 72),Z548,Z548⟩,⟨Z1401,Z5525,Z1401,Z1401⟩,⟨(R u99 Z2232 99),Z6564,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u124 Z2976 124),Z7618,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z741,(R (R Z4837 u8 8) u72 72),Z741,Z741⟩,⟨(R u93 Z1531 93),Z5992,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6824,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u62 Z3267 62),Z7835,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3546,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1135,(R (R Z5074 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u99 Z1845 99),Z6216,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2660,Z7214,Z2660,Z2660⟩⟩,⟨⟨Z465,Z3825,Z465,Z465⟩,⟨(R u93 Z1293 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2051 u39 39),Z6436,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2852,Z7507,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4771 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5656,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6656,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3030 124),Z7650,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4861 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1583 93),Z6034,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2485 u80 80),Z6873,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4869 u8 8) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1594 93),Z6050,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),Z6883,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3572,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1142,(R (R Z5081 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u99 Z1854 99),Z6230,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2677 u84 84),Z7232,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z478,Z3842,Z478,Z478⟩,⟨Z1315,(R (R Z5367 u20 20) u84 84),Z1315,Z1315⟩,⟨(R u103 Z2058 103),Z6448,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2857,Z7512,Z2857,Z2857⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4777 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1445,Z5710,Z1445,Z1445⟩,⟨(R u45 Z2301 45),Z6668,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3035 124),Z7674,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z4911,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1656 u80 80),Z6090,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z6982,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3617,Z267,Z267⟩,⟨Z1177,Z5152,Z1177,Z1177⟩,⟨Z1935,Z6276,Z1935,Z1935⟩,⟨Z2764,Z7282,Z2764,Z2764⟩⟩,⟨⟨Z501,Z3874,Z501,Z501⟩,⟨Z1355,(R (R Z5399 u20 20) u84 84),Z1355,Z1355⟩,⟨(R Z2133 u97 97),Z6488,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2876,Z7544,Z2876,Z2876⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1487 93),Z5779,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6698,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7725,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z4947 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,Z6132,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z7082,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3725,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1200,Z5272,Z1200,Z1200⟩,⟨Z1966,Z6364,Z1966,Z1966⟩,⟨(R Z2811 u39 39),Z7342,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z534,(R (R Z4736 u8 8) u72 72),Z534,Z534⟩,⟨Z1383,Z5460,Z1383,Z1383⟩,⟨(R Z2184 u108 108),Z6538,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),Z7574,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z714,(R (R Z4819 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1503 29),Z5966,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6774,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3235 u61 61),Z7767,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3498,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1119,Z5008,Z1119,Z1119⟩,⟨Z1818,Z6186,Z1818,Z1818⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7180,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z406,Z3797,Z406,Z406⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5342 u20 20) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6404,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2841,Z7396,Z2841,Z2841⟩⟩,⟨⟨Z557,(R (R Z4756 u8 8) u72 72),Z557,Z557⟩,⟨Z1408,Z5571,Z1408,Z1408⟩,⟨(R u44 Z2244 44),Z6610,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2999,Z7629,Z2999,Z2999⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4844 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),Z6010,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6838,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u62 Z3278 62),Z7847,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z4875 u8 8) u72 72),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u16 Z1623 16),Z6058,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6911,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z194,Z3582,Z194,Z194⟩,⟨Z1146,(R (R Z5087 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1863,Z6242,Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z7242,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z3849,Z483,Z483⟩,⟨Z1323,(R (R Z5373 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u103 Z2064 103),Z6456,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2863,Z7521,Z2863,Z2863⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4783 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 Z1452 124),Z5721,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3080 124),Z7680,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z962 u17 17),Z4927,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1723,Z6098,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6991,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z3633,Z281,Z281⟩,⟨Z1183,(R (R Z5193 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1940,Z6286,Z1940,Z1940⟩,⟨(R Z2781 u126 126),Z7307,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z505,Z3878,Z505,Z505⟩,⟨Z1359,(R (R Z5407 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u44 Z2150 44),Z6502,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2880,Z7554,Z2880,Z2880⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4802 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z5803,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6712,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7742,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1098,Z4972,Z1098,Z1098⟩,⟨(R Z1762 u97 97),Z6148,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2577 49),Z7087,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3732,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1210,(R (R Z5317 u20 20) u84 84),Z1210,Z1210⟩,⟨Z1971,Z6378,Z1971,Z1971⟩,⟨Z2817,Z7357,Z2817,Z2817⟩⟩,⟨⟨Z541,(R (R Z4740 u8 8) u72 72),Z541,Z541⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨(R Z2188 u108 108),Z6550,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2934 113),Z7591,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4826 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5978,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2386 45),Z6801,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3258,Z7807,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨Z1124,Z5022,Z1124,Z1124⟩,⟨(R u44 Z1832 44),Z6194,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2649 u60 60),Z7203,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R (R Z5347 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6418,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2845,Z7493,Z2845,Z2845⟩⟩,⟨⟨Z562,(R (R Z4761 u8 8) u72 72),Z562,Z562⟩,⟨Z1412,Z5599,Z1412,Z1412⟩,⟨(R u44 Z2251 44),Z6618,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3021 u60 60),Z7638,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4850 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1566 29),Z6018,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6847,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4890 u8 8) u72 72),Z926,Z926⟩,⟨Z1628,Z6070,Z1628,Z1628⟩,⟨(R u113 Z2511 113),Z6947,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5106,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z6252,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z7251,Z2734,Z2734⟩⟩,⟨⟨Z489,Z3854,Z489,Z489⟩,⟨Z1342,(R (R Z5378 u20 20) u84 84),Z1342,Z1342⟩,⟨Z2073,Z6472,Z2073,Z2073⟩,⟨Z2867,Z7527,Z2867,Z2867⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1469 29),Z5743,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z6682,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3087 124),Z7692,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3405,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z4938 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z6108,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2550 113),Z7015,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3641,Z291,Z291⟩,⟨Z1190,(R (R Z5204 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨(R Z2785 u126 126),Z7312,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z510,Z3882,Z510,Z510⟩,⟨Z1365,Z5421,Z1365,Z1365⟩,⟨Z2161,Z6514,Z2161,Z2161⟩,⟨Z2885,Z7559,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4808 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5849,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6730,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7747,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3469,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6156,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2590 49),Z7108,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5328 u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,⟨(R u103 Z2823 103),Z7376,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z545,(R (R Z4745 u8 8) u72 72),Z545,Z545⟩,⟨Z1395,Z5490,Z1395,Z1395⟩,⟨(R u44 Z2199 44),Z6558,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u62 Z2965 62),Z7607,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z724,(R (R Z4831 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1527 93),Z5986,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6819,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z7816,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3531,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1132,Z5046,Z1132,Z1132⟩,⟨(R u44 Z1836 44),Z6210,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7209,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3822,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,Z6430,Z2042,Z2042⟩,⟨Z2849,Z7502,Z2849,Z2849⟩⟩,⟨⟨Z567,(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84),Z567,Z567⟩,⟨Z1419,Z5634,Z1419,Z1419⟩,⟨(R u44 Z2260 44),Z6626,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3026 124),Z7646,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4855 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1580 93),Z6026,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u108 108),Z6862,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3355,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z4900 u8 8) u72 72),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1650,Z6082,Z1650,Z1650⟩,⟨Z2522,Z6957,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,Z5122,Z1165,Z1165⟩,⟨Z1925,Z6264,Z1925,Z1925⟩,⟨Z2750,Z7269,Z2750,Z2750⟩⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,⟨Z1349,(R (R Z5385 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z6480,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,Z7540,Z2872,Z2872⟩⟩,⟨⟨Z599,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84),Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),Z5757,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3096 124),Z7709,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R Z4942 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z6122,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z7029,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3691,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1196,Z5231,Z1196,Z1196⟩,⟨Z1961,Z6356,Z1961,Z1961⟩,⟨Z2796,Z7318,Z2796,Z2796⟩⟩,⟨⟨Z524,Z3886,Z524,Z524⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨Z2179,Z6524,Z2179,Z2179⟩,⟨Z2889,Z7568,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4814 u8 8) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1499 93),Z5958,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6759,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,Z7759,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6178,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2605 113),Z7158,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3769,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1231,(R (R Z5336 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6396,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u103 Z2832 103),Z7389,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z550,(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84),Z550,Z550⟩,⟨Z1403,Z5533,Z1403,Z1403⟩,⟨(R u99 Z2233 99),Z6566,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u124 Z2986 124),Z7623,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z742,(R (R Z4838 u8 8) u72 72),Z742,Z742⟩,⟨(R u93 Z1532 93),Z5998,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6825,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u62 Z3268 62),Z7841,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨Z176,Z3547,Z176,Z176⟩,⟨Z1136,(R (R Z5075 u20 20) u84 84),Z1136,Z1136⟩,⟨(R u99 Z1847 99),Z6218,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u124 Z2662 124),Z7217,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z466,Z3826,Z466,Z466⟩,⟨(R Z1304 u81 81),(R (R Z5359 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6440,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2853,Z7508,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4772 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5666,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6658,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3031 124),Z7651,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4862 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1590 93),Z6036,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6875,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4870 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1595 93),Z6052,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2495 49),Z6887,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3574,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1143,(R (R Z5082 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1856,Z6232,Z1856,Z1856⟩,⟨Z2681,Z7233,Z2681,Z2681⟩⟩,⟨⟨Z480,Z3843,Z480,Z480⟩,⟨Z1318,(R (R Z5368 u20 20) u84 84),Z1318,Z1318⟩,⟨(R u103 Z2059 103),Z6450,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2858,Z7514,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4778 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1446 124),Z5713,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2305 45),Z6670,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3038,Z7675,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z4921 u20 20) u84 84),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1657 u80 80),Z6092,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2527 49),Z6984,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3619,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1179,Z5153,Z1179,Z1179⟩,⟨Z1936,Z6278,Z1936,Z1936⟩,⟨Z2772,Z7285,Z2772,Z2772⟩⟩,⟨⟨Z502,Z3875,Z502,Z502⟩,⟨Z1356,(R (R Z5402 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2136,Z6490,Z2136,Z2136⟩,⟨Z2877,Z7545,Z2877,Z2877⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4799 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5785,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6700,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7726,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z4948 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1759 u97 97),Z6138,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2574,Z7083,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨Z1201,Z5309,Z1201,Z1201⟩,⟨Z1967,Z6369,Z1967,Z1967⟩,⟨(R Z2812 u39 39),Z7348,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z536,(R (R Z4737 u8 8) u72 72),Z536,Z536⟩,⟨Z1386,Z5464,Z1386,Z1386⟩,⟨(R Z2185 u108 108),Z6540,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),Z7577,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z715,(R (R Z4821 u8 8) u72 72),Z715,Z715⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5968,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2381 u126 126),Z6778,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R Z3237 u61 61),Z7768,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1120,Z5011,Z1120,Z1120⟩,⟨(R u44 Z1829 44),Z6188,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),Z7183,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1251 u72 72),(R (R Z5343 u20 20) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6408,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2842,Z7489,Z2842,Z2842⟩⟩,⟨⟨Z559,(R (R Z4757 u8 8) u72 72),Z559,Z559⟩,⟨Z1409,Z5583,Z1409,Z1409⟩,⟨(R u44 Z2246 44),Z6612,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3011,Z7633,Z3011,Z3011⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4845 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z6012,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z6840,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u62 Z3279 62),Z7848,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3328,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4884 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1624,Z6060,Z1624,Z1624⟩,⟨(R u113 Z2506 113),Z6912,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3585,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1147,Z5089,Z1147,Z1147⟩,⟨(R Z1870 u108 108),Z6244,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),Z7243,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,Z3850,Z485,Z485⟩,⟨Z1327,(R (R Z5375 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2067,Z6462,Z2067,Z2067⟩,⟨Z2864,Z7523,Z2864,Z2864⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1455 124),Z5732,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3082 124),Z7686,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,Z4930,Z979,Z979⟩,⟨(R Z1733 u33 33),Z6100,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2531 49),Z6995,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z282,Z3635,Z282,Z282⟩,⟨Z1184,(R (R Z5194 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1943,Z6288,Z1943,Z1943⟩,⟨(R Z2782 u126 126),Z7308,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,⟨Z1360,(R (R Z5408 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u44 Z2151 44),Z6504,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2881,Z7555,Z2881,Z2881⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4803 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z5807,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6714,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7743,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,Z4974,Z1101,Z1101⟩,⟨(R Z1763 u97 97),Z6150,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2579 49),Z7089,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3733,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1216,(R (R Z5318 u20 20) u84 84),Z1216,Z1216⟩,⟨Z1972,Z6380,Z1972,Z1972⟩,⟨(R u103 Z2819 103),Z7361,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z542,(R (R Z4741 u8 8) u72 72),Z542,Z542⟩,⟨Z1392,Z5474,Z1392,Z1392⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,⟨Z2942,Z7592,Z2942,Z2942⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4827 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z5980,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6803,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3259,Z7809,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z150,Z3506,Z150,Z150⟩,⟨Z1125,Z5037,Z1125,Z1125⟩,⟨(R u44 Z1833 44),Z6196,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7204,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2027 103),Z6420,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2846,Z7495,Z2846,Z2846⟩⟩,⟨⟨Z563,(R (R Z4763 u8 8) u72 72),Z563,Z563⟩,⟨Z1413,Z5610,Z1413,Z1413⟩,⟨(R u44 Z2253 44),Z6620,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3022 u60 60),Z7639,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4852 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1567 29),Z6020,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6857,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R (R Z4893 u8 8) u72 72),Z927,Z927⟩,⟨Z1637,Z6072,Z1637,Z1637⟩,⟨(R u113 Z2512 113),Z6949,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,Z5111,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6254,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2742 62),Z7254,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z491,Z3855,Z491,Z491⟩,⟨Z1344,(R (R Z5381 u20 20) u84 84),Z1344,Z1344⟩,⟨(R Z2082 u72 72),Z6474,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2868,Z7528,Z2868,Z2868⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1470 29),Z5746,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6684,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3089 124),Z7694,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z4939 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1737 u33 33),Z6114,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2551 113),Z7022,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3675,Z292,Z292⟩,⟨Z1192,Z5208,Z1192,Z1192⟩,⟨Z1954,Z6352,Z1954,Z1954⟩,⟨(R Z2786 u126 126),Z7314,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z511,Z3883,Z511,Z511⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨Z2170,Z6516,Z2170,Z2170⟩,⟨Z2886,Z7560,Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4809 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5865,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6748,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7754,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3471,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1109,Z4984,Z1109,Z1109⟩,⟨(R u99 Z1799 99),Z6168,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2602 113),Z7112,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3763,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5330 u20 20) u84 84),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1976,Z6388,Z1976,Z1976⟩,⟨(R u103 Z2827 103),Z7383,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z546,(R (R Z4747 u8 8) u72 72),Z546,Z546⟩,⟨Z1396,Z5505,Z1396,Z1396⟩,⟨(R u99 Z2229 99),Z6560,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z2970 u60 60),Z7609,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4833 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1528 93),Z5988,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6821,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3264,Z7833,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3540,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1133,Z5053,Z1133,Z1133⟩,⟨Z1837,Z6212,Z1837,Z1837⟩,⟨(R (R Z2654 u20 20) u60 60),Z7211,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨(R u93 Z1287 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,Z6432,Z2044,Z2044⟩,⟨Z2850,Z7504,Z2850,Z2850⟩⟩,⟨⟨Z568,(R (R Z4769 u8 8) u72 72),Z568,Z568⟩,⟨Z1425,Z5653,Z1425,Z1425⟩,⟨(R (R u44 Z2263 44) u60 60),Z6628,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3028 124),Z7647,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4858 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1581 93),Z6028,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6869,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3357,Z35,Z35⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z4905 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1653 u80 80),Z6084,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),Z6958,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3613,Z244,Z244⟩,⟨Z1167,Z5131,Z1167,Z1167⟩,⟨Z1928,Z6270,Z1928,Z1928⟩,⟨(R u62 Z2754 62),Z7271,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z498,Z3866,Z498,Z498⟩,⟨Z1350,(R (R Z5386 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z6482,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2873,Z7541,Z2873,Z2873⟩⟩,⟨⟨Z605,(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84),Z605,Z605⟩,⟨(R u93 Z1484 93),Z5769,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6693,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7711,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3418,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z4943 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1752,Z6126,Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z7030,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3694,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1197,Z5234,Z1197,Z1197⟩,⟨Z1962,Z6358,Z1962,Z1962⟩,⟨Z2802,Z7319,Z2802,Z2802⟩⟩,⟨⟨Z525,(R (R Z4733 u8 8) u72 72),Z525,Z525⟩,⟨Z1377,Z5439,Z1377,Z1377⟩,⟨Z2180,Z6528,Z2180,Z2180⟩,⟨Z2891,Z7570,Z2891,Z2891⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z4815 u8 8) u72 72),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1500,Z5960,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6763,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3216,Z7760,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3493,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1116,Z5003,Z1116,Z1116⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6180,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2612 113),Z7163,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3793,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1236,(R (R Z5339 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6398,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2833 103),Z7390,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z551,(R (R Z4753 u8 8) u72 72),Z551,Z551⟩,⟨Z1404,Z5538,Z1404,Z1404⟩,⟨(R u99 Z2235 99),Z6568,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u124 Z2987 124),Z7624,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z750,(R (R Z4839 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1534 93),Z6000,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z6828,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3272,Z7842,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z182,Z3550,Z182,Z182⟩,⟨Z1137,(R (R Z5076 u20 20) u84 84),Z1137,Z1137⟩,⟨(R u99 Z1848 99),Z6220,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u124 Z2665 124),Z7221,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z471,Z3827,Z471,Z471⟩,⟨Z1307,(R (R Z5362 u20 20) u84 84),Z1307,Z1307⟩,⟨(R (R Z2053 u8 8) u39 39),Z6442,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2854,Z7509,Z2854,Z2854⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4773 u8 8) u72 72),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1440,Z5667,Z1440,Z1440⟩,⟨(R (R u44 Z2267 44) u60 60),Z6660,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3032 124),Z7661,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4863 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1591 93),Z6038,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6876,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,(R (R Z4871 u8 8) u72 72),Z883,Z883⟩,⟨Z1604,Z6054,Z1604,Z1604⟩,⟨(R u49 Z2496 49),Z6901,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3575,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1144,(R (R Z5083 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1857,Z6238,Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z7238,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z481,Z3847,Z481,Z481⟩,⟨Z1321,(R (R Z5369 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u103 Z2061 103),Z6452,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2859,Z7516,Z2859,Z2859⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4779 u8 8) u72 72),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u124 Z1449 124),Z5716,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6672,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3051,Z7676,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z4925,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1658 u80 80),Z6094,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),Z6987,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3620,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1180,Z5177,Z1180,Z1180⟩,⟨Z1937,Z6280,Z1937,Z1937⟩,⟨Z2773,Z7286,Z2773,Z2773⟩⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,⟨Z1357,(R (R Z5403 u20 20) u84 84),Z1357,Z1357⟩,⟨(R u44 Z2138 44),Z6494,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2878,Z7552,Z2878,Z2878⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4800 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5797,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7729,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3451,Z87,Z87⟩,⟨(R Z1091 u81 81),(R (R Z4951 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1760 u97 97),Z6140,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2575,Z7084,Z2575,Z2575⟩⟩,⟨⟨(R Z321 u8 8),Z3729,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,(R (R Z5313 u20 20) u84 84),Z1203,Z1203⟩,⟨Z1968,Z6370,Z1968,Z1968⟩,⟨(R Z2813 u39 39),Z7352,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z537,(R (R Z4738 u8 8) u72 72),Z537,Z537⟩,⟨Z1388,Z5466,Z1388,Z1388⟩,⟨(R Z2186 u108 108),Z6546,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2928 113),Z7587,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z716,(R (R Z4822 u8 8) u72 72),Z716,Z716⟩,⟨(R u29 Z1505 29),Z5974,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6794,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3242,Z7803,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3501,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1121,Z5014,Z1121,Z1121⟩,⟨Z1830,Z6190,Z1830,Z1830⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7187,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3800,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5345 u20 20) u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6410,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2843,Z7490,Z2843,Z2843⟩⟩,⟨⟨Z560,(R (R Z4758 u8 8) u72 72),Z560,Z560⟩,⟨Z1410,Z5591,Z1410,Z1410⟩,⟨(R u44 Z2247 44),Z6614,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3018,Z7635,Z3018,Z3018⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4848 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1557 29),Z6014,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6842,Z2435,Z2435⟩,⟨(R u62 Z3280 62),Z7850,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4885 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u16 Z1625 16),Z6062,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2507 113),Z6918,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3586,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6246,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2720 113),Z7247,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z486,Z3852,Z486,Z486⟩,⟨Z1329,(R (R Z5376 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2068,Z6464,Z2068,Z2068⟩,⟨Z2865,Z7525,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1458 124),Z5733,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3083 124),Z7689,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,Z4931,Z980,Z980⟩,⟨(R Z1734 u33 33),Z6104,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2532 49),Z6996,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3637,Z283,Z283⟩,⟨Z1186,(R (R Z5199 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1947,Z6290,Z1947,Z1947⟩,⟨Z2783,Z7309,Z2783,Z2783⟩⟩,⟨⟨Z508,Z3880,Z508,Z508⟩,⟨Z1362,(R (R Z5411 u20 20) u84 84),Z1362,Z1362⟩,⟨(R u44 Z2152 44),Z6510,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2882,Z7556,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4804 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5813,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6715,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 Z3169 62),Z7745,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,Z4975,Z1102,Z1102⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6152,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2586 49),Z7091,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3739,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5320 u20 20) u84 84),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1973,Z6382,Z1973,Z1973⟩,⟨Z2820,Z7372,Z2820,Z2820⟩⟩,⟨⟨Z543,(R (R Z4742 u8 8) u72 72),Z543,Z543⟩,⟨Z1393,Z5477,Z1393,Z1393⟩,⟨(R u44 Z2193 44),Z6554,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2946,Z7596,Z2946,Z2946⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4828 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5982,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2395 45),Z6805,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3260,Z7810,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3527,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1127,Z5038,Z1127,Z1127⟩,⟨Z1834,Z6202,Z1834,Z1834⟩,⟨(R Z2651 u20 20),Z7205,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z441 65),Z3818,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1260 29),(R (R Z5351 u20 20) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨Z2847,Z7496,Z2847,Z2847⟩⟩,⟨⟨Z564,(R (R Z4764 u8 8) u72 72),Z564,Z564⟩,⟨Z1414,Z5618,Z1414,Z1414⟩,⟨(R u44 Z2255 44),Z6622,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3023 u60 60),Z7642,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4853 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1568 29),Z6022,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2469,Z6858,Z2469,Z2469⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z4894 u8 8) u72 72),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1641,Z6078,Z1641,Z1641⟩,⟨(R u113 Z2515 113),Z6951,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1160,Z5114,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6256,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2748 62),Z7255,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z492,Z3856,Z492,Z492⟩,⟨Z1347,(R (R Z5383 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6476,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,Z7529,Z2869,Z2869⟩⟩,⟨⟨Z593,(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84),Z593,Z593⟩,⟨(R u29 Z1474 29),Z5749,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6688,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3091 124),Z7696,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z988 u81 81),(R (R Z4940 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1749,Z6116,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z7026,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z293,Z3677,Z293,Z293⟩,⟨Z1193,Z5223,Z1193,Z1193⟩,⟨Z1956,Z6353,Z1956,Z1956⟩,⟨Z2787,Z7315,Z2787,Z2787⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨Z2171,Z6518,Z2171,Z2171⟩,⟨Z2887,Z7563,Z2887,Z2887⟩⟩,⟨⟨Z671,(R (R Z4812 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1497 93),Z5954,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6753,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7757,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z4985,Z1111,Z1111⟩,⟨(R u99 Z1800 99),Z6170,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2603 113),Z7113,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3765,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5331 u20 20) u84 84),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6390,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u103 Z2829 103),Z7387,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z547,(R (R Z4750 u8 8) u72 72),Z547,Z547⟩,⟨Z1400,Z5521,Z1400,Z1400⟩,⟨(R u99 Z2230 99),Z6562,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 Z2975 124),Z7611,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z733 16),(R (R Z4834 u8 8) u72 72),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u93 Z1529 93),Z5990,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z6823,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u62 Z3266 62),Z7834,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3545,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1134,(R (R Z5073 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u44 Z1838 44),Z6214,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 Z2659 124),Z7213,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,⟨(R u93 Z1292 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,Z6434,Z2047,Z2047⟩,⟨Z2851,Z7506,Z2851,Z2851⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4770 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5654,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2264 44),Z6654,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u124 Z3029 124),Z7648,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4859 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1582 93),Z6030,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6870,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3359,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z934 u81 81),Z4908,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1654,Z6086,Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z6977,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3614,Z247,Z247⟩,⟨Z1172,Z5144,Z1172,Z1172⟩,⟨Z1930,Z6272,Z1930,Z1930⟩,⟨Z2757,Z7278,Z2757,Z2757⟩⟩,⟨⟨Z499,Z3868,Z499,Z499⟩,⟨Z1353,(R (R Z5389 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6484,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2874,Z7542,Z2874,Z2874⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z5770,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6694,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3100 124),Z7723,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z4945 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1753,Z6128,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z7039,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3696,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1198,Z5257,Z1198,Z1198⟩,⟨Z1963,Z6360,Z1963,Z1963⟩,⟨(R Z2808 u39 39),Z7338,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z531,(R (R Z4734 u8 8) u72 72),Z531,Z531⟩,⟨Z1380,Z5450,Z1380,Z1380⟩,⟨Z2182,Z6530,Z2182,Z2182⟩,⟨Z2892,Z7572,Z2892,Z2892⟩⟩,⟨⟨Z688,(R (R Z4816 u8 8) u72 72),Z688,Z688⟩,⟨(R u29 Z1501 29),Z5962,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6768,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3233 u61 61),Z7761,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1117,Z5005,Z1117,Z1117⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6182,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7165,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3794,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1242,(R (R Z5340 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6400,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2835,Z7391,Z2835,Z2835⟩⟩,⟨⟨Z555,(R (R Z4754 u8 8) u72 72),Z555,Z555⟩,⟨Z1406,Z5541,Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z6606,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2988 124),Z7625,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z767,(R (R Z4840 u8 8) u72 72),Z767,Z767⟩,⟨Z1553,Z6006,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6834,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3273,Z7844,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3564,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1140,(R (R Z5077 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u99 Z1850 99),Z6224,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u124 Z2668 124),Z7227,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨Z1309,(R (R Z5364 u20 20) u84 84),Z1309,Z1309⟩,⟨(R (R Z2055 u8 8) u39 39),Z6444,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2855,Z7510,Z2855,Z2855⟩⟩,⟨⟨Z573,(R (R Z4774 u8 8) u72 72),Z573,Z573⟩,⟨Z1442,Z5668,Z1442,Z1442⟩,⟨(R (R u44 Z2268 44) u60 60),Z6664,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3033 124),Z7662,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4864 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1592 93),Z6046,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z6877,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35756 ok35756)
