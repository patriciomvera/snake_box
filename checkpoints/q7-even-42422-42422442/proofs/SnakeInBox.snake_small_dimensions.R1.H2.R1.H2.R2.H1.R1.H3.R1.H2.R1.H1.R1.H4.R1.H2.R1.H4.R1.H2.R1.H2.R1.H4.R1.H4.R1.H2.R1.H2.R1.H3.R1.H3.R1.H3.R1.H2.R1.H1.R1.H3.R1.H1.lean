import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s26854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 6789149506826970382372) (lf 57349)) (node (lf 7181017131) (lf 1135030264486920288) (lf 7181017131) (lf 7181017131)) (node (lf 127557309112516) (lf 7527136367765052981292) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104127590605) (lf 882790749182656534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490004101) (lf 13087260688) (lf 1098979475960266808) (lf 13490004101)) (node (lf 105564995961004) (lf 1135017065582231568) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027423944) (lf 1008905279020580916) (lf 14027423944) (lf 14027423944)) (node (lf 9298276040562678857908) (lf 1130533264412213352) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46732801122309) (lf 123156241842216) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 1008892084881047580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 9298276011418640646208) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 7674485122781442850828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966579343) (lf 100066497904694) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 963857190132301854) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 96767426232328) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 7231952417295469838350) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3277173) (lf 8781478931584518651940) (lf 1335435)) (node (lf 97318390292621) (lf 918821190502694928) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 94566456344620) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040935654) (lf 16845668388) (lf 16040935654) (lf 16040935654))) (node (node (lf 42334217805837) (lf 107212853329948) (lf 107764488110136) (lf 42334217805837)) (node (lf 64324987412517) (lf 1135030259721961488) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433429) (lf 8265042165009354391606) (lf 7852433429) (lf 7852433429)) (node (lf 135805189939383) (lf 792711608869699592) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650327047) (lf 1116987276527599660) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953526455) (lf 864777994169024542) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 1117002667207360584) (lf 8389369885) (lf 8389369885)) (node (lf 8389402689) (lf 7231871351402665394188) (lf 8389402689) (lf 8389402689))) (node (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 954862082686615592) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 666609718919331852) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 8781713106670514438158) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 828759099599945766) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 918828887084204048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 900815588220796974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 138001058758712) (lf 16443662547) (lf 16443662547))) (node (node (lf 17043571204107) (lf 864780749256523806) (lf 129755526299716) (lf 17043571204107)) (node (lf 103915996881045) (lf 85770363011100) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376054807) (lf 7527172407557188288576) (lf 6376054807) (lf 6376054807)) (node (lf 8121131065) (lf 7674593206973476683784) (lf 8121131065) (lf 8121131065))) (node (node (lf 7896026205551422750854) (lf 1008913530592428078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007659) (lf 7822230222052832739358) (lf 1007659) (lf 1007659)) (node (lf 8523604055) (lf 1117009263874179150) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 107761535320076) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 1117004870861127756) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 105561572507688) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 698139315632504846) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 101165002326036) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 112163272884240) (lf 8560172046994641551398) (lf 10134560903)) (node (lf 105015240155279) (lf 954863182198259728) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 1135002772065714222) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641320661) (lf 16845930564) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44531361898505) (lf 89620801896478) (lf 135255768875116) (lf 44531361898505)) (node (lf 65424633159703) (lf 7527136358968959959068) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248956272712) (lf 963875879145553984) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1024123) (lf 9002839845076273135624) (lf 1024123) (lf 1024123))) (node (node (lf 10478020865789331144716) (lf 1008905283517022260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 9150485867354883948574) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 9150593984532266614870) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 6789140487533087719438) (lf 3293461) (lf 3293461))) (node (node (lf 1035927981061849222) (lf 963886874261880867) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 1135024762163740712) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080077512) (lf 698140415546802196) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391821) (lf 7674593214670058078230) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 8707610890496253411364) (lf 548871)) (node (lf 15772000427) (lf 136350381621368) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 8265006130714777223212) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598604) (lf 1098963531296833558) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5033287691) (lf 89620666974236) (lf 1098986073030033476) (lf 5033287691)) (node (lf 3691421747) (lf 1135019264605519888) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 954862085505450036) (lf 5839167571) (lf 5839167571)) (node (lf 66528440148023) (lf 1108013062084804712) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295408787) (lf 13087260712) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 954848891365916700) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 9298077857433082495048) (lf 1728667) (lf 1728667)) (node (lf 8523849793) (lf 6789068428839538032652) (lf 8523849793) (lf 8523849793))) (node (node (lf 1581215) (lf 918841539252813888) (lf 1581215) (lf 1581215)) (node (lf 16980091037) (lf 9298275992726942973982) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 882790748243132424) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 8781478919489890746382) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3449251) (lf 8560172045895129923620) (lf 1089541)) (node (lf 103915728511141) (lf 86869874556944) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 963864886713696300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 138000521805862) (lf 7449976937) (lf 7449976937))) (node (node (lf 112711552835723) (lf 1008895937198424092) (lf 8781532985775163473976) (lf 112711552835723)) (node (lf 64324987297813) (lf 7084261378811794538524) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 954863182198456374) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 8559964864919107715080) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10256777044238822162438) (lf 94568939765804) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184565) (lf 86869874638878) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 112158642389068) (lf 15101304989) (lf 15101304989)) (node (lf 794689) (lf 11812306956) (lf 794689) (lf 794689))) (node (node (lf 29140078370853) (lf 107215269642304) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 98964502642728) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 828747552983023628) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 6789140490831622602772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 89620801110032) (lf 1044931881714122790) (lf 11074183301)) (node (lf 61026049810447) (lf 900815587817930768) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 1008901980485697582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 138004279984232) (lf 16309182643) (lf 16309182643))) (node (node (lf 43433863553039) (lf 918823944785068062) (lf 9002947964452679057476) (lf 43433863553039)) (node (lf 6936804533563976614036) (lf 8264916049926136627228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122060220809366) (lf 8265042170506912530496) (lf 122060220809366) (lf 122060220809366)) (node (lf 991337) (lf 882802293115224072) (lf 991337) (lf 991337))) (node (node (lf 1220745) (lf 95668451393582) (lf 1220745) (lf 1220745)) (node (lf 1548459) (lf 7379517371482252951582) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1117015860944044110) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 134149814779916) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 112161125810252) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1135017065582231592) (lf 1663171) (lf 1663171)) (node (lf 7047274537) (lf 96767426281486) (lf 7047274537) (lf 7047274537)) (node (lf 3375425) (lf 107762072190996) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 116559171977232) (lf 129753513033766) (lf 11208417415)) (node (lf 105015105872015) (lf 900825483422728208) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412305) (lf 7527136372163099492404) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028053) (lf 1107993270875504708) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1225023080250851340) (lf 95668450738216) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 105561572622400) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 114358336749576) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 98966986276916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 7896125284738862252062) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1135024762298269782) (lf 1925349) (lf 1925349)) (node (lf 3326231) (lf 6789149494732342476814) (lf 3326231) (lf 3326231))) (node (node (lf 57727112241189) (lf 1135023665269669972) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 123153758814248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726091) (lf 828743703551475732) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 936845489583292438) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1044931881579905060) (lf 1204357)) (node (lf 24741897609229) (lf 138546921832515) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 7527172396562072010796) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 96768030105636) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 819744752848519196) (lf 15973351534) (lf 13624270987)) (node (lf 12282388627) (lf 123151745400848) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1116991672091082804) (lf 16309215443) (lf 16309215443)) (node (lf 113039213253971786519593046) (lf 5534653800828964536328) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14295408773) (lf 864785697394393132) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 9150593952646429409308) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 1135017065582280776) (lf 1810525) (lf 1810525)) (node (lf 1040481) (lf 792723703766220812) (lf 1040481) (lf 1040481))) (node (node (lf 1843357) (lf 954868685058244672) (lf 1843357) (lf 1843357)) (node (lf 4362592287) (lf 1008900880973791272) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1044920334828765192) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 127552879132686) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 114360215797796) (lf 2483134469)) (node (lf 130304812916909) (lf 105557411561488) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871693) (lf 1116987274044571692) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944145) (lf 11141341222) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552966797) (lf 89620667678748) (lf 129754720993336) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 9150296715071022415900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364932) (lf 8265096208204882935862) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147509) (lf 7231862342004387381256) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429642899) (lf 819750800632234030) (lf 14429642899) (lf 14429642899)) (node (lf 499755) (lf 8264916051025648255006) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 9150548943038434689100) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 1098975075497836556) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044227608610) (lf 109964249645128) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592313) (lf 1116992771199516712) (lf 4362592313) (lf 4362592313)) (node (lf 7986815079) (lf 936833944040112140) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 8707601874500905631764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 95668450738192) (lf 7231952430489609371686) (lf 1105927)) (node (lf 11142328842320922066958) (lf 95665967710224) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322848423588720623630) (lf 954858786970566702) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727597867061) (lf 1044936279022436408) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938911367) (lf 963877533244899358) (lf 130855843250256) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272597) (lf 918839882334961728) (lf 6510272597) (lf 6510272597)) (node (lf 136905775554745) (lf 1071953477465128968) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 864790095440904244) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 7527136360068471586846) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 136347898544206) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 6051198666989325418510) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120682653817520134) (lf 116561319460942) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 112158642372648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751456828358694338600) (lf 10403037198) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178821) (lf 134150351650836) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133315338247) (lf 123158389325840) (lf 8560226090190170095654) (lf 40133315338247)) (node (lf 8781505959783715651750) (lf 963875879145439248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395921) (lf 8265006135112823734324) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641074869) (lf 15838961772) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12013707411) (lf 105564055535656) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 7527172387765978988572) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 954868682575216704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664527069) (lf 134149546344456) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414155484147122316) (lf 918834390481076278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 1008893184392675358) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1135043453995942008) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 8560036925811680657422) (lf 3473693) (lf 3473693))) (node (node (lf 31338833158153) (lf 116556688949315) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899512329) (lf 8264925065921484406828) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 1044920335634071572) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 8560172038198548529174) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 7231952429390097743908) (lf 1204359)) (node (lf 11068532857727317475340) (lf 900805692213133328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 7896125292435443646508) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 882795697320525860) (lf 8523735119) (lf 8523735119))) (node (node (lf 15944059559947) (lf 918823944650850332) (lf 1071971072335528016) (lf 15944059559947)) (node (lf 31339638579237) (lf 116556688949264) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933445) (lf 8265006136212335362102) (lf 5704933445) (lf 5704933445)) (node (lf 136905775440087) (lf 7674476113383164837896) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7822230220957683957892) (lf 954857689941966892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11511308769138242388008) (lf 1116978477951549468) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6241820749) (lf 9150593976835685220424) (lf 6241820749) (lf 6241820749)) (node (lf 8389599329) (lf 8781388846397831544844) (lf 8389599329) (lf 8389599329))) (node (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 1008901980485435432) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 1130537656016338952) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 135249460641806) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 134151425392676) (lf 4630814725)) (node (lf 130304812884109) (lf 136347495235600) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 8264961095818015064110) (lf 130306155323533) (lf 130306155323533)) (node (lf 860241) (lf 1071947981182058534) (lf 860241) (lf 860241))) (node (node (lf 918828892453707914) (lf 774708756708950046) (lf 8781587028970692018232) (lf 918828892453707914)) (node (lf 134702322573461) (lf 864776894657396764) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 9298167919530025418806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147449) (lf 8781388844198808289288) (lf 8121147449) (lf 8121147449))) (node (node (lf 12282159239) (lf 954858789453594670) (lf 12282159239) (lf 12282159239)) (node (lf 1007679) (lf 783713201815928862) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 9298276018015710412876) (lf 6510338135) (lf 6510338135)) (node (lf 3318163) (lf 8560117989505461846028) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 112155421147203) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559225) (lf 954868679756480552) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 1130533258238197772) (lf 16040927463) (lf 16040927463)) (node (lf 3211577) (lf 8560036929110215540756) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1543626759) (lf 105557613084688) (lf 8707691956389057855526) (lf 1543626759)) (node (lf 97318524510351) (lf 954862082686615568) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 9298167915131978907694) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582258228) (lf 1130534360702631992) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 95668115988614) (lf 1116999920575774750) (lf 134155988795496) (lf 95668115988614)) (node (lf 65424767508519) (lf 810733703289798684) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510256201) (lf 9150503900445091135552) (lf 6510256201) (lf 6510256201)) (node (lf 136905708437688) (lf 7674674271766769500168) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302683) (lf 954862087988478004) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 8265006123018195828766) (lf 1466523) (lf 1466523)) (node (lf 15101321425) (lf 1008922873220038740) (lf 15101321425) (lf 15101321425)) (node (lf 3522833) (lf 82472901722126) (lf 3522833) (lf 3522833))) (node (node (lf 127005875298439) (lf 138551552344142) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747322053) (lf 1117009263874179112) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355080093924) (lf 1130533258372415502) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293509) (lf 7674584207470803320854) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152082650513412) (lf 138546787147792) (lf 936849889374634040) (lf 9740205152082650513412)) (node (lf 8781505959233624260750) (lf 105561572507664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 900818889976905780) (lf 6510223377) (lf 6510223377)) (node (lf 9298276040563618513076) (lf 16375832692) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161436819) (lf 10939383848) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 7896125283639350624284) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 963875881829974080) (lf 2056413) (lf 2056413)) (node (lf 1139548161054572732) (lf 9003074032256896827400) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551960965571011592206) (lf 1008906383028650038) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 8265096195010743402526) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 698140414741495816) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 11812323342) (lf 3408159) (lf 3408159))) (node (node (lf 10920940896786378440740) (lf 117656200593443) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107132035269) (lf 810742499382820908) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 1107970730417373204) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277145) (lf 130851950936086) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 7231871364596804927524) (lf 90119)) (node (lf 90068884478223274941366282) (lf 123156242088032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699776136) (lf 864785691690139692) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104127590573) (lf 10403102742) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109960357789828) (lf 734173611149213724) (lf 1107986675215024184) (lf 109960357789828)) (node (lf 12886352046) (lf 109959619084304) (lf 12886352046) (lf 12886352046)) (node (lf 15034097868) (lf 98964502855732) (lf 15034097868) (lf 15034097868)) (node (lf 2023543) (lf 1071984265065775208) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 136350381572136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 1116978477548552220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1116998269160849472) (lf 1826971) (lf 1826971)) (node (lf 8523849849) (lf 8559928838321111941132) (lf 8523849849) (lf 8523849849))) (node (node (lf 8191210140077751713934) (lf 900825483422728227) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 9150593953745941037086) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 138000521560072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 101164599672846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3309941) (lf 9002839860469435924516) (lf 1597579)) (node (lf 130304007577771) (lf 1008893184392282128) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 8265096202707324796972) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 1044925283906158628) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81000834017446539126980612) (lf 954852741669879836) (lf 7674728341350577111096) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 123153758814224) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9150485880549023481910) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117028513516142806) (lf 7674485120582419595272) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 47832447049751) (lf 1116999921515298860) (lf 47832447049751) (lf 47832447049751)) (node (lf 136902151184567) (lf 900806791724859422) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1135017065716875336) (lf 15101305045) (lf 15101305045)) (node (lf 991329) (lf 9002758782482003574796) (lf 991329) (lf 991329))) (node (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 1008905279020367912) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 738675560435449868) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 82473304375316) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 89620666875920) (lf 882802295128490022) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1008900880973791248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 8265042160611307880494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 1441947) (lf 16443662515) (lf 16443662515))) (node (node (lf 17043571204103) (lf 864777994370547742) (lf 130855037943876) (lf 17043571204103)) (node (lf 134702859460773) (lf 7084324429206577840156) (lf 134702859460773) (lf 134702859460773)) (node (lf 7986667543) (lf 900825483825446976) (lf 7986667543) (lf 7986667543)) (node (lf 8121131113) (lf 8560036922513145774088) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237141) (lf 1116988376039227438) (lf 1237141) (lf 1237141)) (node (lf 94905178124558540946620442) (lf 8264952079822667284510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 116556688949326) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 7674728317161321299980) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284114751620) (lf 1135019267223158860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 109956397858856) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 738675560569667598) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 8560117993903508357140) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208302727) (lf 10939383824) (lf 9002893904764476096550) (lf 11208302727)) (node (lf 131404458762415) (lf 1008906378532012048) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465225) (lf 7822239241346715402292) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320629) (lf 1044942876092203076) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44531361882121) (lf 86869874860062) (lf 134156391448686) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 864776895597117468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248956256328) (lf 1008911876090347584) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 1040507) (lf 107761266884616) (lf 1040507) (lf 1040507))) (node (node (lf 10478164980977407000588) (lf 1008913530995081268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 9298059819944828796958) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 9298167937122211463254) (lf 942183) (lf 942183)) (node (lf 3162391) (lf 90169483231246) (lf 3162391) (lf 3162391))) (node (node (lf 8486322024707295297670) (lf 1008922875703066708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 117656200593448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 747682760227078164) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 8560036930209727168534) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 828759099465728036) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 136347898544195) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 9150449846254446313516) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413930598572) (lf 1107970730551590934) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 13960085584) (lf 9597722763)) (node (lf 12282405043) (lf 112158642372624) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 9150593965840568942644) (lf 14430150867) (lf 14430150867)) (node (lf 69826975260727) (lf 1130534364192292972) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99516339626131) (lf 783720904101576748) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136309) (lf 8265105201110486532124) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056395) (lf 918844283602698312) (lf 2056395) (lf 2056395)) (node (lf 1040505) (lf 7674512144379207122956) (lf 1040505) (lf 1040505))) (node (node (lf 1843359) (lf 105564055650368) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 1116979577463177246) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 10402988040) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 9002839848374808018958) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 8707745998485074772004) (lf 1409359877)) (node (lf 97318390243469) (lf 94560953106448) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 9150593961442522431532) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 828753601303609382) (lf 909421) (lf 909421))) (node (node (lf 95118293049477) (lf 1008913529384468508) (lf 9002893914660080746552) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 7526983236581629083676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 1008906378532208694) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117028512710705334) (lf 6125057697579801018376) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777044239291965446) (lf 94566456254508) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622837) (lf 7084324430306089467934) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 8265096220299510841420) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 936845488912203788) (lf 3162371) (lf 3162371))) (node (node (lf 24741763391493) (lf 918844280247222307) (lf 24741763391493) (lf 24741763391493)) (node (lf 12819226783) (lf 900819985864507432) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041038983332) (lf 882790748511567884) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 7231862348601457147924) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 10939072528) (lf 1062946280223637542) (lf 13221666949)) (node (lf 61026049777679) (lf 918829986595848208) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 95665967972398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 882806692436803640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603750411) (lf 918841536971112478) (lf 9003083072441500418116) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 774704906270769180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 9150485886046581620800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991289) (lf 11812274184) (lf 991289) (lf 991289))) (node (node (lf 1515669) (lf 95665967882286) (lf 1515669) (lf 1515669)) (node (lf 1548443) (lf 8264961087021922041886) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1135030259721961550) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 135249326424076) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 112158642372675) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 109959619084328) (lf 1728707) (lf 1728707)) (node (lf 7047258153) (lf 828747553117241358) (lf 7047258153) (lf 7047258153)) (node (lf 3408193) (lf 7674728321559367811092) (lf 3408193) (lf 3408193)))) (node (node (node (lf 747680011046158471) (lf 117660831105040) (lf 130853024677926) (lf 747680011046158471)) (node (lf 131403384938639) (lf 918839882200645648) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 864790089736650804) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 16846028880) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1225023080250851336) (lf 107214061027368) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802102669479) (lf 9150449837458353291292) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 8265096213702441074752) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 127552476479496) (lf 2072701) (lf 2072701))) (node (node (lf 10537312397) (lf 98964502765620) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 8265060166213724373022) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 9298276029010826690656) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7231871352502177021966) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174537) (lf 1135023662652096579) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 1135043453861691432) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 882790749048438804) (lf 15906726059) (lf 15906726059)) (node (lf 3408207) (lf 1107982275423682582) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1062946280089419812) (lf 1335429)) (node (lf 59926403915789) (lf 138551552360572) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 8265042159511796252716) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 138000521789476) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13624500363) (lf 864780749122306076) (lf 16376004724) (lf 13624500363)) (node (lf 16308953267) (lf 136347495546896) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1135006070600597556) (lf 14430134419) (lf 14430134419)) (node (lf 113038991888536552793096246) (lf 792710509358055432) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295670933) (lf 918841537910636588) (lf 14295670933) (lf 14295670933)) (node (lf 35737953542185) (lf 9298167905236374257692) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 109959619133512) (lf 6510321749) (lf 6510321749)) (node (lf 1040449) (lf 6789140486433576091660) (lf 1040449) (lf 1040449))) (node (node (lf 1843393) (lf 954868679756505152) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 1135001672419213352) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 1130533257969762312) (lf 7852564517) (lf 7852564517)) (node (lf 3375405) (lf 129751902421006) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 127554355527716) (lf 4630618117)) (node (lf 130304007577741) (lf 112155286634512) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 1135001672554086444) (lf 121510062301381) (lf 121510062301381)) (node (lf 909393) (lf 16845684774) (lf 909393) (lf 909393))) (node (node (lf 774704907278172292) (lf 107212853723164) (lf 134152767569976) (lf 774704907278172292)) (node (lf 101716973740197) (lf 9297870667660967264284) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 9150548930943806783542) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440393785) (lf 90169080578056) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671546503) (lf 864786796906020910) (lf 10671546503) (lf 10671546503)) (node (lf 516147) (lf 9297933719155262193694) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 963882478899740748) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 7231952416195958210572) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 954873077803057187) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 900825483422728232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 936825696562053132) (lf 7047274535) (lf 7047274535)) (node (lf 3408183) (lf 792724803814735892) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006706695) (lf 98966985670672) (lf 101166210285606) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 819754091852234768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920481182758551566) (lf 8265105211006091182126) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 66528305913909) (lf 1130531062167699512) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 783713206178758790) (lf 1008895937332641822) (lf 135253889826896) (lf 783713206178758790)) (node (lf 1499191) (lf 7822230220953321111580) (lf 1499191) (lf 1499191)) (node (lf 5839167561) (lf 7822338327135587500096) (lf 5839167561) (lf 5839167561)) (node (lf 136905775456441) (lf 1098975075229401096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 237595) (lf 918833290969448500) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 864777995108745246) (lf 1564827) (lf 1564827)) (node (lf 6510321745) (lf 138546921832526) (lf 6510321745) (lf 6510321745)) (node (lf 3408145) (lf 6789068429939049660430) (lf 3408145) (lf 3408145))) (node (node (lf 88859811120685952352403462) (lf 117660831105102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 123151745400872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 16845488142) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 9002947938064399990804) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541129293829) (lf 136350381572112) (lf 9076843010646034153510) (lf 22541129293829)) (node (lf 8781442908838841073806) (lf 1008911876090232848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448785) (lf 9298023803242437673012) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461493) (lf 16846258284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 107215269134376) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 7822320292945868685340) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 8265105220901695832128) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 135249057988616) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 100066497511478) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 1134993975838097438) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 698134917183275016) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 8781397854696597929998) (lf 3490077) (lf 3490077))) (node (node (lf 57728185999397) (lf 116561319805012) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047094345) (lf 783720901618548780) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 1130531059751780372) (lf 8389501005) (lf 8389501005)) (node (lf 3539285) (lf 114359276273686) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 101166076067876) (lf 1335431)) (node (lf 11068532865973856059404) (lf 1008892084880637968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388921925) (lf 8265060173910305767468) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 11006148635) (lf 8523735087) (lf 8523735087))) (node (node (lf 24740957921293) (lf 918820090991370268) (lf 1107999869354557520) (lf 24740957921293)) (node (lf 31339638579221) (lf 1008923970718318608) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933397) (lf 9298023804341949300790) (lf 5704933397) (lf 5704933397)) (node (lf 136905775440055) (lf 8781280757807751200776) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1237015) (lf 963864884028997667) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 1134992876461064220) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 9298167929425630068808) (lf 6241820701) (lf 6241820701)) (node (lf 8389599297) (lf 9076536751577721241612) (lf 8389599297) (lf 8389599297))) (node (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 95665967710248) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1107970729612066824) (lf 15638241477) (lf 15638241477)) (node (lf 3506477) (lf 8560226076996030562318) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 135250937036836) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 8456044560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 8265006131814288850990) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657385143260479568) (lf 1098969578946330662) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7527046286980775231620) (lf 783715955963707422) (lf 8781695115361749106744) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 918820090991149084) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653250196) (lf 1008906380545622070) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147497) (lf 792724803009429512) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429642887) (lf 1008901980485435427) (lf 14429642887) (lf 14429642887)) (node (lf 417835) (lf 8264925058224903012382) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1117004866230616140) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 8707691942095406694412) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 112163272900684) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559217) (lf 1008911876090232872) (lf 12953559217) (lf 12953559217)) (node (lf 16577798375) (lf 1071941932861472780) (lf 16577798375) (lf 16577798375)) (node (lf 3277113) (lf 828759098391986196) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617368583) (lf 107215269134352) (lf 8781478932684030279718) (lf 2617368583)) (node (lf 105015240155303) (lf 1008905279020367888) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 1008901982499110958) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434528969722038816768052) (lf 1130537659237564472) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 783713206178758790) (lf 1134996726899245086) (lf 135255500439656) (lf 783713206178758790)) (node (lf 65424767508503) (lf 8264961085922410414108) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967253) (lf 9298077853035035983936) (lf 8120967253) (lf 8120967253)) (node (lf 1121531563521933496) (lf 8560117987306438590472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269907) (lf 954870335466537012) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 9150449838557864919070) (lf 2056371) (lf 2056371)) (node (lf 15101305041) (lf 9298276022413756923988) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 7674521152677973508110) (lf 3178773) (lf 3178773))) (node (node (lf 819750800901554310) (lf 10939777102) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 1135023662652096552) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 1071941932995690510) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342661) (lf 8560027923010472411158) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152083120300038) (lf 138551552344080) (lf 1044936280431722552) (lf 9740205152083120300038)) (node (lf 106114751783085) (lf 918844280247222288) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 8265060178308352278580) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298276040563618382004) (lf 16846323828) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7748434236364146507923) (lf 13086867496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8265060165114212745244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 9150593972437638709312) (lf 1810587) (lf 1810587)) (node (lf 1139548160517701820) (lf 9003083039456151584776) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960982613777399830) (lf 1008913531129298998) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 954849990877544478) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 738675560167014408) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 936845489046421518) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 117656200593475) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 8264961094718503436332) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 747682760361295894) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293529) (lf 134150485868566) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 91270471270436) (lf 155655)) (node (lf 11745468587) (lf 123158389571680) (lf 11745468587) (lf 11745468587)) (node (lf 127556839309448) (lf 7822284272944942678060) (lf 127556839309448) (lf 127556839309448)) (node (lf 130307497500845) (lf 16845553686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1138699) (lf 711654507528044572) (lf 13154779204) (lf 1138699)) (node (lf 12886352044) (lf 112155421147152) (lf 12886352044) (lf 12886352044)) (node (lf 15034097864) (lf 8265096207105371308084) (lf 15034097864) (lf 15034097864)) (node (lf 69827109511255) (lf 1099005862830047336) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10182981059645083369476) (lf 138549404860456) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 85770363322396) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1135012667670364224) (lf 1728715) (lf 1728715)) (node (lf 1040509) (lf 6051198665889813790732) (lf 1040509) (lf 1040509))) (node (node (lf 1302685) (lf 900827140743299136) (lf 1302685) (lf 1302685)) (node (lf 12684992669) (lf 9298167906335885885470) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 828747552714588168) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 7674674275065304383502) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3211639) (lf 9076626836764408348708) (lf 1335443)) (node (lf 95119232770189) (lf 1116979577059786768) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 954857687458938924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040935598) (lf 1071946881670430756) (lf 16040935598) (lf 16040935598))) (node (node (lf 81000834017453136196747268) (lf 954870333855924252) (lf 8560172056890246201400) (lf 81000834017453136196747268)) (node (lf 64325255864357) (lf 136347898544144) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 900819989488533558) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1117028513516142774) (lf 8559928836122088685576) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10256632915856606773254) (lf 1135001675037114412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 1008893184392364062) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 1008918473160114252) (lf 15101305037) (lf 15101305037)) (node (lf 991297) (lf 828759097855115276) (lf 991297) (lf 991297))) (node (node (lf 1466531) (lf 105564056043584) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1116991671687872552) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 747682759690207244) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 6125057704176870785044) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074117765) (lf 85766403489808) (lf 11812519974) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 1135001672419213328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 900815591442022446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 2056368) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603766799) (lf 878307491057238046) (lf 134153572876356) (lf 25840603766799)) (node (lf 134702859460757) (lf 7379472334386467536924) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164759) (lf 7822320312737077985344) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077753) (lf 8707610875103090622472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237129) (lf 1135002774548742190) (lf 1237129) (lf 1237129)) (node (lf 1564861) (lf 810734802801426462) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1117010363385823310) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 114358605185036) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682161262724) (lf 1135019264605519939) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 1008916274136809512) (lf 680003) (lf 680003)) (node (lf 1108016365787996326) (lf 747682759824424974) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3506491) (lf 8781478922788425629716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 5235040272) (lf 114360350015526) (lf 10134610055)) (node (lf 131403519221903) (lf 1116992771199516688) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523123217) (lf 8264961099116549947444) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664576181) (lf 1071964473856475204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224988445433233416) (lf 107212987940894) (lf 135255903092846) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1116998268757852224) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 8707745983091911983112) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606868) (lf 1116991674574110772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 900806795349000222) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 1008923972731666518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211543) (lf 8560027918612425900046) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174565) (lf 1008922877850550356) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 1117015860944044072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960523) (lf 96766956363796) (lf 7449960523) (lf 7449960523)) (node (lf 3490125) (lf 828759098526203926) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 882802294994272292) (lf 1106053)) (node (lf 15772016811) (lf 136352529105016) (lf 15772016811) (lf 15772016811)) (node (lf 5167996939) (lf 9298023798844391161900) (lf 5167996939) (lf 5167996939)) (node (lf 1067481769849749676) (lf 747687708499165220) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624254603) (lf 783715955829489692) (lf 15570698344) (lf 13624254603)) (node (lf 12148170899) (lf 116553870327824) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 9298167918430513791028) (lf 16309199059) (lf 16309199059)) (node (lf 69826975162423) (lf 1099009161364930670) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12147990677) (lf 810742501865848876) (lf 12147990677) (lf 12147990677)) (node (lf 35737953558569) (lf 9150548916650155622428) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 1008916274136858696) (lf 1663131) (lf 1663131)) (node (lf 8523817057) (lf 82472767504396) (lf 8523817057) (lf 8523817057))) (node (node (lf 15101075615) (lf 105558351306816) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 1134993975972691998) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 16845438984) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 107761669537806) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 8781532974780047196196) (lf 2483101701)) (node (lf 130304007577765) (lf 98959536488464) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 9298167914032467279916) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976913) (lf 1130504672680280102) (lf 7449976913) (lf 7449976913))) (node (node (lf 112710479093893) (lf 1116999920441557020) (lf 9076680890955053170744) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 7895918118056491204636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1135007169977630774) (lf 121510330671253) (lf 121510330671253)) (node (lf 1112522164304265398) (lf 792723703497785352) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10671546515) (lf 107213927465004) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 7527046288075924013086) (lf 16711688377) (lf 16711688377)) (node (lf 16980353237) (lf 954875279644983372) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 1044931879969292300) (lf 3187075) (lf 3187075))) (node (node (lf 29140078338053) (lf 918844288233209928) (lf 29140078338053) (lf 29140078338053)) (node (lf 864796144030826654) (lf 100060793061416) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 10403020812) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 90169885884436) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 13086556176) (lf 1098975077242667046) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 95662746484752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028331806735) (lf 8265096203806836424750) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 12349300792) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 954852741804097566) (lf 127557308317776) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 8264925057125391384604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254360342678) (lf 9298059838636526469184) (lf 135254360342678) (lf 135254360342678)) (node (lf 8121032761) (lf 936845488643768328) (lf 8121032761) (lf 8121032761))) (node (node (lf 1515657) (lf 107214061682734) (lf 1515657) (lf 1515657)) (node (lf 2056381) (lf 819742002056183838) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 123153758814286) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 8560226075896518934540) (lf 3244301) (lf 3244301))) (node (node (lf 88858040197222780681601030) (lf 112163273293900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 1008918473160097832) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 828740405016592398) (lf 8121032745) (lf 8121032745)) (node (lf 3473729) (lf 127553281785876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 123156241842192) (lf 134151559610406) (lf 1122313)) (node (lf 131404458745999) (lf 105558351282192) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448841) (lf 7822284277342989189172) (lf 5436448841) (lf 5436448841)) (node (lf 136905641205973) (lf 15570526312) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1225023080250834952) (lf 100066497314856) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802102669463) (lf 9298023790048298139676) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 9150539929242110165056) (lf 1007711) (lf 1007711)) (node (lf 8389566573) (lf 129751499767816) (lf 8389566573) (lf 8389566573))) (node (node (lf 12684861581) (lf 107214464335924) (lf 12684861581) (lf 12684861581)) (node (lf 4094074909) (lf 9150503881753393463326) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 1117015861346893920) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 91268994875406) (lf 3391773) (lf 3391773))) (node (node (lf 57728185999399) (lf 1135023667417153620) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436416069) (lf 136347898544168) (lf 5436416069) (lf 5436416069)) (node (lf 15772246187) (lf 10403086356) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 101165136543766) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 1098975077108449316) (lf 1597573)) (node (lf 11068316684945203691532) (lf 85764591550480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 900814491930394668) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 828752501791981604) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 864776894858919964) (lf 16510222454) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 8456355856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 7379562420672666271798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775538391) (lf 6789032397843495747592) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99516339626117) (lf 94568939372588) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279119913) (lf 1008892086894460956) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321741) (lf 8265096218100487585864) (lf 6510321741) (lf 6510321741)) (node (lf 8523620417) (lf 90169349013516) (lf 8523620417) (lf 8523620417))) (node (node (lf 123158188507292) (lf 1008911876090232867) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 94566456066088) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 1130534357481406472) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 130851414065166) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 129753378816036) (lf 2483200005)) (node (lf 130304812884133) (lf 5234819088) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 8264952088618760306734) (lf 130306155323589) (lf 130306155323589)) (node (lf 893033) (lf 1044926383417786406) (lf 893033) (lf 893033))) (node (node (lf 918820095354028164) (lf 89620801191966) (lf 135252279214136) (lf 918820095354028164)) (node (lf 99517816152213) (lf 711654511487467548) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 963870384271835190) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147497) (lf 8560027915313891016712) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282224791) (lf 918829992434565166) (lf 12282224791) (lf 12282224791)) (node (lf 516139) (lf 774706005782396958) (lf 516139) (lf 516139)) (node (lf 16980353181) (lf 9150593979034708475980) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 101164465455116) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 109964250038344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 918839882200645672) (lf 12953575609) (lf 12953575609)) (node (lf 7986864231) (lf 1044920335097200652) (lf 7986864231) (lf 7986864231)) (node (lf 3424567) (lf 6789149498030877360148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 100066497314832) (lf 7674674288259443916838) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 864790088797028368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929465358) (lf 963865986225324078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329169461) (lf 1130533261190987832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86871016292486) (lf 1008913529518686238) (lf 129757942218856) (lf 86871016292486)) (node (lf 31339772796967) (lf 7896017197248293535772) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272585) (lf 7896125303430559924288) (lf 6510272585) (lf 6510272585)) (node (lf 136905641238713) (lf 7231952413996934955016) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 253979) (lf 98966985883700) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 7822284265248361283614) (lf 2056383) (lf 2056383)) (node (lf 794717) (lf 9150593983432754987092) (lf 794717) (lf 794717)) (node (lf 3457297) (lf 81373390077966) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 136352529055822) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 136347495546920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899593) (lf 936833944174329870) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 792723704437309462) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926016521) (lf 136352529055760) (lf 882806693846089784) (lf 40134926016521)) (node (lf 8781505959783715651726) (lf 1116998268757737488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223433) (lf 864790092957876276) (lf 6510223433) (lf 6510223433)) (node (lf 139104664330421) (lf 15973179502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 112161125400616) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8265042150715703230492) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 9150548936441364922432) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 8781695088973470040072) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 34636696838159) (lf 954863187500105782) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107741) (lf 86869874950174) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 698136016694919176) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 9002758783581515202574) (lf 3522845) (lf 3522845))) (node (node (lf 57727112224777) (lf 1117010366271782998) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416009) (lf 7084360466799689891884) (lf 5436416009) (lf 5436416009)) (node (lf 8389500973) (lf 1071941933398343700) (lf 8389500973) (lf 8389500973)) (node (lf 3178841) (lf 127553416003606) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 8560118002699601379364) (lf 1597575)) (node (lf 11068532865973856010252) (lf 85770362912784) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710733) (lf 918828890439909420) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 11007123492) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 89620667285532) (lf 1071984266475061352) (lf 42333143965709)) (node (lf 64325255864371) (lf 117656200593424) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433477) (lf 864791192469504054) (lf 7852433477) (lf 7852433477)) (node (lf 136905775308983) (lf 6051171642093026263048) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650327059) (lf 963877534184423468) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 783713199668396062) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1008916276150272072) (lf 8389369933) (lf 8389369933)) (node (lf 1024097) (lf 792724803277864972) (lf 1024097) (lf 1024097))) (node (node (lf 417827) (lf 1116998271643877440) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 864790088797028392) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 698136016963354636) (lf 15638241445) (lf 15638241445)) (node (lf 3522861) (lf 8781587005880947834894) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 9076843009546522525732) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 864785690750451728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 9298023799943902789678) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 101166881374235) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828892453707908) (lf 810737553727979550) (lf 114362363281476) (lf 918828892453707908)) (node (lf 101716973625493) (lf 1008892084880736284) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1116992771602710582) (lf 1761367) (lf 1761367)) (node (lf 8121147449) (lf 6789149491433807593480) (lf 8121147449) (lf 8121147449))) (node (node (lf 14429905047) (lf 1008901984982138926) (lf 14429905047) (lf 14429905047)) (node (lf 417819) (lf 783713205037154334) (lf 417819) (lf 417819)) (node (lf 6510338079) (lf 1135019264740130892) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 9002839847275296391180) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565637) (lf 954875282128011340) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953526449) (lf 1116998268757737512) (lf 12953526449) (lf 12953526449)) (node (lf 15638257831) (lf 1098963530625744908) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 11812372500) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 109964249595920) (lf 9002839861568947552294) (lf 2617434119)) (node (lf 97318524477583) (lf 98964502642704) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465229) (lf 9298276001523035996206) (lf 5436465229) (lf 5436465229)) (node (lf 112434676557187076642734132) (lf 1130538758749208632) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9346855575561) (lf 1134993975838007326) (lf 130857722298476) (lf 9346855575561)) (node (lf 30239992635415) (lf 819740902544556060) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549291054145634376) (lf 918839885556187200) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905708339384) (lf 8707691939896383438856) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1269899) (lf 963869287243235380) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9298023791147809767454) (lf 1400987) (lf 1400987)) (node (lf 123709958095056) (lf 1117009264277127252) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195157) (lf 6125057700878335901710) (lf 3195157) (lf 3195157))) (node (node (lf 1035927981531652258) (lf 8456355907) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 116556688949288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117020816129425608) (lf 1130534357884059662) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162443) (lf 792724803948953622) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152083120300036) (lf 10939777040) (lf 1062950678941237304) (lf 9740205152083120300036)) (node (lf 105564995961004) (lf 109956397858832) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329734856) (lf 918833288486420532) (lf 123159329734856) (lf 123159329734856)) (node (lf 9150688575524852891828) (lf 16510050422) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1220629) (lf 116559171977256) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 918820094346887196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 9298167925027583557696) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 792711609138135052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399822) (lf 1116992774085738550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 8265105202209998159902) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 747682759421771784) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 1044931880103510030) (lf 3490079) (lf 3490079))) (node (node (lf 3154485291) (lf 1117015863829921888) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 819749698637578284) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 1130494776001740822) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342681) (lf 135249997512726) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 8560036937906308562980) (lf 286727)) (node (lf 11611234443) (lf 1135043456478969976) (lf 11611234443) (lf 11611234443)) (node (lf 127557309112456) (lf 7896071249239915102252) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104127393965) (lf 1044920335768289302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739467) (lf 878288799225069596) (lf 1062957276011003972) (lf 1006739467)) (node (lf 1466419) (lf 1008918473160097808) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150539922645040398388) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 1130537662458789992) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147925139) (lf 10939777064) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 8265096193911231774748) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 9150503904843137646664) (lf 2056403) (lf 2056403)) (node (lf 8523849825) (lf 792714907673067532) (lf 8523849825) (lf 8523849825))) (node (node (lf 15100797085) (lf 918839888039215168) (lf 15100797085) (lf 15100797085)) (node (lf 16980091053) (lf 1008893186406088734) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 1130504670667014152) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8560117990604973473806) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 107763145932836) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 1134993975837704208) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 9150548925446248644652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040902830) (lf 96768164585510) (lf 16040902830) (lf 16040902830))) (node (node (lf 95118293049483) (lf 963856087935901724) (lf 8707746009480191049784) (lf 95118293049483)) (node (lf 64325255864341) (lf 138546921832464) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 8265060179407863906358) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516011702) (lf 792714907404632072) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10256777044239291965458) (lf 1135001672419401772) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953526453) (lf 1116979577059868702) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 1117004865827618892) (lf 16980386013) (lf 16980386013)) (node (lf 8120967233) (lf 882802293383659532) (lf 8120967233) (lf 8120967233))) (node (node (lf 1351717) (lf 105561572532288) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1135006070465789992) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 96766419492876) (lf 16443547813) (lf 16443547813)) (node (lf 3375413) (lf 792723704303091732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 107212852920336) (lf 936845490657034278) (lf 13221601413)) (node (lf 1433647) (lf 94566456066064) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 8265060175009817395246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 127555161251944) (lf 16577880243) (lf 16577880243))) (node (node (lf 43432789811215) (lf 900827138461597726) (lf 135253084520516) (lf 43432789811215)) (node (lf 134702322458773) (lf 7895981168451274506268) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254830145746) (lf 7896107289032050409536) (lf 135254830145746) (lf 135254830145746)) (node (lf 8121131065) (lf 828759097586679816) (lf 8121131065) (lf 8121131065))) (node (node (lf 1515671) (lf 1135002771931029550) (lf 1515671) (lf 1515671)) (node (lf 1548467) (lf 7084369466302363254814) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 117656200593486) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 127552744914956) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 1135019269370642508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1117002666804314152) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1130494775464869902) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 9076626827968315326484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 13086867472) (lf 127554489745446) (lf 11208351879)) (node (lf 96218744414351) (lf 100064014286864) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223439) (lf 7379562419573154644020) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028069) (lf 1098986071620747332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389073414974177288) (lf 94568939094056) (lf 135256305746036) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 7896071240443822080028) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 1135012667535769664) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 9002893888271801679880) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 1135006073083625524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 918821190637289502) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1117010363788755030) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 792724803412082702) (lf 3277079) (lf 3277079))) (node (node (lf 22542605918217) (lf 1117009266760155220) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 1135030259721961512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 828747553519894548) (lf 16040960235) (lf 16040960235)) (node (lf 3539277) (lf 11812388886) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 11812503588) (lf 1138821)) (node (lf 1417261) (lf 138549404876924) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 864785694911365164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930401964) (lf 96768029392923) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11476787339) (lf 810737553593761820) (lf 15839133804) (lf 11476787339)) (node (lf 16308936883) (lf 117653516173328) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1008905281033994292) (lf 14295916691) (lf 14295916691)) (node (lf 69826975031351) (lf 1108016360619688046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147925125) (lf 819749701120606252) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023607) (lf 963856090620674076) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956932425629850) (lf 1117002666804363336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523817025) (lf 6125057699778824273932) (lf 8523817025) (lf 8523817025))) (node (node (lf 1581213) (lf 107215269249088) (lf 1581213) (lf 1581213)) (node (lf 4362592303) (lf 918828887084204072) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 936833943771676680) (lf 7315693605) (lf 7315693605)) (node (lf 3424553) (lf 114358739402766) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 9002893903664964468772) (lf 4630585349)) (node (lf 103915728511117) (lf 100059182333968) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 1008900882987483180) (lf 130305886871749) (lf 130305886871749)) (node (lf 909417) (lf 882796796832153638) (lf 909417) (lf 909417))) (node (node (lf 112711552835717) (lf 1134992876326379548) (lf 127555697705016) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 8264852999531353325596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 100064014483510) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 6789140484234552836104) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 810743601377476654) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 7895981169550786134046) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 8265105227498765598796) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 1062946278478807052) (lf 3195139) (lf 3195139))) (node (node (lf 55528894341157) (lf 109956397858883) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 1008906378532012072) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 16845471756) (lf 7449944167) (lf 7449944167)) (node (lf 3506485) (lf 8560027921910960783380) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7231862348606289805445) (lf 94568939094032) (lf 1107982276497424422) (lf 7231862348606289805445)) (node (lf 11142328850567594852390) (lf 1008901980485435408) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879407095882) (lf 9298113871936450363438) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 68727597867093) (lf 16845832248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938911371) (lf 963857187447529502) (lf 129756331606096) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 783712105525526556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254830145686) (lf 900825487046672448) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775554793) (lf 1044931879700856840) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101165137297544) (lf 819754099167117364) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564851) (lf 7379562407478526738462) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 1135043453861691470) (lf 14967038111) (lf 14967038111)) (node (lf 3293453) (lf 8781695091172493295628) (lf 3293453) (lf 3293453))) (node (node (lf 88859811084653856798556166) (lf 116559171977294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1117004865827602472) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 882790748645785614) (lf 7047028777) (lf 7047028777)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 123151745310736) (lf 135251071254566) (lf 22541129293831)) (node (lf 7010555477762724118670) (lf 954868679756480528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 7896071253637961613364) (lf 6510223437) (lf 6510223437)) (node (lf 136905641205941) (lf 16846225512) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1543675923) (lf 107214597963816) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 864776898818342940) (lf 100617327796375) (lf 100617327796375)) (node (lf 614427) (lf 9298113881832055013440) (lf 614427) (lf 614427)) (node (lf 114852565098911132447113276) (lf 130851011411976) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386137229) (lf 864791194952532022) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 918821193858514974) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 1135030259856408672) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 7674593210272011567118) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241161) (lf 116559172321364) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028805) (lf 138546921832488) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023324234301610) (lf 16845537300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539279) (lf 107762206408726) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1107982276363206692) (lf 1138823)) (node (lf 11068532865973856059428) (lf 864776894657298448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1053954476615417994) (lf 7822338316140471222316) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960527) (lf 1130504672546062372) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 878307490923020316) (lf 1044949474571255888) (lf 1155085)) (node (lf 1482805) (lf 1008922871206674448) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 864791189248278582) (lf 1744981) (lf 1744981)) (node (lf 136905775538359) (lf 76974940848136) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117110136348821) (lf 94563235029036) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511308765289750364200) (lf 9298275991627431346204) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510321693) (lf 9150548940839411433544) (lf 6510321693) (lf 6510321693)) (node (lf 1024121) (lf 8707601870102859120652) (lf 1024121) (lf 1024121))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 95662746484776) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 1098963530357309448) (lf 15906709733) (lf 15906709733)) (node (lf 3440941) (lf 134149948997646) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 130852890460196) (lf 4630683653)) (node (lf 130303739076749) (lf 123151745089552) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 810743598894448686) (lf 114912724033677) (lf 114912724033677)) (node (lf 893009) (lf 1130533259983028262) (lf 893009) (lf 893009))) (node (node (lf 918828891447050372) (lf 107212987236382) (lf 8560226100085774745656) (lf 918828891447050372)) (node (lf 134702322573477) (lf 774704900767809564) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 9150593966940080570422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 991351) (lf 8707601867903835865096) (lf 991351) (lf 991351))) (node (node (lf 14429708439) (lf 107214061289518) (lf 14429708439) (lf 14429708439)) (node (lf 516123) (lf 7379481342685233922078) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 1008918475173527628) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 7674674273965792755724) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 112161125417036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575601) (lf 105558351282216) (lf 12953575601) (lf 12953575601)) (node (lf 7986798631) (lf 1130531059214909452) (lf 7986798631) (lf 7986798631)) (node (lf 3178809) (lf 91269397528596) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617319431) (lf 105564055535632) (lf 8560118003799113007142) (lf 2617319431)) (node (lf 97318524510375) (lf 98961281417232) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920488879407095822) (lf 9150593962542034059310) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 112434676557187077582389300) (lf 1071957876786708536) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 95668115988618) (lf 1116982328389730334) (lf 130857453863016) (lf 95668115988618)) (node (lf 31339772698647) (lf 8264952078723155656732) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885321) (lf 8265060184905422045248) (lf 8120885321) (lf 8120885321)) (node (lf 1121531563521933496) (lf 101164197019656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286299) (lf 107214463942708) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 7896071241543333707806) (lf 1466539) (lf 1466539)) (node (lf 794705) (lf 9298167936022699835476) (lf 794705) (lf 794705)) (node (lf 3490065) (lf 7674512145478718750734) (lf 3490065) (lf 3490065))) (node (node (lf 127005875364007) (lf 138546787237955) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 8456355880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020816129425608) (lf 1044920335231418382) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260741) (lf 90170020102166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205138888510980100) (lf 138549404860432) (lf 12349472824) (lf 9740205138888510980100)) (node (lf 8781505959783715618958) (lf 1135012667535654928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 7822320306140008218676) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513108) (lf 16846274670) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 112163272884264) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 900805695837372444) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 9298122889031309770816) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703804) (lf 9076842994153359736840) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551816850382935736334) (lf 963877534855512118) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 7896161313535881281566) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 698139315229851656) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 828759097989333006) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999369) (lf 1135024764781297750) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028745) (lf 8264952087519248678956) (lf 7047028745) (lf 7047028745)) (node (lf 7315497005) (lf 1098963531162615828) (lf 7315497005) (lf 7315497005)) (node (lf 3211609) (lf 129752439291926) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 8707691955289546227748) (lf 1204363)) (node (lf 97318390292645) (lf 864777994168942608) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 1008900880974069804) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 11006861348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 42334217707533) (lf 85767142006812) (lf 1108016362028974190) (lf 42334217707533)) (node (lf 29140480991253) (lf 1117015860944044048) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 900819986267308086) (lf 5704818709) (lf 5704818709)) (node (lf 135805995245751) (lf 6124958618387998687240) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371475) (lf 1008900885470511148) (lf 47830836371475) (lf 47830836371475)) (node (lf 136901614297269) (lf 819741997224230942) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241755165) (lf 9298276015816687157320) (lf 6241755165) (lf 6241755165)) (node (lf 1024065) (lf 6789149493632830849036) (lf 1024065) (lf 1024065))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 900818886352863272) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 698139315498287116) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 8781695092272004923406) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 9076897052742051069988) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 900814488306286608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 864786794422992942) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 101166882185272) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 819744752982736926) (lf 127556503011396) (lf 1171471)) (node (lf 134702591025317) (lf 1116978477548240924) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151127) (lf 1135007170112225334) (lf 5839151127) (lf 5839151127)) (node (lf 991349) (lf 91268592222216) (lf 991349) (lf 991349))) (node (node (lf 118209782210711) (lf 1008901980485607470) (lf 118209782210711) (lf 118209782210711)) (node (lf 352283) (lf 7084360459103108497438) (lf 352283) (lf 352283)) (node (lf 6376054863) (lf 1008922871206674510) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 9076626823570268815372) (lf 3514795) (lf 3514795))) (node (node (lf 810742502000967812) (lf 1008918477656555596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 869299194305118384) (lf 1135012667535654952) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 1107970729880502284) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 936845489449074708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 112155286855696) (lf 107763280150566) (lf 9597689991)) (node (lf 131403519221927) (lf 864791188308672528) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523155985) (lf 1116988373556199470) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028083) (lf 13154607172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361898509) (lf 1135014319085289502) (lf 134156257230956) (lf 44531361898509)) (node (lf 65424633258023) (lf 7379562406379015110684) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549304248285167688) (lf 954868679756595264) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905574121656) (lf 8781478916191355863048) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1286173) (lf 963877534721294388) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 864777998329970718) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1135023662786642004) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 792723703900438542) (lf 3277077) (lf 3277077))) (node (node (lf 1035923583015338118) (lf 13087260750) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377247941) (lf 1117010363385823272) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355080093896) (lf 1098963530759962638) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375437) (lf 91269531746326) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13490004103) (lf 8456265744) (lf 1071957878195994680) (lf 13490004103)) (node (lf 11879694508) (lf 1008916274136809488) (lf 11879694508) (lf 11879694508)) (node (lf 123159329734856) (lf 954862082686828596) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298262528114529304756) (lf 16846340214) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801187861) (lf 117660831105064) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 963856087936253980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1008911878103760960) (lf 1827019) (lf 1827019)) (node (lf 8523800687) (lf 6789041407241773760524) (lf 8523800687) (lf 8523800687))) (node (node (lf 10671546511) (lf 1135007172595253302) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 9150548917749667250206) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 1130494775062216712) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 1071953477867782158) (lf 3522847) (lf 3522847))) (node (node (lf 3020251147) (lf 1135030262339436640) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035209) (lf 7379562415175108132908) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900154029) (lf 1130504671606538262) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359067) (lf 792724804888477732) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p26854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35439e800f1fd20fe423f855909093fa684890771f7a391472181a100a24234003900f0b522ec40f081c3038a170c87e82b70db53f8600f80d49f7314ac22342c38b4a013411482c3038d204e11481c28f77078c3dc45af800a00042d78316801316540048001093e0a8c1ea913b062d10ce40c87ba80070b4c02a805700a601440018f591fce10cc7ef400385a6038c02b805300a2000c7c7908b20ca10ce12e8f5a8007015c02988131eda372402b8813208a000c82f805700a63db4132906b086615647f090690c52419c1fc848488670b4c028805700a63db40bf80d5003e0504007873d04ca41ac1e38e331c6211fc8338433091618a47dc906888ff0f1c1fc859b08fe0f9c245850e9f270adc161836090270b4c02881a103b6000c02988131f1a3de4029825f1f263e527ecc06f00e2014c026804b1ec6001c7aa4f9383420b4c037807100a601440a181471eaa3e0c0f085670ae216f47c886291f2610d4306822d1ec6001e1518006902709741358fd88b5f04143ae87b8800f001c00085af0d9a162c4094fd980064214848817f03420b4c02880d50e7a003c00f8141228a3914721908d1fb210cc2ac8629211e3f8621a8482886710cc2874fd9878e122c314908f1f73168421a83e88867156c219848288ff156c219847e9bbb168421d83e88ebb20b43ae48238e72208a6edcddd1bb6143a409c5d1036a078c40940a58b5201341f2400380060b4c02a805700a202947ef8f5b8342076a052c143028e37240524733893e001400087328f071fdc0f1c82d0f050296037807100ae014c0288f6d1eaa3e0c0d081e3093e17042de8f95014a3e427abc4bd09bd37260bf80d6972b18fc3544af380de01c402980510342097c12e8f951eaa3e0c24f80a5228a3e4204ac15d0129205624f80a48ff3096c12b8360814b002400085890b5e1b343fc400380062054052818b09052056071805700a6422c7c7825d20c91fe62e8911907a91d3603684028e67137c89187f7105a02743ae8102814b0294399805300ae01547ac825d1fbd1cce05280030286051c24185510322156c2ac8481079a0b4c02b805300da0144399807100ae014488b826504ba035439e906b1f6e38cc829801f093e143c3658141225a1314245809d20de1bfc58440a580060b4c038805500a601445ca874d08fe3f9c2a881910ab615640a181471ef239147de80a501aa1cf4287849f013a007c579848b02811fb640a87d590321fe23a6c2d3229d1cf604880d4861f0a9c643400385a6038c02a805700a6000c39e830f0e9a05fc7c7474d9eb609747f0430f861e3fa239ec18b090a0f3402a805700da01448ad83cd00ae014c036805102fe1cce8a68f6c861f05fc7bc400388321cf41e680e300e2025c02a805300a2000c107809b0e6615440c885250e9a110c282841301aa3d6c0a181471eae12cc7c2849f15ca0c3c896474d88f62b7c3898af68e670b4c03887ec80071cf40718097000614941e6806f00e2014c0288dc908f62ecc3898bca814b41dc7de86cb093e44b2001c4190e7a0f3416980e300e2025c02a805700da01440048003000206540ab815f0a6602943a687330faa0f4c2ca8fb9070a05c40a1915522ba112c1168fd8a2bb12148add14d1fbd455602a8fe69f7306540af87ed8832015414287ed229e12126e4c443082603547c74b93893e3ee239ec06f0e7a2e4a5cad1171b912e4e02a8193172a0e8c5c9837922aa0efa8acc53d0a8e307a5c9d15906fa064c5c8871d1725456602a8193172a45548abc3a3077d45560a38fe6972b09ec5c887111729454e2289151a2521dea8a7c3cd00ae01b40289045229b068420291458b7a07827dfc1a103c11cf60c4914501c601bc04d873d22991fb6004800500023fa40a18fbf093e040c89b83d08e7b063c0c9805300aa453c0aa854902ee1dec39e87ed0e222c0430c8456a29f063c0c98711155d45360c78ac0a297179c310514580de45141c683991781452638e8b5ca28f170c0f0514583120e5c1cc8b28a287062c0c88aa8a28314ac259513f83122aba89ec189166144ee3e9882d0f7144e6292847b08851fa641d87e8a26f1f5c3afc8190ebd44d631f8676a267149422151318a4e0e0c897c6e50df544b6004800109c6447c1e8512b905a1f4a894c73d0fd91e564198794a237446c5af818f1569449e3ec88070f0d44962988448a21f0de48875123801200041e8912189be447e3e9882d0fed446e0c4911aa23b1eac414876ea237061457751198fa620b4409511782b2057406a45e18b76175a2efc5df0ace178288ac5730af21882889c5670ad2188240ec73d103944461ab82788eb3068c0d283608e83139c3ac84550e821fba887c2050481443637283870c0e1bf2885c05f0106003c06a510980ca0352883c73d0eaa03a23b6c7cb0eaf20cc3b6473f8e7e1d5a882c7cb0f5320cc3d4510387920f2c28740af815e06e412151018bea086a87fc28b21fb08141bf8360a1f7054c290816485cb0a24172480b8b4a0f9a313c82b0f11189631285710c4d035e06b801701b11cb6396880b0ac943e641f87a3903e1e8a3cfc83b0f3d43de24584b4906320cc41850f580be0352879c7c90eef20ec3bb477d90121df241cc83b107143c639f8772a1df054c04d816721db03a4875c76d10661d4a874c4110881) (q (ReplayFast.packedGroup 6 0x7860d081e090170f042c4880aa30b05cc0ca51838eda0eca8c0c189050503de320850f01ee12528bfc233050912b600f811881e703cc28744a9895a12a28a3c06903420be48a343d587820f520e8c1990b6607428bec38306c145ee015807883c3170c0f0476780ba1d9a8bcc5b90bb51ace15386b300f51cbe2c884a30cb501ee0f582d90e5e01ea3dec83b0f7a0d0a8bbc3bd050945d60779173893e00dc08251718942137a8b7c63f0d4512ee34e8300896f12dc27a84baa2db0de411d516b81de127c09484df0ed31da43e387fc87cf0f1c1f351698a0a13fc263516786ae09ba8b0c03b0105175e1fe85d68ec720ac3b141d185ae0742416c3c7008e458203dc19900f51f4e3e9849f105a1fdc271516581de04a28b1c25d04d5458621e83e4a2bf05ac02180b48303060406a515d8b7a17626e4c2f105ee0d8239cc3bd05051bce304860d0de61ce2411c5bb0bb11f6641187d88b6f205403b407d803e02ea03dc5b71b91000603d800100f90bae2cb85d883c30bac0f0515b8eae1de28aac20d06c1205640a87d2a29f05bc08c402f805e133a8a6c5bd00a12c7612f826a9023012c0a7480d8b660b5c366880d10222c72110c22f04420d828a2c4ff08812c762c385d0899f0f042c8849d07a9133626684fd099d209631f85a50b05202e24f83d48e8f0f1c4054303900e1d1a180c301069e0c0a2eec5990daa1772399c1970e6520360cc878b8b6601740e84767833203bc16b81d102520b463c588190ecd0b3e1688347059d1a462b28691101a20b441245d78b36175a340c6810e421c545f7468197ce1c245f441bf833e01140df467b818e032458e46138d0215ac33d460f8c2615a4307513b88f614942254835906a1e6640f87988f3b1f3c3ce44a98952143a896c08b0165448e1d382fa9ff311ac064861d1f393496235847908e634920d9c09f15f500c60cb8031042606ca355c08b01a51a9e35385730d55129e1d184a69fd30f1c291852507d11ed641487b49fc3022c05a4fd982ba055c05a4f95811603527c1c1a3040e009a6e4c2d903a12eae3c28821903220825cfc28b06c12e560d085c10b052bce1a5850e902b20b43a148118c4e2042409c0191fc11fc6102826e8f6f20a43f847898b7217621e9c3c107a51d8616c8baa8e8b065c0d946418dce190239cc22306c11906320850e8e670a8c2c5803503691cc62c483ef0ba11cbe18b878910561eda37dc205011e034a35bc6750df11ad62048515084d02f609b854f030502e605c800f0179188e23880e88b5f14ac1ec8442895705541cd80cd02f9129e102827b04e911fe38287171ad90e163828b8685eb0bd467f870519f90bd638982c38e3e35ba134c5310df5099e0cf803f0b4e0afc0e242298e86077e00587310e5d076e2ce85da81b31f543a240558b1606ca028c1a105d20782001c00300aa014402b8fdf1fce014c7ac825d04d63fd406c8ff90b82188c2f386351fed0366001805500a2015c7ef8fe700a63d6412e80d904d63fd40d081df0b861ad47fe40d98006015402880571fbe3f9c0298f5904ba09ac0d0806f03be076c2e18ffd0dfe2fb419286dc80e31ce43b040098342077a001c0e300ae014c02880031f1e422c832817f1fd1000e02b8053045241147b6800320d609946e4400380ae08a413380030d96414c17686b720dd000e02b805304523db40bf805100060362003c4a70956143a001c0570452000c0a390528007015c114904504ce000c037807100ae014c7b6817f00a20354010800f074e015c7198e3102863edc0039067001240142ce912c8013008c007805700120a8c134905e800f00840078057102a001c82f90050b52071402b80531eda09641d38e331c620a5c14585af06c21284161906c84cf015c114814720a61b2c02b805304523db40bf9045000601bc038805101aa003c00f8021028605047db84bd0e66417c5d583f920ce001c80285a9038608b431490688453014c02881a104ce3de41148f9504be17040ef42298452014c13382f505d20be47c186bd1f310bd611482670342014c02881471f061af48a38f988453014c1338f7903420144114826b1f22077c0ed856705d20bd41778f8300a6374c6e8806f00e2050c7aa881508fe001c7c683611ec63f6410f81c28453014c1338dd31ba23de40d0800304b60e1417482ef1f061fe41dd80531ba63744037807102863d5423f8f91050a43fc1148f6300120a8c5cf8f8c88ff01bc0388053102a001c7c68f631fb216a4409438580a6099c7bc8003034201bc038805300a2050c0a38af31f1a2eac5d881e107f2170c36e426780a205fc7f4826684d706842de81de84cf11fc0a3907704ce1abc36686bd0d8e423484a90930b7a0be45ca426788fe000c037807104cd09a62d783f90b36125c1f34267828e41dc0a18fbd1c8a390c028817f04ce06846e480d504d609a4007801f2122050417c82ef212a0d8489d908d070a448c0ca86ff17962b0423d809d17a10e161c08385037e403c00482a3210a2e7e1fc8b9ea27739147218815000e421480785a9225b070c87f81c4a2470de41bb81bf0dfe403c1518ba888ff01440bf8fe908fe051c365907688ff01440bf847f1fd3097406c4267811e099c069447f897a000c03780710286051c09e8fbd0e6642146e4826904d63914721817f00a2) (ReplayFast.packedGroup 6 0x1341f3440f881e06d23ffc59b07f21ffa591c04b16451ffe02387fe9c3f10a43f087c29c3716745b0c2bd03892d26152859303692c7608982cc8f7710442f743178f760c5a207c40f0209130603484c0952700fc547c5a7038920a614583a705fd1f1627984ca8d2704c407d4631807e018c26045e58b3a070a2a9c49f07a913062de859d097f3efc00481c521fe070a225c5a9038911161ff85da883f01041fd8082883708ac0e1400b806e0f04077800b22e9103e3af8784847301041fe808282db111427b844a820700dc88a403380663d8a065c65f0b05022631e84cf0d261f143eb4033819618c40199031029205340a2816d01be018c2de8fbf05a600241fe83eb204e3eb480d8fd7201e0f0401b849f0d960164406825722d62d2481b84c102061794044841b081e20a20b6c145029a052401980cb0c62018c1fe903120362a3c5a48b1d201d040e78a80ef1c42387c70d8e1d05a645ac5b084bf1b920d8c0b681030832107c05c82392069040e01b849f07a246243eb85530ebe13c4081877502cd2a3e7d69027093e1b2c5478a93151a1b3c25b519987420efa8cbc7990e75465614582c8a327170c00446318c62403a7d7c49f1f5d464610685828c6340cc0658063101a40c43189036a31f19c433783e8951f3f5c5b08a8e895f12bc1f4518b96c23f5a175c5b905d5032e06586cb029a406a065c0cb1ec54626271916fa23e0f42065c0cb2009450e1de8f12a22b127c1e8483b8b3207462dd86cf0bb1032e01981d107fa409c1f59031028a3f5c0a6814920363eb416b80ca8abf445435641d38a4e1bd20e8d0330c7240c2092c05d03a1032e0778037093e20ec1e0805b03321fdc3fa912b03be1d8c31383d5024a157c06581d2993f1f043b547d38fa61f3a414c7d107a1209629184b2901f149422048098b220f52401c4c3202d118602082b98b360f92019cf63028a118415c81490066053401d91011005201e01b84ce900740c47eb901b200a0b5c4019179206e092c5a48c9f18820e9c4074803a0363eb42cd8599204e12dc167882520710ae615c806322c200ca15cc14d08c200cc0a2814920363f5c80282b903da40ca15cd0331f5a1b3440188290571118681888091ec600cc01d81452062201c2cd83e707ca14ac23b8460901f203c13c510180c6020a4d9c4fd0ab91186818814d203605244d982cf096a13f42ae910108c2296c7d682a72071440654784d5152126ce403859b135645e488049ab8b761b3c8b7480f86ae0bea2ebc29101f51086407900a80673d8c81885d7101205140a48fd700b240c48138f151f5a0f040198087084203bc24f83d10fa21cac4d589b30a5612cc2828442a077018c4064b61898640ea2ebc5d71ec5126e24d8a7d8efe13c22ebc5d7206229f40c98f1501be29a43898a8294fb175c8188a7d1e2a037c2338a7e94fb3c5406f8a7c9693113481b4b23895e1d1a52bcb2316920c445b0483b8aae138a2ebcf631076166c0a2917920623c5406f8149029a295c88085bb0d9e175a880cfd7206e40ec22684c3151d295e80d82cf1e2a3eb481b903901be11341538a56a1df104c04a4c779c3a3884287483b900e40c2419d12b07a120ae2cb85da905320b481a48278dbe18fc36e4825893e0a9c63b481f8b420f9240cc4fd0969203e80881ed1ffd203612f85c1001120261f6902680171d7c005480787e640ca379c59f0de503de88180f6900b0dc4877407b80ae01ea401c1ed101920061b991008fff0f1c8c546b380ae1aca3fdc3c7104901560cb80548d6f1b9435b46b588b61ad23f2c193228505960a9816482ef05540bb417d82aa05f2377c6e10ddd06c60cb81b0836f065c0db41b5832e06d20b3c15302cd05a60a9816882c3054c0b0416382a6058a1e8c3c107a10f5e1e083d682f705540bd417982aa05e20e9c19903a507360cc81cc839f06640e747018dc61c023e7c3ef23111dfe3e7877e8eeb1f3c3ba47c790121f922c7c7c70b1d1d263e387488e6f201c39b47e3900e1fea3a7c8070e9d1f8640f87e28eab207c3aa47ab90521eaa3c7c8290f1d1efe41987be8e6b20cc39a47dd90661f823e0c83b0f811ec641d87b08f8b2064413440f9056103a395c82b0e551596407856489e3201427847c3900613c23e0c7ff09e11efe40084f0881f1f7420743438f8a0d0a3c8c7c106851cee3e183428e6b1efc1a142038f22080a005c73500151cae395800a8e6f1cdc005458f8e76002a018c58f006102f60ac80bc84d31b9413444ab8a8e12aa399c1f30e6537761e38ddc80a301a4028518d8b7a076a07dc15b01f5192e373864a83bb06840ee44178792105a0b8c15702e1071e0cf81c6838b067c0e241c1833e07020e1c19f03850f8e1e383e287d30f1c1f445ef8dd217ba37cc6e50df11bde37286f68deb1b9437a4295834a0a5224ac3cb0929060e0ac81828dfb1b9437e43e5878e0f928a6c0692299458e0339162814b0f1c052510d8a62443215cd005204e16cc15c518b886e0f923c5c35706a20bf23b4c48b098d04b6096802685730fbc3b4424585720d8211fc23f06920912168c05d03324594168878a90170fbc4055189806e202a8c3c01f016520b62d0882ca1ff0e9c87f47738ee60d0c40487c48f1b1f1c3c641d183da074288cc413088d1da601b87312232202a094c7690251))) (q (ReplayFast.packedGroup 6 0x37ac6cf83f70b621aec017849d01120f0404387db16ee04742c749e1801636d46de8dab01b30fdc35d802f0c7a2d02005c05301ba021c0058e631cce0fdc8b880d900ed1d6e2818509099600a46c48d771ae635e46ba8d9b078245d424f80ef010e0164261875b13c21caa2dbc5b70e9301c46c545b78b6e39b2307c233087202e2174c15b0a0614240ac8069228e0ba22dbc1f524b1040e03881030b6e28ac63145b79b0a29ec6c8410380e22b4c2d19253045a0124022800d005201340e0880d1e2a362c6e580530b6e36d47318df107e2037403b87490fb6040c20c8d410c1d16de02983f703ee379c6d48e4b0f9e03742db4d419c460d2c1ac82cd0cd618bc28484fb096639447318df1093e1b2c6ae86191a812b4e5698d911afa07b46c24e239cae07dc7414dcb9bae07dc6e54da5845a168c919860e9af736946bd8d7d03ca3612706ce3903ce38925a0c7d90e5d2b4e5698b409b4b36940f881eb1c19369671581e71c29318e72881f51c2928ae0fb8a2a968339440f78e2a95a707dc0f58e3494f707cc0fb8d7a945736440f88e2292b716f441540998b4608dc0e14071828a05240388099029a056c281850902ba393453d83ff07fa132451581a100c6009c28484fb096605341a583591bda397c24f8e4324ae2b4c16482a312b52b4e92b9163006529ee0a680991c9a4404515ce3103ca390c92b8e1c8133053451580991c9928ae2cb85bd0102176a04cc50909f6010401d834b06b2053401f82c90a1a140c1a982fb18ee142427d84b302ae05640cb81e51bf6378c7178da50546127c6318a5915a62d040908099001501c60a68a2b007600fc020802900e2393401f81f31c3901c61a583590592381c6f88e511c4636d407782a31cc616546f8815709f614242599173093e01c452c8ad30f0e026c0db4a2b829a056c1a584fb06b214240ae8a7b1be2394472392570592388c0f282a31c6a06840318a2b004e398c259849f12b529ee721925724b207cc53d52598a1a140c27d850918ed495e01f9252a4ab056c0ae857b0afa009a929c22d2401103e2c982a9081d494613c827ea49f00ec05a524d84ca035a06dc25d01b50af615e84b4a49715240be40db82ba056403380da9bab017c88b4db18d022eea6cecd9d14e62a7c3878aa29b3b367453c87271549367638a870d14e9363e6ce8db101ba037c6c74db19ae603846d84d9d9aea36740718dd4a493055c923c1590329490619383be85d7179c2e0835306b2165c92082eb172a1a5c17f52458da6208a91ac5a100820fec91a4a7b829a393251fc09d1467031c6ce4a2b82b605741e38041004d286653d8a19014228fa50aca151466028451548099cca37d472b880924623a326face251cae386c6fa52438cbe192a920c1a10b2e0d6428485e705d6160c36a86d30c9548fe32f86f8a4670d2c1ac85bd0bb246a49198fbf0cd6012418f82cca47b16e4310523b87e2397a91cc5e717290ba617484c7028148de2d09235886a0f9270cc6690df130462de85da958b28fc562809d182100061f580009b13362402680411af536266c4803f1c3148ce0ad815d0386067c2b6802685bf07f4371821b23421e4c41c879f0e020b7c12746b78a5a0e0c35b5231857e0702913c0a102cd116e22d85150142059c8d79226a45f068c0d0826ea45b14ec37181530a2e1efa915c20b04e948a61e383c90881489e28a91e6a44b19943398582a44715cc2b3867ca443145c90f40ad815a05c210ec50509fe132a10cc21d0662086290fc3710136059a90ed07507e23b1a90dc52f0cd2485a90cc5e9082d485e1c486f8a3d714d48f55215821a0b3a13bc36723dd09ce13b835104e5484e24487c0a42342048ce900aa41f149c897520d834e0852905c5c303b9482624980faa40f0df4897520580ce3d6a901c7ab055948062d181c2842f1ef43c98216a3ff19ac16551fda3ee094a8fdc0691eb547a61b58289061206a415591e9043947e62d181c0a3ef1df43d251f5839609328f9c33b055905a63cd90f102d147c62d385a30df947be0fe821aa3db17e428e86eea3d70e2489751e98f561e5a8f3c4090851479633586f8a3c7075489151e18e6e15928efc66923ad477627f8446a3b716841f351d98a0a111a8ebc38723ab149c37c4425881210928e9c113096947462e081dca39f123c07d51cd83ce41228e5c7750fe5472611d91c78b4607128e2c10d0599470e24584c885c7072c17151c1881211522afc5bf0abd1cee14481cb0e761e8c12751bf891612c28dec4eb085146ee88e82b085430a843de51b986d6146405091b781fe05a28dad1af02d146ce8899178a36316f40ee51af8fc21dc28d6c4170a1d207e25a84b10096207a8d5d12908a146a62ce81c08c47027c062817d0c46469e3aa877aa34b127c27187d5006e1f5c2a95121893e00dc89083d4a34716748bec03f038545ee33e8677051645f240ac0f105291e863d0825290171e8c39d402b805645ec40a880aa2e31b0c8b84f938daa1762404c4a31011023e007808f1f260712398c5b30d9a1cc28d0c7bd0f26086a8cfc02b07e2154a8cec5a70381466e2d4804d0385462602281c29c4316a47104e1b8092386a8b5c6430529453e021914ea22b16a402684be858f01242d382c7038940de2d4804d07d13d8e2bc85690cf93c5612e827e9c43) (q (ReplayFast.packedGroup 6 0x17c410d5173962a0da4335910d1a6e10bc3ab87cb076645c61868be889db11ac2764d2f88e634ba276cd77018e38ea257c4730a3212ba16ec777018a0b74276817ca26f456c2175127a2b635da631c3691a6e318c88ad183085d441e5fd869119613a36298852d1d1943ce3928d6ca1db02748764f9388d603a27afc35104853d5e3728d6e9e2b491c87f4e8f87661ac41b48ac89d1b0da46d2842f0d22306a744c369085d3a165f381cb18b13a0e588842f1a6939f61c88d769cf31f243bb8d771a9939d627a8505089139a60d28d7c9ccb39940ca4e6789e64772732c159075204d417f891b1cc71ba410483609cbf0dfc0dd866f05950b760aa87770f3e0b743de4dab8a9236aa72bcc2f14f62c52099c0fd21f504b6099812c9ca3017c0414de18f460952058c0b11bc1393655780c51599392e0a482ce9c8f198c1664e3f86fe0d8416481b91f0538ee883877a9c731cfc3cd4e35966229ec5574e3197e229ec5664e039c062fea717caaf1c162c2a715c39b02f938960c28b589c47032467140d182b60a3487e40cf81a2033a08ac1b9021e0b3a056c115015938767bb9205208138363bc87950e6a085414381a70591382e062839b1a81382613b8e078f321dc2701ca7b15b5380656d842f194d37ee83e86ed210137e633b82cc8217042c08a80269b7f2d2c6558547169636fc0be4df788d634fa6e8c1fb06c10d261ab834906ba37426fac46b01d5033e06780269be3307c0638b309bdb0a3c3254deb85960b3402481c29afb0a340134cb59afa32d26f1c4ab073647f216ec24d05ba05da3eec7dd0ea5378629981709baf0d840fd821a9b7b09c46de82749ba31d648c883609b830e4406385e69b7f32ac0638b4a8bcb01142f24dad871e36b26dec0671f7d36b61c68c389b5703140be4da5960e10bc6954d9b98ae03145c14d9797322f4c2558b249b230d843ac82090b052dc65b88c49018e2cea6c4cbcd085e2af25b8c0c501922dc233dc67b17a5361687983b29afb1c7c6be46458c8a160a6bec717065633ea6bcc0631eb535de063854702f90ace1598360822f045c0b848eb88be479a2fcc5f911d535ce10487ba996b32d46464d418a8605f265ac71f18e131de10485ee98c70e3c1c68c5b21fe32ea38dc71b1ad9106e022841a96ef048c2a1817a968314142204af3822612da53dc521243d28ae1ec84b693f3160c48d81d705f927861ab8242847f08fc12182050505246e34b869b0b0523ae04f821a919f04341c08170914f03246a6408f82ba023a311c39b0c451d26298874888b70dc422d402b87de00aa3e9c3ef0fa51cc61c091c4840707b4398419b8336080a419c3710e8516461c185908aa70dd42a9480986e647b21e9c5a507a51f561be920e8eb714d490b446187fa11823a4c6e5086a10ac579912e8e8b47cc10a47438a3e489a397c51f2306489a361c383022619d416646b186ce0eca348c51b243d10be28f842e8c2f19c425a45e782fa469c07545b78812146427845b58ce2474a2d8c13507520bea2c8c66b0ded154e29081668997147c04e84af81d21d443a987770fba46f40be443b8c0e09a2217c09d02cd0b5616a824c82df10bc21d850e80fb010c0b7807d229d0f4e02584ae86b3170c7df42ed80c6170c88a42eb9d423df40f78f6685d33d7c7b381e71d4107861ce825282a3165401c8150833b00e42ca874482eb056c0ae88e911d6009a0a8c3d3224e1d1206dc3f9246d026631f85828017002c72140779c4e07ac71f402f808a0262005ce7100161d2403b802f0a06143427d85091c62079c63b402f805e036c30a8077045a494c006835d06a6445c928402f80ee165c03885bb248a17646bd86cf24a6012401740db81b6040e2f3923c81b701dc3a485971c72383474781e703d6494c11680891cae37d401481c11cca48c414b83f11d1a202431e86b1168101de03b8e750b7a203412f801d00d20bac0ee407792b60fac06d87490206494c0248045011200340148da5083236b46e8805301ba01dc6f68e5f0e86127c41941038b2e1d240a8850d0a0613ec2848c770e9207c4081914d1c99040e2848503098e1d240f881030b2e16f42ec8e4d1cfa380c26186ff064a32d2081c1031cfa165c3a485bd05a63efc006925302a3140c284850d09f6491472681f118ed040e16985bd03ba097c7df800d24a6165c73a85bd05a63efc03485d90dfe140c28484c90d5e380c16d85bd1c9a130c7c98d470c2e16d473c8e1d098618f40cb859313f61a4206cc11b029d02260269252805f01c41a583591af60b3411691a8801739c4038815b02b2040c2db81a70b46494c116804924620034014804d03820a5c005802f1b1236446bb8d970b120fbc2a9849f0d861f5c3af87d5104245d43978d790c7a366c1768f57028100be0178089028e381a044c1ef028e37ea017c02f1be23a14731859102a100be0f783f71bc638ec0178e2e801739c42db85a3045a070414b81032462494c0268049096e00a40068045034e01c4281850905d2036c0f084cb0eb603640058dd71b82377c6e783f7005f022401740d99c0e38046f08e0b01b23822005c00b09863a247348df90b1205468cf8089a26e45d2005c15102ae0564005819b033a246c45388cf13f20dc40ba86e3042d002e0448df9001636fa044c053096e05644f08df11bee) (ReplayFast.packedGroup 6 0x11cc0e580c5140a280c1cb818f194e2c546b684cb062218ac82d924d1ed138fe6fa88369c530dfc3358591045a0b2a6fac3971bbe023c49e89411bea329e1bf866b0b22180c2fe822d05960a3c36f85830b761b6241bc08f06fe20dc59d8b870c36329c8cc8b4a994f2c9459d837f05a6072c713904106222e0c335910d077e2dac1a78ca70eb602745574e2783ba47446bc85bd1da241fc0fb909c994f0dfc8208f1d06222e0c3358591046e0b2a41bc837011e0dfc0c7843b077e0e2c1d08c391976329c56d80c51b5602746bac4731c7520de047837f072e20dc5cc867b17d236ac3bc877b0eae1e8c30d825308760cc40c78d88906f0b4c41b81c903ba48146bc85bd24b920de41b8df518b635d46b64df58e160e5c62b8ddf8396378241bc08f031e0e5c1bf866b221a1be437b83bf0a2217c41a782cd01fa052436c8683106e02fc6ef8b151a6e11cc2654ddf872e152492587790ef61df43ab87a310821c046f681651bbe0cc48fa8c469bdb186c5664ddf813a058a41bcb711b950d66266806306b10be61ba842e811f023c17c83a305e91ce60638ce2876b0dd487d42f999560be467f8705242d0be604783b505f116c63828b1485f3023c1d085b103920be41d29217248a07749028d790b7a0e1492c80c524651bee24886950cc637b22d8d217011e0e841d2925105f249142d8838524b2072c0628f668b63023c1d280d68a5f051426642f9876e023e04782f483b3031c6fa41bb8a12140c264408f864e023a09bc28b05f5023e047827b1d41023e09b808f242e0a5c65a4137864e023a058c1cb1d75026641b86ee811f0be465591810162002661d899713360dfc5dd923d026e0a2c2978b59032a03140ab810d0e62398c16481bb001201a40ec809905fd002600485bd1c82023c724452f851630ec0e485b100d20bfc6718cff0d060e7429745b1851600242e1813505fd04de61d8bbb03ba48142de8e231c9102c6655918105f202c464c811785160bec4cd8bbb028a377c2d88195027204bc0ab8e3e816332ac8c08c3b05f20dfc5dd81cb026e2d640ca80c5021a3d9c0588fb3022e019402f80d91fb9045e7138e2906fe1bec35583610476045c15b8ceb206e41342519042826f32ac8c08bbb1876072c17c9041072a04dc3418738826f413c16d8cff1fba1a3c09b8cf2a3030be4750c37f077d038e7508efd01c63dea724cea123023dda720cd831c8207dc724525d96e248ca91ecd7900c60a2c91e52379d423a4c06f8ecca4673a8470e918183ee3df27b9cebb1ece037478e4ddf9bbe3902047c08f01a5377e71481eb1b05372e7b38ea103d63dda6bac1cb0622410239cd23719fd0be639c92171ee60684932828b248a460417c82ff0b86002400e806700c60a2c1bf8d751b9617640dd85990595372e6ba828b06fe372c3678e63001649641c286ed018a377a6bac28b06fe35d4731847f1b970a2c9194d75a4b20e140628dcb1ae90be693292171ee601a417c826b24b949967b9921724bf077490585bd24bb1b7423f4f739ee6497c90b847f05160bf472f82fb06fe05140a182cd05921b3c0cf8ad31cc64972931c3ff0bbd3dce8c0921724be494492c81cb0e0a2e1c062862501ae353430e8f72a4c318ac37740e58aa643ac0724dc78d061b62099d25924a20e540e587051b8e2c546b28b8700da0dd470587790eae04cc0a74dc78e0a35945c38e0b0a8603143bd85e70f4618cc12a4dc59b8e37141b0525fa48a485a2d8c28b0b61497648d925b8e0a281292cc70518b5494e15a8360a4a31c1465d52478b2a4692922c70517d148f600485c3028a0bfa91bc52f19c543e63818cfa8a5f187c2a2852f21f21c02919ce5f1235489e2358ce2a42f32ac67e8327195633f41bf9217170a489c14583a1077e09ec62c839b1ade15246d58de10c361df40e4884105fa48c63418700a44f485c5c28cab19fa0dfc65c839724620efc1d19226a463485c5c28cb9072e32ac67e827b244f31647428d6f1bc303146d5861b1bc21dea87fce4321fd38fe1bf83611c7e043c7c152179956062467e520f80c6464a8fec0631f7d47b60638d4a8ba30fac2e84cab875e09da075c0eb195514be30f91ec822f14bc08b51f3a4163d6c03484cc81d7032423280eaa3db032412a4f578516397c87f86e71ead47766d58b84a2e303f48b851d3818e151c2f3465b9756196a742ce851971471630d91fc98c704341c18c62a37b315c6d58b82a3532cc43488b78a2e3025c0b050f3a2b636aa7abc28b21fe0e9c37489f884ef1c4c13b4f158eee1e7c6d58b850b620724127861f1a953a363388113059d38263488d5693c316fc356470f86fe278416442c38e1e35aa13bd0f3058619ac13b875b1c1139962f886f69c1319ac6178b1501360e0c2c886f90be214442988e8d1a6e1dc43f088eb1a9909de161838321e619ac1958277021a318e29a921502e208dc37e4277a1e609dc161871f1eae2c546318f151975318e335910d07061be427d917118c509de879832b0e3e38241458d6f0cd60e0c3618731059a0b2c07e819f140a2c5462d8d5906d2146c0b287710f32164437c85f10b4614c469b809d04ee39946174e09a1e63824161919f8cd61d6a8b9c79301d218dc8f74e099b5a43cc161866b070632ec58a8c5b22e630bc04d85910df217c47048e8ca323)))) (q (q (ReplayFast.packedGroup 6 0x7f4062839b039609343d2877d0956338a467c0b1064e0bd2129d1dd04a62e0a398c2dd23120b22277c535119d0b7616485a7059902c616e873109de0b7413b80b10eb619ac16e870b19f51cc613b8cfe89df13bc0c280b08e371c6c67f454f8e1243e2277c00905ba02c46fa91dd1bc6153c277827716b113be0aa81fd04ee1cc467e8cff050e1b841b984ef1b5537d616e8df48a9f0b74326854e9bc730246168709185d153e0588381001209dc0868cfd1876302467f86e106e607f41ce854f19ae14cc0c2817116b2025c0aa8e0d1b5537460fe8de284a703146b6825323ee36aa400c70b18551f1e06291c51b5513be3be8342895f200460d42dd831e02c66e88e351ba20b7405883830df214c457d80091592027c37b85f10d6e2c1c5668b15073a12bc89f4429843646843cd84ef0f8e10a26e8d0ff1ba20b741c180b10d6e1bdc37c85f10a6245cc70450ff9bea374600490ff05ba0e0c05886b70dee1be42f8853122e6306c617809d00121adc611839d227a12be06284ae906b374441a50ff80122fc404d82dd070602c435b86f7189a17c434887710f3208640d382cb069e43fa8b9c371013607f46248cab9c0e086a400c8eb183d0b7640082dd1c6920066558800906b0dc416582cd034e03f48e881609003002416e8cfd1876200460442dda42e062416e40b1816220d471ac27715d120d605888351c6a38226cbcd971c7d38d613b8c3b0cea33ac28d8e23244e2012704c00904ee30226fac277187520d605882f4901329ec70442539ada0e7430d82528bf31c2c6a4454f86e6202441a85f8827f153c09f818285ab1b8c16a40b1831202c2316c395073a32ea058c62d0161378e30e8de29aab1e4c3b583710136312410d8b718be209a2316ce3516e219d433591dd1bea45cc06281fd06e2026c6aa8d590a361a44402876b0ee21e7c3cc82530c5a086a6aacdab0ef21d5c348870b1aa945ce58a870b162131261b886911b492dc671a8675159a313404d86910ee21d545b88f9318913c561db8f249c6b19ac0048c2b0e1630ba114c22900f10b7600491dd24660b7471a81fd1e060a2c91e8b131ade2e1478a8ec306e203148b9523da46616c4400c1fd013629ec3b8879910010b7691991dd1c6a0b745898d6f170a3b0c0a983710c36152406280e90c6e0b7a16ed23303fa47741b9838505ba1dac3828e56a46730b48fac705185d0b5616a8daaa3a3381c10a42d58ef21dec39a87a305a902c60c480b09b9707cc82440998eea0262058c00904fe0ddc1df83a10012485c8fa8dcb1e060ddc1a782c9022602c40ee920b0ae6159c2de91d0a42f496462c51f5a3ba2f9c5c88abd17d22c94879d0f314f547761cd839d170d3b0e616809b16253af658a809b185d3aae75e8eab03e63b0a8e8c6dd0ced02c61db8149039602c47ff81f1208147360a98772a333072c7b481f11eb938d63a887771c6a47746b74e358ea61d5c3a887771c6a36ac72b4dcb8012169c0e1800f001a00fc0228dcb06ee43fa8c0c4f3096543fe13f83bea13b141c27c84b2a13731645668bf11c6241fe04d905b8ee21e6410c4f039972380c65d8b4b0ed63bf61ce8ed18eee36aa750c771013607f43cc82149b970e841d28f5b01a60edc7b98dcb17322b345f8809b1e4a07ac7494dcb9ee6372c0e58b91157a19ec741c09b1df9372e5d78b4b018a372a714c75501d9365e39287131ad9329e3aa8e2301d105de87580ec801305dc13b800898c7318c80891cd1d9d318e6cb81ef03ea3ffa004c1770012132e1958e3e811f0e5c2f34009801205dc13b8e3f02ee09dc4cb899b194e023a08bc05f00c609ba004c009011e1b9487f8116846f04e48f1411782ee09dc0478009022e08dc67d81771c5108de64c899713361b9406882050cd64434631811519ae0654067847302b209d413780bd21fa1704679828f090633fc356868f2135045e0048177011e0dfc1a783ab046d00262658177011e09dc5dd8c3b0012045c64c81cb20820c4467d866b221a335c2398483208d132e1a78177011e0dfc26583a9046f065429a810d02e20b2411b91ea9cc703747634e49818a3872265c35106fe023c265843b0d6e32dc1a7817704ee2eec61d8c9903963924731866b19f61734188907b22ba4102731c37f0876335c35b8ceb0eb60b2c5748237013a3cc424e8f269c93164471fccfb1c531c2c67f4d979d5a07a475d4177864e05da65bc3e9206e011c11d417786fe05dc5e6c3a304f60efa4bdc5750af618824a0c70b17c923565e68cba82ef06240bb48378eee365a265c37f0ce6180c37b4177906e2354047897b1bea023c1bf843b11aa20dc1db818f12820e6c062897b196e280c65d8a051a6e2c541458473013a132c07485f10ea21bdc903877709f605dc7058e630236359491286a105fd32de062839b011e0dfc21d8dab0ef21dec3ab87a30e163a0c30d833103c12f363858cb692f738a40d2828b12f6329a4a0c08f127a250462d8ca70e16315a46acbcd11aa234c41b808f194e37d65c3870b17052f361cb808f06fe10ec6fa8b990cf62fa45e68dab0e1611cc3bd8be50eaa19ac074875b013a2af26fac2d3106e38fc0d081dd240a3d6c2ba85bd002e0034047837f0876063c6fa8ca7162a02d462d8d371ada027406285cd1e0538fe41b8e3f18b6023c1bf843b1a6e) (q (ReplayFast.packedGroup 6 0x2d0c5fb8c8f02a60dc406281fd05a9154e90581dd0b7a15cc2b386dd0cf10e061c08b14805700ac17a42af855e31941898c98855f0c241868c7080572f340c4802a849b4474157402b805613bc0fd80090cb21b84928925923ba072c0728b43155e2e1c1b781530c361cea072c6e102aa0314398824d06de0a24405402b80561934004865d01ca090c2f8855317462f9c55e836f0a421bbc41b882e8aa717c400580090cb249442a98f5b24b2072c1c280c50e620c247168f6906c2034c00f916a8e630024361c705191d154e32c8009003245ac1b085070a0249642a98065099204ca072c65d01c91aae31b80e88ce719b42c140e5812e0024277865901ca4814355806500be00646bd916b06c204cc283850109910396004925124b2072c2a98f5b070a03148cc8f6901ca0c2456b4553a4a2002400c916b24be154a32ec009151e003c008800d01a645ac7ad84ef0cba196662c8d6f073a196232ed25124b2154e0e58dc5018a0e12015c64d00120d441c583a5076e13bc2b085f10cb24944015823b012e16c404cc52106ea02642a9402b805e2a3c01f800f001a3d6c0698f730056072c1848c348cb331647428d6f1bc22e122b0c241047a011454744efa48a2f9a265c54902f50c6e0108013016909de13b8d6d0d12359213bc6870d1e35820b5cc0901362ba209bc65d0ac21962058cf371db203747c2402b9e4a398c7bb4009805609dc004831b070602c40c284ef026e326404b8cb516b104de145831d02d502c6015827709960024015827718122ba404d899b016206541d5831b07061b940ac8759050a04dc015800904ee02c418d828518122ba404d81951c7e0eac1c1866b0df2233c29884ce826f0a2c09b90ff244a20d2015c327005504de14581d7026e0bf40bf85bf04e5133e2418d251e5505ae0b58730816f005c00680b684b3008c00a80b28057063c05883a306360e0c3728009140a0a2c3618259005630bc5f48b151d7a35641b886910ee21e6426785f10016375a267c00917d20c6c1c18269162a30bc6ac86910ee21e6475e8d571a6e17dc79d81f1043100ae004818f140a133c0158deb001202c418d838307460a2c37283bf0be206244a0800b0ff204dc08d81430592069c40082190f261ddc3858b830ccb15241cf817a8057002418d8383031e00ac134853280570c6c1c18269005509661458731021e050c059912305fe05741058dc88057002418d8383140a0a2c6a484cf031e02c41d186e5017200ac7928da91d2a1fe437b813705fa3c7c4a0813d03de26ac79c402b80120c6c50284cf0162063c05c83830516352436183a30dca0efc37b92070cca19cc27d917b0ff2096409b82fd028604f416489ab233610142418d0d1e023a647858f431e9a014c0fb802a940b00240c78189140a2e1c9198cba940b063c26780091bd6133c0c488d50e1628145c14deb8e161c226a4c1491a91312601d9100983f0e7c92544cf8012063c0c4831b070619ac6f5828b189200240c7831b070619ac37c85310a6602e46f5828b0a2216442f886b70d5e06243758297183e382479e9157034e00b42c982cf021e377479983f1099e12743eb88210cb9455e0048f130432466c15a879b1e663c2487884a3243e2c1a704c189063600241c1866b1bd60a2c0c786f90a6214cc60f85110b2217c470487710f3208640f88baf164a38345e94e09a43e382260fc00916622fec7068c1e9aaf30bc6ac8d37162a1a44875925c9893002418d83830cd61be429885330d6e355c6248e0995b62abc7068b00989331243b887551a4a03b26abc0091c11343623584771a1935268ab803f059132d67068ce2940b38346a4431b940a46840c48a05234228145c28a05196a0c6c1bb8009185a0a2c0c78ec316260dc46a580c708d62014074851b0ea21d4c6ab87770f2a044c6bb82c9066a4832502c2f508fe32d418d8377051600246f580b1074e0a2c00491f5140a43fc2fa870500162fa2502c3a70e0a280c50286629bd737ac165859d0dbd4976239809f01d945661c683b2996b45640048285196945660c7818922b148f62ce8599059d4566004915900120e1492892378e0a48ce75e8e0d1a99489e23f8d6b0e1635ba8acccb91d86388e7118b849c132cc45fd9159244e307a65ad2331c120a5c13b8cb519f948ce1938e08a457151c913c0c708d6023a90bc0c71a991aa62bc85710d5147de24591d187b245028e2c59f0c15468613b8cfca31341f480582131e4945ce06a922ea2af0b2416e81c2a2ab017c7ca513f8a92179a89ec5a30c15382670482f48cdf1a3c3804663851619bc33189f8a1ff1ba48aa50f9891638d629583d90961388e6a58e0d818e11ac71d8de29aab378c58048cf9aaa233a034c7a500d209ba704c0b11beb0ddc8ab4de3872e35da6aac043008a0b3a3d2c7a504e9233e89680b3002e082c91587a584de1c6e2e08fbe8e1330ac04d8b108a9f0e0c8f2443f8df210fc05c453383662b2404e8c1a87031c2457442c38a9e0b0a071d23701c603740708f2a816314cc0048381016209dc0c2831d0f4914ce4678381016209dc61d831d19322eec0e58395001230240fe8ae907061adc6aa879f1c4609321c0c327016106ce04d81b2815b14cc1c080ac858735bc1618cfc8a9f153c38d4cfb985e1c2460447a5987630245ac8c991776) (ReplayFast.packedGroup 6 0x1e8634d80ca86e72af40c48373164a026c1b887a1066a2f4c063846b100a03a42888753240e1e548c847a183122c9404d84ed17a51e4628f88ea8f1717c490347438a5a1be2274c37d0df10a6e30086670de9032e29882690df217ec30080ca85330a6414d429f818a026c0fe829f0ea613a431980e88e630e6c3e346ef8cd21bd2274c1fd09d21e8236bc5f10de913a604d8757053e13a490f429b81360dc40a9921f02c213a414d46ab98e21c4c64740e58d56039458a46ab8d5630ec3898c5a8d57026c0a9828103fa0e3c37785310dae1aac3988da705323c92355c38f03fa026c0a9836b0d22487c0b084e509d20a7c41e87cb0d561d0c14dc2a30536465c10a4743871e1ac467f8d970c361c043348dc68e63026c0a9836b00121dc43ab87990f96086c10a85f10dea365c33487310e8603fc15186b119d51d0e7dd8de505311cc60219187229d1bbe1c781fd0136054c1b580b91b4e3c9414c842f19ae1c4c69b429986d60a621c7c38f073a33fa36bc1fd01360dac29882690df217c410d879b21e21a4435586691b2d1aae6ac871319d519768f78e070e8518b614487730e8516c6296867c8aa717c42fb826915f513be3168c390732316a16fc1fd01360dc40a9821b05be1e6c27290f1243d11fe2f885f704d231ea14fc37102a61d5c3ca873502c20a7c10a444b8f921ac214cc76b0ee21ef43cc833b053208521b9c009157a2f9c5c88ba30a420db490f87570f960dcc182827d164a112c5dd83910765112e5c8827d164a0dcc5f38abd0a42487c3b587770642112c5d7437384fa0dcc0ca427d97ce062413e437389de00ae0c4802a83c316740e2402b83c200241b98c8d16262e141b6802b04f630b476181a91a96031c23580e90ea21d4c3bb87951aee0cd410a438584ae1e2a015c02b07420efc1bc8ec31ade00246468c2d035247b460f87790ef61e543aa86ab04310dce0f0838504f60dca1c2c02b07420efc1bc83738b6200248fa86c3035203ae2fa80ea84ab323c18a8d6c83c3062412a8c5916262e146b7839b018a0024646836d0c3615246d5870b1bc21de43bd877d1ad61ea43aa87a310820784380833b0d061b64326838503d60dca1c2c1d91a9509561c285b084a3095419a8250870b11fc92c8705070a031406b86251a9a18747c4447f80561cc492c847f05aa4774290836f0e0a0e146b280c51c16150c3bc877b0eae20c43d190fb054e1bbc315863704aa07ac2f342d58d3a04f4266402b8aa636c42a98abd17ce00ac1bc8b9114f61dac3bb8baf08960b522a9c55305e919663d482ac8aa700ac00483790776154c01583bb06f2002432c8ad715b62b2418481a9201646748fc8dfa8cb300ac1bc83630cb219745fd8e030352026c3b587710eee1e6410a8335031236fa32ec18900560de432e465980122fdc53d876b0eee002463281891686378c6404553991a32e418483808897378c5e9439586da146c07f8164870332346168ec3035206fe79281bf20150b8e1cb8b7685ab0624592427d8e3e2eea015c4ef00560bd2072c71315d100ae01583a3077e09ec0728ec30312388c65c42498b761ab2072c02b07460efc13d818901c907762358c8081cb197407240eb8136416c53d40e58012319456d8bfb1c0617d40d4907e81333834640402b8056002404c82af01ca323462c8b13197233f4144839506d20ecc3e487b105c61a0c6b786870db235aa072c00901320abc01580e518ca30e456d8c9906de36b41d987cb0f9a1d5c3aa8e0121f603f407f8cb11456328403a80ea81cb002404c802b05060392099c04d0895039615780e50396410490581dd0b7a1b5c16140e58e3e30ea04cc0990312196204cc009013203946328bfb1872380c56d836f0f69039604c802b04fe0392078c76f0f560aaa072c3bf07160e9416a8801210238f437680e503961e4470e90410492389a072cbf10352426a04cd251005609f40c480990e620e041db925903960e5423f838501ca07ec078920b03ba16f436b40f18dda002c23f80091c5a41641b0822d20020aa47da814301e204cc36c869505290e061df83a524b20e140e58e4884fb00ac04c827d24b10dce0f382ac84fb072c82e920b03ba16f436b847e81330c24398402b8c9a00ac13e8b9117ce026455e427d8056193413e8bfb1972026456d427d801200ac8ce827d0c9a1eb41578373191a30b467e828903520dac1c683b3220a0ab21b9c009055e19341b9838106de0a242a98cfa8f5b193400483a306e60a24184880b185a3b0c58981a906d60ab47898e151c2e1eb43d780b90f3243c410c82151012058431b863503f603f4818901d06c21ffc8b580f92281202e326837306de0c2414485b10aa647d232ed2370709154e0d4880b14f50dce0048c8d15ae2fdc04cc09b0bea026213ec02b0c9a00241b9865d04fa0abc2a990411d0a20bc7018c990eae36b43e58e8e905f00240e58c35051220ba1b9c00917462e445cc8be7175e2af414481fd06e629ec1ca86e123991976015827f0cb91ed60d48ea08f230dbc37082890f220d0c39d87b521e20b8c37f8e56905f0dbc5f88e310352202e901876e900300246468ad7186a2d0c5fb8c8f23ba43ca32ec02b00120efc1c583a50aa6197416a9041039630d45f88acd0352026c80581bf1e2919767818c3885ab00241848ad7186a))) (q (q (ReplayFast.packedGroup 6 0x3c2406e83851ea637b49268fc485df379c03686e5045608847d481e71f6a0bbc0a7443f84fa0e84196827b001203f41578f35070a2b345578e2f073a3784398877903ce0cc419d87a905550e16095809d0ed60dcc6238ed116d50c8e41c87770c360e746d58b7d0a820b7e2618700855f010c7ec817e836706cc7e0825303bb04ac07f81dc84a72bec5668aaf1c9a11cc1ce913e842f04ac12681dd8ed6313477e8b7883830e746d541b382923b5a0bfc22100860a4408c402b805609f209fd15108a900ae015922681331c4c04c4101a33a47e437b4099813204040c78d96820302640048101031e1aaa080c0990dc600240c7899513322eec1428c0905ea06a41b583890eb647ac3ff919d0be233ac707818516b20e7c09f82af1932402c144814702961b5436882171faa3e9c808901703fe080408e8121020217242e5868b23c104fe0c28b59071214d46048997133604fc192817f012e027c0b88cd702862d2a0bfc39f02d713b4671413f981230ec0fe87311c49026604c8d970e161c24385818917060e7c27685f881cb1934732409981ca002409f86ab02d600246328ad717ee026c0c4809882d700243828c8d06fa09f45fb847f15ae026c3ff8c850d221dc43cc82190eaa05ac0f881dd01d905ae19180090e0a32345fb837d08fe2b5c1b8809b0ffe321434887710f32086c19a81fb043220743aa876b0eee09f400586e512c2258c0b5811b17a602e463d925d08e607d40f3863b1e3e1bfc6e48f3e82d700240c484cb168504fe382827d001204fc0bf81b315d20abc1428c0902d632640d48289038233ac334852d0dea17c48fc91e91e2203f405c843d096d07061b680ff01e21a420d9c27d06fa1ffc0d98ac917f6308c14483090a360e5412687710c9a1f8437b86f90be214c429984ae83670df413e800903520dac0e08adb05120c2412981b30a621be432682ad0f4e1ddc0c48d55155d094e184828906fa154c1b581a90cf608648fc87970f560ab4196864d087e3c4a0e0c36b04fa06a41be87ff0012026c33d85f104321e5c3cd87ab21e2059c883851105120c2437c864d055905fe13e8cfd00570cb4015413f81ca09f400483a704a60b7c1428c0902d6133c0d4829b0a620c940e08f11032a04d46718fd508d605fc818813f087233cc37a9013100618d44d5901085bf0df43ff818905be2b246118b31072a1dac3bb8df1183d0b7e1be818910020c8c1d3827d03520b7c58988ab11522abc1cf85490e7e06cc3d080cb070a075c36e85b90ba609e457a80bf00ea11dc2f3473f8a920e7c13e837d0aa6002c45488ab10021b94004867b043247e43c9879b0f2a1ddc39f881b02f6046c5e980b915f6497423981eb03ee18ec78786ff04ae372478d4bd386fa0c8c5a5c7a10196075c1804b1384fa06a40c4837d0ffe002404d867b0be208643cd90f10d2246a41cf84ed1a7d19ee1be82690dee02e48ce8f170c6e0ea6241903085bf0df4400832300120a6445588a9155e0b7c0d982690f42032c8fc90250dfe40842dc86dc85bf0e7c33d42998ffe002404d82990be247e410c8f130f36183c87890310d2237da14cc2690dee02e48ce8f1284a71c1413e8cfd064600aa072c0e51b2e1c2c62b8c2b03fa062412940e584fe002438280e50d5630d45fb8ad7191a0df4400861b073a11fc16f8c6481cb1c1413f827d0dc60a64072819506fa20043ff84ef065a0ea41848bfb15b630e414f8b4a87530df41df827d00122c4c134853123f21be4805864d03520ea2589c53301723c52400c37d0e770e8440040e584fe1c1414c827d0dc60394277818915d2302461d8c9902a60db430d81fd0e750ea65648bfb18460e06144824c81cb0ea41c08c09064a03921c0c37d10010a6613e86e300122c4c6168cfd18b2054c1b681fd0c360e7414c873b07020c8c65c4baf86fa1ffa5d1c4c302f52e6634a8491098d2e460fe836b0e69187e30f8454970b38e410d4b7786760a245a5873118712c9689b8d7696030e1c91f4abd860e3612515c021003645ca502c38706c125062d18608849b0db412648a78b4a45ea126c24d072919ee2768b0086e7311c1cd8b6a84fb2fa433d827d114e0dcc1c3827b07462504467c32d077d229e3898bba84fb19ec1b98be704fa065413d83a306f21c0c1df832d17c920d656b809d18f520be00f80110169202624684b48b63190c2d8467b86e600244048abd174619ec5f48b2506da307c3bc87571b1220bc41b8db0905f2af40048ba306da2c9433d8c1f0ef21d5c6c4837306f210ec3828be68cdf1934158412b86da0e546d241278a8219ba002c12b000a049a404c18906e620244178b1518b620dc41a8d36906f0e1c21d476d8eda0e5241accff06d2027421784730ee21d5445380e8905f06244178713187520be1b98809070e10ec0c48713101700245748c7119ae0db404e842f08e6329c3b8480983120bd2400c323077d1ffe2968e1888ab102422f8454849b03fc126437386e62e423e6c46b089d1f1e1c683931975112e3bb844a86e70dcc5dd871317d10266004809916851ed6010801301650a6e298829a82ff44b40bf80430076053a14cc09b02a60a623d6c7ad0e01133e05c84ce8f6313b440280e9066a139c3a887530fd21e5422a862b04351ce639c8b588f5f19a436c47ad8c2a09e236bc64d0dad) (ReplayFast.packedGroup 6 0x14ac258465d83261c74382865980562a8a323c1930c8e1c740158a368c8f1b3c2cb81930c222f9c322c71117dd18ee5d581368c3f14948a2855c8c230df437b45f9876a456c0bd45cd85160c7458e45cb86da05920b5c38702d517261b881668aa70cac746428d820e0a32205c59b081514e6764904303d641d2299c53b0a7a14e45c044ef8b4a0fa2272c53b0a7a28a2267c0c51c55132e00b800d016512be8a384c6895b2f2c26c8bdc88ff141427b84b4887f333c26c8cf08877145c402441d9c4208ac0b6440b808e0f9a146c49305190e7676681eb208d0e3e2cd83e6870b2bbc66e809d14f10dce2b7857d0c210d0e2d1917c851b0a343494333859e0b341bf81c286630dfc6c842f5807e020a15dc03f1ca10ace15d82b285e70bcc19182f503d207d4755432385e607dc0f68eaa85eb3abc0f7900085e70bcc17a81e503e23aaa17ad05703ce3b6a179d01d200e07ac75a42ef85de410482481f71d750bbe1778ecf03da3b1a177c1ef03d641ea173c09d15850b763ac8d7d06c10196032805f029d0ac616e8df8855f0e54156d15b05c50aae3308672853f14b4377429d814217dc82d8832853302842fb865c84fb13ec3c5800a84ef03fc078839484ab0a245c84253835231c2127c36105ce09ba10bc6cb0d7e3e2a0fccf9f0c6a3e8207ac2f301e9077654781c50b461bda0dfc14d18c506ce007800d01a9066e88186450a1d05fe7da8fc303d23ea20bbcf691ec207a47c3416b8c06199c37b4135a33a47e437a412b86420efa07ac0f5024f191c14a40eb8a8a032430f40e186da146c8db409982a60554557406f8ce22c72015c00900de323c5f480e1170e00ac67f836507220c4c73c83b28057063c03780e1170e00246478b1506da00ac04c88371a6e11cc217809d0ee21d5490b80e8813301bc070800917d200ac1be8101162a2e1c075812704aa0262093c06f162a0024015837d191e2fa461781a91d7a1ffc33d8d590be2416c34840998012323c5f48c2f03520df40808ebd162a02646b685cd024e02e48a18f10824f06a41be836d0a6209a437c85f10c9a08643c987970f361ddc3c787ab21e207e4156816703920a1c199828909ca32ec0bd83210236448a04cc009191e2fa461781a906fa2c541968299013103ae0048c8f17d230bc0d48b8718b609fc8ee8e11053d03860c2800900de323c5f4818919fe0c4c1b280e102b22c5417a86e5106e0e1c69b8473085e02743b887570eaa1f2c07683b300da365c1c587c70ffe04d41928483029e41e40bf8f3681c30614004806f191e2fa461781a91d7a2c540758d6f031233fc14283131b2e03843e38325037d038658a8ebd0012323c617836b1d1e1cbc3e58d370f2a1ea429882190dae1d1204ccc8f17d230bc0d481010ffe402c6ac814b01fe3e9a037c00900de026435586c30e16323464588370312063c0048b4318f60de441a80e1186a03961d1827b119d03861cf8dab018a35d2060c09d02ee10ba037c713013201bc5dd8d9705ea20dc1c38cd708e6030429a875b01c208140c28b59073e152409380e5012e05aa093cb59132e266c3ad866723d617f429a8b010b060e1c41b823302e20f4c0a487390bce01d466485d3080903960b882c7047503863268cd708e62eec61d838f030a2d642a487311b5603146f0833106761de42f381e703d61962060c099106e335c23983870ffe33ac574815306da10bc04e87710eea1d5407480bf0182065437183ab017a33cc2a084890b6e338a06cc399024d03064058c3a80df063c0374073818a179a037c09906f21c2c015843b00de01cc5888d3506da10bc239809d0ed61dc43bb88390eaa03a405f81891706366c1cf854902f60e8c253811b077e1854190870111aa1a0c266827680e70de421d827d00121ffc400832d03120efc1c583a301b203041b6812b070a07743b587710ede1e7c40e87ab01c23eec78a8043095a457a037c09906f200ac21d870b04f601bc5888d3518ae0db4217839d0ed61ddc0c491bc80df026413d8379005610ec13e87ff065a0624060806f09de2ddc06c836d025607743b587710ede1e7c40e87ab00e6038618481f103d607dc0708c3880e710ec3ff81dd070a01ca06cc27d159a2b6c6ef8aae80e709f41b6812b042e1dbc32687ab0dee0aac11981e70dbe46c478f406f86f210ec13d87ff03120304196827d074206cc03781f103d607dc03987ff018201b41b6812b03ba1dac3b8876f0eee1e7c40e87ab01c22cec1cf854901b205ea060c25302560e143b587710eee1d54076847306e6311c6d58b6a80df0b543ff843b0dca09f4107800901fa05240a182af05de07ac037838500e72b34557839d1bc101be13e87ff05de07dc0f581f100ea01bc03986e308fe054c1b6812b0ed61dc43b790f10eee1e7c40e87ab0f6e038449d893f188e313459d8c531886147c244839f0a9205ec60f811f0f82030439b840b03360d0c143829d05fe12941e684050d9e3d22070c61b073a093c128833b01c20ac4072863a85df094c09583850ed61dc47488755064603b42398c4683670cb413d82d506f20e840c487ff08761b9413e86e3036610fc17781dd15f637b45668b07155e2c2c717847f08e614641ce848902aa15246f0877b0efe13c40f7881d083a18ea23fcafb159a39346ba8e2e85df1ffc21d827d05de)) (q (ReplayFast.packedGroup 6 0x1ba437286291b2610ce116913c863339841f88d8c856b1aec3668e5c854f0fbc73042658dd21b9c0cf83c70b52160a129ce2108f640da0e7c06305e907362fb85f5151106c615a8814833b03346e841378706149c8f2407d854a12845d0405b8822111a01ec22b233500e611585e48063016c01c80310c8e1b4c367828502d6094c02d8057007a1d143898bee80b700e40188057007a191c2cd859d0d9e016c8628137050a01f415381491f5504de367859d0b36191c01e8057006200e402d90c5054a0a1403ec0390d9e16742cd8647007a015c018805b218a1bb409b405b8c5601f481c90e320760a0c142906d048e09941078f97033a016c3c08627039a0b5c0a28ffa80fb1274376828502d61a4c5ed40398b36165c8608057007a191c2cb859d0da61b3c35790b1206a437c15284330e3e1e5c5ce403180ae1abc36786d30b0a17542ce85970b3600f403e87b903c600e483b81cf2112403437682a5006100e684390b1206a00e486f407d8b2e423c01e859b0b2e167436986cf0d5e41dc0e7900d21121bb415283188063403401881b11e4e083c03e41cfa01e424c3768432826f05ac3cb8ba680fb132c8f59215174d00e601c8b4880af00f403e86470b36165c2ce85690b0a1b4c36785bb0d5e150409b8057039e158c31d84330c421c2231dc62b0c423ae22b1c62b0c423bea219c039093a0a9431d8b48839f16ec36786d30b0a15a42ce859b0c8e01f401e85970a821abc09b80571daa3ac477382a51d92073c3c2843306330c643898ba90b222fba0e7c73f0361015e1f881cf0ac6015c39845638c56188486541cf8c56188481640578d5e00b415281b50f021e1431388210cae158c31590c3210a0a0c123825f20be015c0e74137826e0fc486041379dba3be475b8ee5093a0a9401c8137175606d22a0c70503571c7c5e0403d80fa166c2cb859d0da61b3c0d58541007a1bbc1f886d71dd900f62a081ab0b36165c2ce86cf007a4304376862b205e422486581e52076418a01ec1ab0a821674367803d0dda18ac81c909321c6079481d906c807b165c36790df03561c7c2a086470b36165c2ce85d50da61b3c24e903503ca0a94847906922020a1401e8115096e31b22a0c6cf0da6165c0d590b104a71bb485941ab84a601f432385970da606ac3c585410f1e01d453b45418356094c03e86470b3a1e4c22c8a7700ea1db467e818b16ba1e6c34e8cf71a0a15041cf85e7018e339a3cdc18b16ba29dc03a8c9b2456339a3c9c78b0356094c03e864714ee01d423b8ee88f17094c0d5874500fa191c2cd86cf0d261e5c6778c7309a60c2467b869d19351db626c84d519de33dc2a9869d18e60c2464d47458c8e166c2cb85690da61b3c2dd87450d2633ba3a2c745093a42ca3a2d0a70e6318ac31090a88357094c0d587310e2630ca398c7450da641dc12986d30e261cc23a2c6d30b2e191c03e8253050a1e2c3c982530da61c4c39487450e621e5c649818b0eda0e445c647978b3a1b4c3678e4a8edb0d940c883b30eda2c6a3c9c7130f2e1cc6189830d19261cc465f478b8da616742cb807d04a61e2c3898d5f0f261e5e55380750f1d1e4e189855319251e3e88987088f171b3c2cd82530d261c4c6af474580562a8223ec039036d06ae323859d041e11f43a2828500fa166c2cb85d50b0a1b4c36786af211e06ac0d485f704261e2c90e81f11d923b4c1eb87d9026d1e2e3c590751e4e079401d910120851e2e1eb87d7104204dc8494745850a403a23ec20f0c8e166c2ce86cf08fa1d14142900c8e8b127439f901488fb1b3c369859b0c8e1d140f8859d08fa0b3c39f81491d92127476947458e721cfe10782848e73420424e907488fb1b3c369859d0b361cfc12983cf8e26324a129c07d0c8e166c2cb859d0baa1b4c36791eb0b220a7c0b5829b0dea149c129847d0e721ca41e7873f86261d121e7cc7b079e17dc14290868e731ce43948c848e730c4c0d4901f0bee1ca4695447d88fa1ca4611447d88fa1ca460d447d88fa0c4c3948bf688fb0f3c236847d2145094e1298c0509b23022129c25318da334c572847583520a72129c2530bee31a466b81a908ea11f4818425384a60f3c26c8cd684a740ac26c825280fb191c2cb859d0baa1b3c39c873f199a2ecc8f58591053e05ac37b829b15be319c6628bff198203fc0d480a10bee3ec403e8f168e7f1ce42cb85d50d9e1cfc5e486f50a4e1ca45e2473f8d9e1b4c2ea859d0b2e166c39c873f0e520c4c3c5829f02d61bd42938d1518261d160d487448f171c4c691473f8e261cfa3a2d023093a406239fcd230b2231e239cc6470baa1c7c3828cce8e630a2c72f46ef8dde40ac0f88ee48e5f3b5424e8ee08cbb1db41d946478c8e1b3c2cb865d0c222a9c0c987111541191e0c986468e133b743158ede8d57079476046478e5e00ac36786d30baa16742cb86470cba1c2423b80750e621aac2428ed88d5717542cb865d0d9e1c24015872f0c2213643558d5e8e63184426c84d51abe35a42a9869d19260c2465f472f8e2200aa384c6110326346c3888d228ddf1bb4773902f03e242aa36bc6ed1de11b461cd80c50a7a179a361c54b23851aae2cd86cf0d27052425b44cb89964582341c6831d6e3b740f28ec48d071a0c0f881eb20111a0e80f81e720b119ee38e8705154519ce38e802a8cc3) (ReplayFast.packedGroup 6 0x15b41e3840108f61014038815108661b94304803d06be0d341ad801d0afe008c06a8e7302be1a04121915f0c760b2433f86df0e2e1a4a0afc57b0ada18242ba862103f1054622c806d02b2055c44388a10a8e031c2f3839f116501c61e386bf0802156c202847b056a15ec2b6802302be493c36586e5086605641a58dd51c8644bc306925700e2083c47d884d116e28cc0ac83c7013a1ae46e781511b851b2e1e386bf080211ec202802302be493c2bd85750ada182436586d708660d341af803d0c42090c3408e810c5e3a2a36bc3c70d7e100423d84050046057c92786cb0af615b43048e71032617cc38f89888d9715ec2b68609138e21ec04e86cb086639c431a8db48d9736e431a8db68d7f0ad435f819313091b162a584c68d7f0ad438989b48d7b26a44408dc111c91aee33f86de83f3284c46f89d90c32031c0fc46b99376031c46546938be62702340c5f30bea244a33bc54b0991195e16c88ee8c8f0e8c3f8463b878e0f2c41246278a4e152c2ae4181803a008c0c042b5856a0fac00e80150105150639485408c2b0fdc1f890be8bcb16b492d8a008b5b1c4438e8a128a831c444d4450b8a621be218cc9e50e2227ca15ac3eb056a0c6424244e987de3baa18cc2b5078e0c642748d8b086513e604e89cc89d30ad41e38319247610ca25cc9df0e26263a219c3c9079610ca251c525245110ce2ad85590a1d0ad615a83c71dc60fb477442b587e20ad215fc0c7183d0af6233846f13750ad61e383f521790ac62b385710c19099e2459181238509961fe859b22f1017e29384e8807b00f42198e6a807b017c09985a90dce1b9415e82c7057e00f4357867704ca099c285426580be0af401e8133057e0fe4285403d84ca00f425185c7056a017c09982bd057e0d341aa86e5011239043774265807a128c25c82b500be04cc15e82bf058e09948cd85a9078e1ba41af86e7069a1404372835b0a0e13e481b82b1086e09042f185ad03ee15022d6c5ad0bca18543828be08c2b13440048a368bcb2f8c2688be88bc71a6426345ad97ba1c145ed44f98dca19c427c8be50ac72fb43838bea89f307dc6c6403d894612e402f8133057a0afc026803d0a020d5427c835b0a0e0fec15d81cf010638842da8061178e470c17d86b90306345c651812314ad128e15a805f026600f427c86e50a0e158c1fd8e210b6a128a2b1c05f02660af415f8265007a363473783f90cad12e602f8133057a0afc72742b580be04cc15e82bf058e00f412986710b5a02941fd83f9056a393c7378d8d0dca12e215ac03d00be04cc15e82c7057e094c33885ad014a1b5c1fc82650d9639547298563056916b623d82670c4e142e36586c91ca5128e68c8d210e0e347a15ec05f0266466c25185a90a1613e428384b504a638841fd83f9206e10dc21a835f069a09042d685e30c6a0af22f1cdaf077a0cac14186e50d0236740f780dd0c6a38dc12e8dd88b5b13e428384b50dca37cc7438e8109421afc376832b1ab5128e02f84a31c420fe4737805f2336128c81b843706be0d3421a82411c420fe41fd825304ca16a41e386e90dce16b46c382bd0bc615060f68d7f172a15022f1cd991b0e1b1428085070bc616fc3148d948b5b017c2518e2107f240dc21a85e503ee16b436f86e50d25178e36d84c717b22f7c2688be48ac716fc2b145ad8d8a18ea25cc1f70d25128e02f8133069a0d6c58e443380be18dc73980891c89099e13385de854f1324353405f80be0a9c31b8e72854f017c22c82a70dad017e735874500be39bc2ce8d8d07fe45e430a8e7680bf1d14219803d0dd21b9c27c86e50a0e067c7308e6f078216342ce805f1c361aec6f784b91cf6201c25187d10b5a1cc42c145ad8b5a16e42dd85bd1cee39fc71985e30c7a0664396405f86aa0d6c727876100be16ec2de85d31cfe38cc17e86bd03d6191a02fce4f0b3a10cc37486e7033e160c3b68e450b3a398402f841b11ee108c6d7476d833e1b9c374859d0b0639840f58e451c66017c8b1841b1ba636bc21180dd10c11d8601e81db0caf393c1aa835b0b7616f473f86571c651d1631a84328d771b9c37286ba8c2b00fc30a803d06be14041aa81cf1ca2020c7198dd304f201841258c411492060c0638b36886739cc2198e448e631bb44f647098dd20d7c1aa86210c4a170413746ef877e1a0236bc6e90dca250235dc5a7058e0afc84e867e8d7337f40f68dfe8d272fb43828bea8d031a045e08bbb0e0e2efa32bc2fd03d61d8215ec2bd1b25142e0248b60888316f417e42f590f617cc43042bd8866360a02fc50b09f210cc01c8448807b00f41f5805f1c420c62153c50b09f2110c017844080bf0a9c02f804902260782153c05f07d6177c01e826702660c62133c4f90a0e185a02fce6f007a0fdc6c6403d807e00f40f08133054e39ba01ec3eb00be391432b803d0149017e02f8e6f0d26391202fc2f500c238140318e3300be374c280835506b6099c0c1830503da0b5c17d8a2f163e031c5d6426787d613e428382a71c9e388413382bc8d270bd4031805f07d60d7c1aa859d22f209e4242819305050bd61f582f48caf39841f68e6a807b142c27c8089007a111a323c2d9176118ee3668e5a82c71dd40b146278dca347c3828d208a8315046ca45e58c6a39522b1c6291cb101ee35c807a88671ba437284328a83))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd406a860d08f6038a3c9c193060a068400981a510ae21f418383910a92215417d811b028605ec06d876c8f1f0ab41a287ff0716064c3c788570ec2449c4c5478f855a0d143ff838b0eda1c4c43e8d7713b51db63bc87570ec21db41ca86da8edb1c4c4f747678ec20c1c448839512e91d864498395132112ee09e84ba855b0ab44ac8191111e064c0c58951117a214c1c887670ec21daa3b3c8530d223a243b642ad8ece0c140d08013034a1ffc90d80db068a0d8c1c3888f01fa24340c58143117a214c36182fb013625744a782ad02c11e2e2048e1e8f0319a487b47678ece062c45e4767832606444a8888f10a60e441b48767121a20dc88a89528edb243441b895281b7149c14f8669096e1b7c25a80db13651d9e0c588bd10a60e4435887c90ec31ddc6bb89548e8b06840cf82f311111cc60d2819f12fa47fc4a7415782ae1b941c48758862f0a8c18b87328e5b2484486865112491bbe44e80c711051b6e38988b08daf239c04d88888d9713dc2f74381860e0e0235fc45d23811af61b2831307651ae604f809d159507360e68a410be62912340c483090a0fe4224466384ea12e4137430b802e003405a42e582460c2c344839705c9195e01180a50aa5191e14591e280e301c421744658a7e119422b463b8b3244d2310c53d099d17a604d8cab244108d61c186f8844f089c11a8360835706ac3828713177d06ae0d58bee8bcb0b6c16b904e8b5b3fac16c8fdc8b0700ac436457f810201fc013457b84620df41424575870e2c040b5912f0bfa10822b6c641000e19fa198c54b0ed102362f4808d082d005600a83308a83005473442dd802a0b72085c01502150aae00a82aa825b005409640cb802a032a27cc0150cc5033e00a80ce869300541a444bf802a3d5a25cc0152471115600a89f8889b005448d4433802a3e0a210c0150b05009e00a802687c700fc0e243cb80820f8a1e3c5b30ecd0a9e2808507054d0af62de91fc856b159c35140578bbe16ec02b85da843306a410c4259863a20a20a8c66b2429005600a854104b222040c9871102a109660c48259056a0af413d83c6857b064c0a8844d031e064c0a88621057a1c4447242bd8326054423c8259073603140be877b0eaa03a42d682bd0e2220dc27c42b583260ad40a843c784b20de439d897b0aea0e8c1028dbc857b1c444594259832605440c782bd04b2145c1e34259857a064c0a884330326054412c8459031e0af40c483c708aa1c8c40288d9018e27521e3c1930afe054215ec19302a2096422c818f03120af45d783c709721c4449688e51166201406389de878f1c4444043198842191c0f28dca857b064c2f242b58e461c445064259856a063c12c42b5857a064c0a8871105690af61e38401032617940c98151057a12fc1e38403234640c42bd856d0c1a0f2c5d792070b22184427986cf0632131c268863a857b064c15e8150847b0d7c11e4647a08207a483d463b91fe257c0d4891c847b00f411e429986e20a62310c53b0a7a23922bfc7231159144e71d817c856b0ad44da43c984f6191a12cc57b0ada0f241e38259088605b4298860a897f15d42b683c70bb2100225cc5170a262292251c387225d11563918922889b1c444a64073873601ca219c72310e90bd601e84be859b1f2c358424d88ba479a0c6c17b22b60e520b8c38902e10606298854e82bf0e0c1664015802a0546015887080e311543f4876a804719c4579401d8eea16da00ac015031a149c00e834b225e17c4005884c803b008c0a8818c802b008c03886bf07fe063401186bf08f6149c2bd85750ada00741e483cb02be188400a81510a060d2c88b8e43225e18346c581811bb603746dd41818c32186c49b827b0971057e01186bf08f6063400a801d02a2445c0ab815913be27344728a3f116505463728432802b1b9400a8fd90865008e1e4818d0a4e0f1c0a88443004600542518607032202ca0a8c57b0aea06343108527056a15742a6818102be26c44da89ad10ba231c30c845d02a1057e0c883c70806057c0a4863a82bf063403885270aba152c2bd856d05ea18341c386f91356193400a8023016a0f1c201806d0302140c3728575032605340a281490bb204dc54780330afe0a0c32b844d06021fe4143815f114227444c78957062609320afc54d0af615d4310868102be1ae442d89a9118a26241cf809d09d91ae6189871312d91a06340846b08ba2182340c6b9217111362ba856d00e2176435783c7080601b40c685270aba06042a6854b0aa21134340886b12ee274c91588d08d73153429b86190d79195e4798713121111362ba801d1f7e11340f28657109a23ec23590d2889b15ec2ba862120ca3db4835844d0971195e0f286568d030ad41e386810d27130c7f646819f8e491c856457f847608142bd85750c4212e42bf88810e26216a2bfcff908d6253430c909885eb0f1c201818d0a4e15442b6857f0faa44bc37a838707060524142867d0d5e0ad41e390851f7a423c2c691a483f309ec887415f8046007406a88b31142221c0af8846831b0634509871f032626a20c6c7050e26064c4d1415f88d618640a8c0c71f3901c62bd85750ada0f1c35f840108f601c40a88867108e055c21986e50c42220430482f50c323a2a0a8c3c70d7e1014038814d02a206340c388970e2622ca0a8c6bf0af6) (q (ReplayFast.packedGroup 6 0xe941c58345175e1be43ad85310176247c5018979127a2584454809913c626fc371828903fa0dac3b991b8817719340b7875b002600841bd83450df214c405d8025175e04641d183a1074a0e2c17282a112d226044708949139222c44f7836b051205540fe91b9014203fc3b58da10f790a860128013023214ec15088bd125e254c311885285431b8c1b582a11192233445f88bb110646e414481fd23990a861b586e302aa0a84451893912ea26f40fe862c854305541b586e3033e0dcc4988971112207f48dc80a101fe1dac1508f0486e70d54446893501fe02847834355851205541b586e303fa2e443de87790ed607041ca884285cb0dec1d183a51252243445c890b1232222c1ca876b0eee0704427416f8c9a05bc02f82e512520c8e490870d123d0b960b7837b07420e8c1d2838b05ca259450488d712fa250c371815505122e443bc81c110e50b96326805f068a0b9437c852d0e1a25a432989ee85cb19344b086530e86278a0b7c64d06f60e8c1d083a507161cb4327844b06e60d545078a0712ce236c4bf89450dc60a240aa8b910f661c34172832302de27da1aac44b07420e941aa86510af90d5632e86b10c9e16042bb86a50c9a006c0128a090c160c8c0b7814113ea048c3478fea82df14ac1aa8353091646fc2a5816e889716041d085770d4a1b042fa90e108961c1450446c1941e1c2c50346b192fa19444a7465d91ae194445e444b8ca225a4343894e86f7064c225837b0c1627f43818a0286f70dec22581930dca283c503870d13fd182e38c8707141115f638189688897112c1bd86e5016a182c1bd844b016a1b942be8a0f0e2227fa2bec37b089602d42be819f0e0a25a40d48e128afb1b9448289070af71c1c480444b86f60d3492043b98e06240a1bdc1a3034a0dec1be844a86f70dec0d181a50772112a1bdc65d06f624941bb857b124202d42be457b924a1c640c9891e86f71b6c32e857b0342067c358831906f617c43da86c107fa0ffc0b685f50bee270a360c0130036020a358c37b06ee15ec3da86c1016a1ac2360c56f0b02067c33c86ef0be2067c8c486ed0d82281a377cf310426405236dc57b0cba0ddc3a286ef0db6064c35846db86ee0ee43a286ef06f6004c01086da8ddf15bc2c086790342067c473872d0ddd1d161dc8377016a182c1bb80b506f6004c01086b10db71b6c05987448db706840cf82130db51d160d0819f1e3a3a4c0f38f108d630dec444890512021484425921f0ed61ddc0c488b50a7a133c51588e88cbb068c0d2844a8c9f193c50389670ca627a2327c6b112b2193c4b2457b9c861d642bd865c8ddf405482681e71da51b6e756900b03d63ffa36bd00b1d8e079c82046b18ca219544f3465d86ee197443b819310da1c64439465d90ee02d438e886c8af7390c2bd87588c1724942bec71d123d15ee2be856f0c160dec0098021016606840cf8f2f2026412c1dc907d03ca1b5a24dc1a3034a0de4225ce4306c10c8e4fe89610ca227fa18dc3a506fa1d6205ac193016a0bf617e899f0e26283a17ec71f0e0a2692156c0c71f2502d60c880b483a305542a3878a81b711ec2ae40b5831602d40c988c10e26238205ac18b03a20ab405a80db05f90c160098021016620dc18d42fd8e2621f206dc01b0042062c06a82ad03a20bf405a839100260c1441b80b301b60c8c44e888b089635da06dc5770342004c2c081a50ffe036c3d7834502860bec36186ac8647004c01281190646031c4e7891501fe026c78443239dfe3d4c04d80ff12310c1600d80210316035415681d105fa02d41c88013004a15ec08c83050cba2262182c39106ca055436d8519060a227437785471aee10246e6849b1ea50c161c8836506460c1459286b112291b6e4518b25139d19761b2865d137915ee2be856f0ffe0a7c1c3860c85fb0c9405a839106ca149c0c5801b0042035417e884310aa218c2bd86f923ae0d141d987c90eee45dc255922f10a115ee3268669070221a217ec325016a0e441b282fd0af6224444e8d851bc515ee1c8836507660c8e1c887c90f961ddc3ab8d771d1226da182c39106ca475c33483b30f921f2c3bb87571aee0e544e742fd803600840c580d5029a15dc2b78013106e02cc8bb830501c61b5c23d85db05f90c160a685770ade45dc071847b0bb60bf44768e0d11f10bf60d0819f037d02d60c9818b0026067c010889310ae0db405a832511e225bc1cb898b1bc62c943bc89870eae20dc3b080b312221ffc14f81a9013615ec78840b590ae224c009801b004203544c580c705fa20dc05a8987013a3bfa17ec8571126004c01080b31222026c77f41d1855a07440c988c1062622d20e8c193060a1e3c15685270dca004c012819f00421e4c0e891d7106e0e1c33480b5225e1d6408c85f1001623c4183876d05fa0c8c04e86da864706840d2897113920bec08d866485fb367c1518da283a31e4c0c981a10346074417e8549073e1d14449891112de0db404d83230ed61ddc41c8665183e070416d80bf0f5a24ca3a2c2fd06ca0c1c487889101360c8c3b58777057e25ca191c30500261d9c0b080fd01b50bf64d2830713010746009879303260c140d081a505f60bf40a1814501b6004c01080b3060a06840cf828503a21d1419186d711fa1e5e07f8f0683a3149c2be85770ade006c01085db03a2) (ReplayFast.packedGroup 6 0x245c28d8c9f0d2117962d78549073e11461e180c71aee1dec894846b08a116062b785810a4e157427e81930bca1c4c4c945e587b247440a484028b0315ec2d78549073e0f0c4dc80c71aee1dec894858108a116be0c9871310b115ee2bd85490dc605541e188650c32117422787eb0a5a147c0c888448aff064444f457b883215241e185810afe15ec2d6c4510fde1dfc60f457f818e15ee389857a8adf15fc38f856f0b07064c4d3456f873e15243708155078a0f0c0c9898d0ade21642908a7d1aed16062c0845d08d6217a2c0c9b908e621922bfc9d702aa0f141e185470afe2844371839f0322064c2ac8879115e26846bb83690ef22c943ab87bf138a146c25f89ea8aff06440c98879115e26841c88369164a271406dc52501b515f61b48b248af7064c4c64577a3561f0a2b7c19103262252161c2c30ade1c8439387151ae115be161856f1a021c346824183819e060a2bac009154115be38387191a0505be04e816f099d057e145815e8a5b0f0c1e287be889b17ec013442195da1c14577440f8a7614f45bd437b86f6347438e8d2284f3081413c43bb869e44421bdc7110e0a346a1b9c5bb088a00c493141b58552196c0da4013802614b21a4c0130afd0c6e00985748337004c0cd410b8026042a155c013055504b6009812c8197004c06542fd80260dca067c013019d089e00983488347004c1bd419f80261132059c0130ff5009e0098420804b004c013401b844e070a009c0130036067a009c19f002602cc0124013833e004c42b419f85fa064c1dd40b5894200d42074025816a068c0cf916d004909561c1867c80430d9401040b5863602d40c98582816b02d412a43bb84aa160a18dc0b505f9095638e8711141d006e009801a816b004c42583bb04aa0c6c05a856e8637004c42583bb06360956372825487770eec1c382848adf004c439872510ad154e1d581568637004c18d886c8a5b0df406544f98a621bf217ac063007e169c17a44c181de0164395440f81de103a17fc69705260bfa25fc4ff09fa16bc8b891d0897715740a588188937147420484f086e70c7c1b9435588d20d52113c03d044d0bb601e82ec88fb00f42604455864a12ea225c52d0f0110c61bc8bcc883b165423e432386a20c8a1f1c03d0c610236218808c877316741f1423d869a08f21d2c5ff1ae5093e1d3824e86f70e9c22a4373874e13e21b7c22d08390d2618f84be856700f4159406f865601ba191c35f06910c163888bdc85cb1c445f641a58526192a0d0c5532336008a0bac291025e448a0abc6e5140900861c88abd05c5006e394872510da02d4439401383421b94009801b00420e1c0d281570eb20564924849b05ca09ec41b827d02ea11e447a88b51112070604e8170834b0c8c1db81c10167063c1824021802600840d280b302ae0dbc1db802486ab032421d41a5834206941aa436f83420d5618d802a834b1b941be81a503820edc17281570eb209f445a888911ce145c23c8805018e23e2191c2e506371ca438889a485cb06842c142e18a7a188a150c36d085d09561db827d0eb106860d080b50326267438589a4834302d40d0421188e6072e8768e88837f06fc18c40b5826e02d20e0c1a3033e0df411d8024834b0564372831a83431c4c3928a0882e318840b7c0c51c75034e75f81e91dd502ee0a987c90f961ef43ab82110b91026629a8170804b0dec01280d3068a06940cf832905960b240a1866b0132068405d86cf0632241c48281930af5034e04c802506f60e841a285770b0206940cf86a501a60c9c0a182c881a7068419380bb8176034c2d68fe481a70b842f290408177420c2f28fea813300941bd83a113020a5c1a280990d5e0ca4398897f0e0e064c4bc409987422604385897c804b0dec1d0856f0b02067c04c80250dd6034c33c80bb121e253c47681a9202902ee1bd83a302de25a405d892882df15bc2c080250dd6034c33c837b074215dc35280990746067c0b7890b125e250c47481a90d0e40fa0b7c56f0b021bac33c83b90342072c82640d3804a02d4382871d140500961bd83a5004a0e8c45d88b9117a07f41b583a1117e0e2c14488e10dc621240c9818f11a6220c0a98773244100961bd83a3074200944b48929130202ee4a489070342067c0e581a91ffd00961bd83a3003600841d280d302aa0e841c5802502de064c0c782a1017609540e088730e1a21b212ac2890dc61de45c8832282df00941bd83a3003600841d280d30742004c0c780b3054205bc487885504aa2242150c013004202cc4868853111e09560628e8282df1b8c0aa837b07160a240b78779038221dc4278baf06aa21a20b7c37b07420e2c0b78b91175e0b92012c37b07460084009802512162514497885104aa2ebc0c7893902322234059809b0f2d09561d189430e1a064c49e416f92fe249412a8966817725f4386897881330dec1d183a1074a0e2c04c80bb124a283c4b388db12fe25140fe86e306d6055414487350ef2070443b40bb81760dec1d183a107161b840b78155054225a4494898112920dbc0fe82890e6a1de4310887c85431c1c05d416f81760dec1d2870711c102ee04c816f016a0dec1d183a1074a0e2c48f8a0311a625e449e896113fe07f4144836f02aa1b8c3de876b0176063c45440bb94f621b204cc16f016a19341bd83a30742))) (q (q (ReplayFast.packedGroup 6 0xbcc569803d043e169c1db86bb056f0adc1b046cba1f20e9415546458e3a1912301c189014d08260b586dd104e1a6431186030636082436540af8c0a02ba0fcc27b040a0de48e481f88f2f15ac2b985da8b13162489046bb904e1aea3c9cc4f0e0e31423c7c71d197d1e2e38e87111abd1e062d386228eff1c445bd47738e222ca23b6c6230db91d9e1de80a68ec3031c625474d8c362dd23a1c7111911029e05387290e431c4453c40a7814e20dc2bdc7290ec1029e39487590e52029c3528760814f1ca43ac87290ec2029c21fc6fb0cd61d0c34c857a814f11e42a884830e52029c3888ce919ba0e1439887710eaa1f8435a83cd087e1d3407640a78e521d8439080a709991d86388871d1a091d6638887231a0502be1bf80ae8e8b13d45a047438c06164239bc5bb080d1cd61c9838d1699192e34c864a8e6333c463a839515dd1cb66488d5d072a2c62395ccc515be0e546334553840a154a393ccd9013a2baa333c39514a9182e3888a9887030e0453345e5870e199c3054433886602a4012446788ce11bc54243a18bca0e8451645e586260c3452940a7827604c405385e48e4314d434c831a8e3313d43e247158bde009a381c5670b760fa420246058c0a17fc013443388660092328d1c70ca11bf601e9252843b025410e84150c451b062e985d5004d11a623484711a51060e1d581828cc31a54301464b89160aac31183df0cc110ce21990ee8c5b12443254259827a0962055c13b0c59029e05380aa8cfb11a42388d268a57122c29585b48c5b04c4012457f8e3a1c8c5c4453b8e221c745c645338e221c7455343a1860e28ba095c3a10255109e3818533078614b441b86ef035e109c21883210a7615fc36087230cfa34c404e8e0c8a771c8c58645338a5a06bc1be80e5084f0f0c377852d0e06194c2998427106e154431686fd02de14ea381c189035d1bf63888d328ddf063c0d746c18e4632ca358c723184d19f63918d448aff1c8c5bf453b8e223152260c29f0f5e17ec0cf41af8cfa06bc29686b10a7620dc26083c30afe1b0404d87131a8e13b45c046db813613b2360c71318511a1e23d83d9080514ee0c5853a8cfb33e43588ae7035e14ec29683c3106e301c04d8ce103162d5c1cf84ec835f06bc34387130e4a359a0d7c52d0a761a1c1e186b10cfa06bc0c584c0835f04dc0d78713161e351c592818b17011ac60c8853a8d4b0e1c3ff4687878633543438b5719c233e409fc0c70a8e0afc30c813e8d0f0f0c66a853b0a5a061c5738cf919c21a1c3858cf48d0f147c04e8527026e31bc15087710fc223ac2f885f7225e0e1c603465b874a009a055c0ab004914ee2c7865a835f0da41b28ad4835b06b40d7853a8cfb1c4c6994631813e17dc10d46038c0617f4013458f8e521c4467c452d8c62064c296858f19ed19e61b68166838311c40e046318a5a358c3888d688a5b18c40c9852c8ceb01840a0465d86163e52296c71f0a590f4e1e9814e8cb700ac1e1456584f60c9c6fa453b8a761592329c711161d194609984488c9f456c91046318ce60f0a316c4791a5d16b63888be28b1f1c4c6b4457f8e262c3a260c39307222e021e0c3c107cd0c7e18f84c084530c7c1144577863e163a2b2c31f0ac914ee18f873683bf0c7c0ef40718a8e031c038452d8e0a33e2278c3c519c111463888c28884f1c445c043c58a8e0f121e1ca9d07861c4c53843c383260f0c54e43c58c3a033425591510d7d0f0e3888a9a8783004424a431f8c620f0418f8450878318b41e084f114221b8429684510a2e054c1e283c3065a21fc29d892b14f6109c3b5453b8a5a114428b8153078a0f0c0c4843111c615fc4a544f187821144316852d078a0f0c383922d09e21de43ba832d0aee48844938189086223743108946884f16b43e043c18c5a14b4228851706fa2ebc32787710ede1dd43f087b709e227c421389cb0a62153c37c896b0c9a0f02213c52d08a211bc213887e89e314b4228851702a60f141e186e30a7613c2327c62d175e1144327871113e1193e316852d08a20e54318896b0b220ca42a7866b0a62272c419892b02d617f426886d90c4627ea2d6c53d0b5918c638884508c5b18b42288711134d0a4e14992428c5b1ca422846238d321a54013460b8c061bf21e0c52d07820f1407f84a48af70cac36c452d8a5a11422b7c4c3218d15561048207235914b62aa857b0a5a15ec44f8557031222140aa856f108915ee388818f030a269c43f89dd08d215ea2f2c143013115fe29e8a7d0c4114b6394889488a31144296457790f21c1c43f431f8e46282a0afc31f02bd14b6015886e884f0f041e1809d0a3e109a228c19308a214b44d3456f878a0f0c2b780c70a8e0ce42bb452d8326114442c898d0afe1fbc3bf82bf0a5916be20880268b5b062447145838cea4432228c18b08a21c4c43f445188a2160c389857a8b0711dc23589ae8af7238c4ee83910adf031c2b74451831611442bd871311c51606293855c8af7064c2bd457f8a8a0f0c30c87cc8af71144296c18b1185114629684510b0515be1e1854722a605f2228c52d13ba0e44296887f0a8e1142296c57b0a920f0c296845908f626e442f80c70b5914b62bd8549073e1b8c0aa85af0b0215bc4dc8d770ef214b40c8851b113515be2c085af0ade15243718155078a0f0c41b85e50afe) (ReplayFast.packedGroup 6 0x28a41e28a8a802b029c027801500e6006430180518862051c1bc827b025615941d18205099a0a9c40980c4803310c41d1827b040a0de425383c90b8201440d8856502561e942668019018b049c0dd836080e7029c0278431029a01cc301818f016306cc32e856503f101ce02780a7094e1544241827b01c610c472183a3040a0de4384824f0f4a063c185404f869e013c03681bd106e005405880a6809f06f40278837002a029c1bc824303ba062409580730afe47cc06282eb1ece0ba42ce81eb0bb23ddc072c147043902c60c4807383ba15fc23c86d0809f06f441b801503ba11e4027806d0c061b442bf404f802a06f441b80a703ba090c039860301ae15fc06286210ef61e8c1de80b1031e013a058c1dd03920944391861d0631013e41b81dd0c421de43ab839b0a7a11e40628513012e179c027814f00d603940588109022210ca072c28d021e10ca058c83701c9013e09d8131028610cc8fb800f07ba092c02781b90c261eb43974073814e06f441b80150aa2177c2428479048607740c480d70afe14f4062817100e63e6c04b806d03ee0ef4058420983da0f1a072c613042e03920dec015014e06240de820901ae1544241821e84cf1c445c5421f86a23dea0eec72304cd06f6053818901ae11e42a88483002a0edc1de818f03ba0b1c172835104fa06f47c2903103ca07cc7b78f9b00c609aa0eec0d708f2154424182c705ca09f40de903106a23a8c0f88f84837b1b941bc822d043e077490386f706c206f40dc85b086a31c4406442b78e462e2a0eec6e5045a087c15b81dc869f029c0c480d6856f0adc37b43199aa21c1c6a742f3a08e07a484b40dd9efa3b3c06e8f2c85cb1c8c17242c78afe1c8c38e8b1718ba070469c424b8e46092a027c143028a013c05542678e3a3172125c71d1ab5090e3918562843b16ec266420988d21c3433e41e1880e100c2cd8788834b024490c417789221a7c0d240e58e221cb200ac0a706f203940538177175e20dc00a837903c20efc1a8855108f2120c3128209043a1a642e985bd099a05141338711095908760b5831b09ee092c32f86f10e2905fe57b84d91611032606480c50ec103265ba80c9167905de0538379002a1cec2a881e1077e0d3c312817700de05fc8f98645043a174c36584790906090c133421d8dbe0bbc18c8081151d05fe0538379002a07841df834f0aa205dc037873b090a11e48f9864504ce051435586df15260c620bbc0a7002a0de40f0818901ae18941df8351069e1cec35784bd05e60fac8f9864502ee10641d2817f0baa1b0431186fb0c5a14bc2b0847904ce0fe421c8539099a43bc11d80ab00520b1c8b784de82ff05fc18c41778aa211e42418267028a0524040807f241200940bb85d50a5e188c10e84150bde00bc81887b30f150bce2a886bb0f150b1e29c849d093e0bcc16387391da607ac82642f39d4e3eec0f58fb284cf0e7483c417782ee1b7a11ec55106f5078619680a683631b9c302823c802b029c1bc85510c06005431283bd041206c42e9831b03c2092e37b86610db1078627b865f0de231dc36041b18c4a082441b848301ae05ac37287a90bb61b642b8866b099a06c49038233076e051416a813122d6363c37941b189ea13cc2f14177880213bc2034015814e1544312801502ee120c24283a50d96192c2e9832d0db905de0538645002a122c30180d70c4a0de41db83bd05aa47cc0bb83a50a56192c26681450286155c099914082ef122c23c81770486155c01e822d043e08ac2ce8d8f06c207842e9824b0af217bc0d884f7096a053c2da813122d5092e31182ab0db107863d486570db20784008916a848711840a2814904cd05de245879f0dbe08b410f817f058e19c42f7813309ee12ca00ac6250aa200541d285a7090a1d9c0bb822d045605fc2ce86c107f2188c5cc916909e611220bfc6dd0f021b7a0bbc0a70c06154416a91f3076e1d9c2d3848507d611643228625002a0e9406b86af06f212f4179806d07fe0fec0a28149010201fc36e882708661a64302920906ae090c04b80ed0ea21ddc321858902fe05dc3d0824b0f4d190e3c986210efd0bce2428d7b05e6175436086230dce2e648b486d909e6190c1b0822104461a022d3c0a70c8a189400a83a50c06035c1de85a7045a087c115836f21de05b41ed83dd0c4602ac26645a785aa47cc2d38557028a1aac2ea86230a5d1aae3d484cc8aaf155c34ac6ab2061169e16a91f308f21e7a00ac60301ae029c2a8878b090611e432283b7077a0b548f985a70f6a17542e987b3206200f410f822b206e100c0a280810a5e01fc1dc821d0d2a188c92a854100291ece35583fd0a5e20ec3d946ab8d563b640f390548d5707c435547b58aa21aee26c837a8b4f0b548f98479077a19143c585510f3e1b7c41386bb043e08ac2d3867f028a087414684d906920dea3d9c7b3093a127c0a48fd28f6743240a484a11f951eb60f587ad093a3c8c06e8f748f5b3dac06e8f208e5f1cbc3d6849d1f16037479e47ad9e6603747c047a78f4e3ed23d0c7a11f511ea634c80310bb51e9e24f90508b131e9c0f681f3200605242c48fa48f4f05243d381e5172641823d3cfaf20511e8624f901889df0104277424b83d242ec852824b093e1e4a3cfd0310f371e6c0f981e520e11e6e85b81e920a91aee36f83790c8a)) (q (ReplayFast.packedGroup 6 0x31c2f44553872a305a1b2c36522b10b0638882c08a631c4464144f98e222b0224cc36d014217dc2b1416786e2145405081670ee21f843ba8153093113c628a87110bee09346744499893216da078c0f10b9513a638e8711192502c626880b089b704bc2eb434f869e17ba25dc3951a59126624c86b4882b105459e4107863a041a1a7c531069d12b62c4834e84ef0db413b416f88e605ba22dc52309750e6e1a78d96852b0e441cd415982b2154a053c297014d03e607c8294840f02a410341b5806a06d2161ca8b08b62a52127c2c3049d0d561be8013053609a42fd85d30ed9063629e818c80cf019c1aa44ab82960262253cd29018e2a2a24dcd430caa320a174d21f05d10e6e1cf839b187d0426097810888df1c445a2439387262dd2079c11902b603ca233ce75228110fe1358a8a882b062461f43838c3201221bdc64f1c15057e19583830dca041c0af42598d3a09621aacfbf0b7a101a137c26f1f7d041e1458237020e0b160ae837a848b0b1412242e9882a29aa137c5c3099907de83b8ecb03ee42320fec4ad0c2a13a20b8c4f523b10546139826f0b720c8a053c1dd00e616c4053815102e207f40c7853d08de0ba4563816f07850ba617083c283fb16c403980a702a205c4296818f03fa2be460c84a70b2217c412483c283fb1bbc1bb818104d217c40fe83c304921ac20fecac7033a2bfa0b8c3770dde0f0c2968aad03ba2cbc14c824916e22da20a8c0a702a201cc0fe8015031e1c4423782e904d605c2174c711148e0a6450e41fd82a2029c03985b10a76063c133843f0e220ba455a415182a2029c0fe807285271c4414943398e221c8c69d41fd802a07f41e4818f06aa0ce21e4c71115150d5629e84cf0ef21d5c910871118390ce63888afc83fb005429e818f03fa14cc26782eb0ef21d5c910827d8e3a0ce20fec3770b2e168c0c0826903fa164c1634151814e01cc2d88267002a054400a818f030209f43838b35156a28a41aa8b74858718743a6415194422cb40c78aab06aa2d9a095c711166902b66a184db1aa1029e03985b1014e1ca4056846716ae060427884aa815b1c7439480ad06ae04ac1e483c519cd04ae38887290cd610fc3ad8c0f00a20a6457740ad8e5206048a480150aa204ac1c1866b09f206540a880ad240104ae2f0871d033a3032053c0730b62154416187290e462d6c24d812b014d126e41b8c0b033a3392039c0730e2230da039c3170b6218b424d871100e631845d7843f18a2134462a449b8dd60c621a8c46f093501ce31b807308f20d4428b8711100a2fca31bc18f0e222b3a316c71d0b6215440ca8317233e1ca461e4603827a1a8426645b18b621ca40c48711187d16c62d88729031217be3888c74852b192414a42a78e220a9a2f6c71115b117a623c843a8bc31c7467345318af614c42c445b18e5216c40c487588b9b1a2453345b183121ca42d8871114f215ec35b859119e217c41248c0f0b8313440ee45b58e6e1ab22d8c189030a042a2d7c6850d1e29922d3c0d91935168e298854f0221165e41b818105e5164e2f881b080df0dfc03745898a9e15ea2bfc61d1aa5081e10390ee849307f40d8406f865619c403785cd0dbe1b6414782488af30e4426f45778d2a18dc341456d83de3d722b1c2191c0e059a2b0c16d1f720f7c2d74535802200340a0429180960f92084c2910212473a260c3250536130200cc3890a6a47c400c4557881214e226fc36909bd041e083810f004906e60dc80248a7314fc909452f9c0e0862213c52309690ece21382e2861b0c341d942cd84320c4c3ca82cc89bf0e5418991828967147c2fb80a1106646bc12644ad8c2a3b8a255c72919a90f2639483c8894f1c8c69841b58b2606d224dc479149511a63888a1c858f1c4416344678e3a33da230c7110e3a354a0b1c1630fe5109e3be884101b1105e197842e86f7082c1bd436786ce0d945fc4415947a20cc50b415f8cd6057a1fcc39307222dba053c729014d0f2638e8cda856f06a41d4426784ce0ada1e3c7110e52303a1dbc7110f1d0bae2a8871105d50bce38882f2851b1c44146439d8e22291a1bdc3a7173d0de63888c9c86af1ca43888b5e869f1ca43ac43398e222c6a133c70d04cd0c66388871d18c10c5e391871118bd0c2e2bb87da85e71c8c61842eb8ce630ca174c29916690b1e3918b1885831c8c65e42a78e463242149c71d1a790a36391871d1ae109f65598b7316660d54513417b8eee055420484c7099a121c08d87c1067205ea128c251082d09ae35c8a1d0142291a128c5ed06c1093e59c86191679049e064812684971b8424d401b8b46006a121c7a90bbd087e23c8466842f0b0437e41f98b2e17820ddc6cd03750546195815083d70e4439a41dd802a109a0e4c6970525071e367863a81770dc405d41bd8b4a15b20ddc1f3062d06c61b885e882570f14672410b8e222bba058c71119e1029e3918cd880a31c4466e4049949a186c54a40458216026200cc1c70092011404c4015814e0de400a827b07460efc0c48565031e04ac19680b100a20062058c3a304f6081405887a5001a0c2c0fc412794a228a40668a94809f049c5284015814e062400a804e82231c44088413185e640c2093ca95095628a2027c04f106e14ca088c7231549013e0398711009d03163888a2880e71c44528404f952a) (ReplayFast.packedGroup 6 0x4ae04d809d171d0456293831a822319a440f829e8217053436f4101802a29cc3898aa2819f0e9c0ea9167046d02560c880948197032c38f87051a05032e6b887131a0102f638b80bc818b1c2c3928d04817b1c945df4095831e02f43898094817b005432c40b788d6027c2fb8519049a07443f383410f3a18c2058c0150ae9002600a800880f30fac03c40ad8b5e168a015c0150056293a053c0150055026654a84771a25025600a802b14e501ce53080c71951014630c8a8c809f0e54669401986fe0c7416281070516465411b81b8802b154400c80150af60e6c027919f0e5217ba027c7290032013c00a83570b620eac2bd86e50aa20e6c2f784ad0cd6164427984f7065601440b58159040a034408a828f0306033c331812d04660252028c015021600641a7805100e6027428b83c705d21dc43f084f080e70054390404f8e52006400a85ef0aa20e6c2bd919f2309005600a804f00e6062435b809903ba1c442688b7a813300540278099030201cc0c483af0e222dbc88d8b3509662dd204cc16700e7005402780990302087c00a804f013216440c080ad00e61594194815f233e02e42f88711014e2b2c57e85151609029e053809d0aa2120c79b80b117fa383461040b1813a4884259829d0ee22f5c0f88e28814f3074253843a80e700540278099015a006403980a70302467c35b84d10e222c240e08d2c815b013c04c80ad002a467c2b281810b2217c438882c2815b005402780a70d6e1c442688a98813314f40278015003204440c78327058e0264179859708620ce40b780728133044423c8111031e0b1c21d80c7009e005435b87110159005600a81890a7500560278099051a005403780b103b902660278533051a0bac04c81a1031e1e2c13e86910ed61ddc05b852d04b20a4a05bc04f051a0684058c4d10f15026602785330032029c039837b031e09f2027c04f03120064237404f81320774268804f01622ebc00c87428133026400c818f0bda1c4423c8bf90876031c29840b180320a9a04cc0190e222972027c4e90033013c2bd872900320f1c00a858f0aa20e6c35280b080331c44394804f1782013c00c8357030a06a402787290e2229e423c801906ae0dac2a8839b0af6042c28b809b100a158c2db80bf0be230fc14f83ab016202f40d74019852e083c027857b018a00648f5875b0e521c4453c84790aa20e6c1428bc1035240c404c832509561b5421c80b7037e0ac47df4099809e1ca43888a7908f20a5c107857b018a00645e081a920620a142a8839b0eb61934908830906f2120c8f5875b0b3e0e242fd80cb0872067c04c86dd028603262de8300818b05cc2a88195009f063c062812b058e0cb4218804f0e222b2a027c12b047a0b1c1be8297018a0cb4218810109f2013c2a881a9019211e41d440c9847a0df409582c7018a13e40d48297065a10c40808551175e03240278479206213443298355090904ae11e80c5009e05fc1968baf031210c40c681b102561c442a987710eaa307404e82ad184106c6027817f065a10c411e8baf031a154c3b787ab0ee21e643aa818906da026c0d880ff042a1dcc3888248842b06a410c82150be20cec33786108493026c28b8479100a0ab4253849917ad06c6027817f065a10c411e8baf06fa063414b81010aa209241828471056d063611e8189175e0cb4009818d06320e54268876b08a21ddc1aa8699099a046c095866509b230520c6c23d06fa09a42f88189175e0cb4027809b244206c43b58771066a1ddc3cc82190ee635dc18284d109b216b41aa8bc282ff145c11e837d009e0b940bf833905421dac3bb849905e60774218832103120b04171826682ff09a441b85f105e6026c2979220818b013c11e80c5058e2ebc0c480c902fe1c445678ab515fa0b8426881dd159505fe0628711047a0b1c5d780c9065a05fc26883550ca503263888b08818b013c11e83af018a2ebc0c4818d019209fc38882990b822cd214cc3950ed61ddc31085c117e509fe207831704920a843b58777099e1dfa124c7111a5903260648711082a0a645b740c9a4421dac3bb86210e220d4428b80c91009063611e80c503122ebc196837d106e09a414d85fb04920c6426884510c4609fc1df84cd0716046c0c6812a86331c446124249847a0df413485f1018a2ebc196804f04920c5c26884d90e2231141aa8c54862f1c4462840c5809e08f41be8317018a0ce4150876b0eee18840b3c18904cd031613488370be20924179404f831e08f40888baf0c160624272832d06fa0a5c234804f08620e7408080c5079202e40508551043e120c6d9903102ce06a451a40c5822208f41be8189018a11a45d7860b072a1dac3bb832d002609a426883c306aa1a6436e895b08aa133408d818d0cca0e5c533404f88d208f40888189175e182c1ca876b0eee1c44027423d831e09f40c4823c85270edc6f18460847b14cc146832d047a10c4175853b0b12118211ec53b0a7a145c299828d0632133c3bc87570542172c9108679072a0a4c07e82eb012e1e2c0ee84d5047a0f648e88467091a123c06b85ff0d82081c1a4840485cf0b9c60045cd9bc639f464e4365860e0d922dbc5171d42487a2a9c2a12442154a2d1c5cd1549164e192819f0db90b0e52382c3143903a606380e9234e05e228ac515013e23ac3ee82ac8b13)))) (q (q (ReplayFast.packedGroup 6 0xb1e27a867681cf0274063845f01ce1d443a987770eae0b0620b8d76856f130c786424186fe0902133c3eb04cd09661f58258854f0fac1ea429d87d60f42126c3eb0499030e1f880c28533173c061429187de030a03ac075018509fe23180c284fb11dc061426b87ea030a12ac4d70185094626980c284930fdc061424787e6030a074c54701d108a615f85cc81e30db4078418f84d6063a0c0c35f030104362cd8298801304340044137826e00220bdc54702f506b60cb81ac84370dac2b1419b825a066a10cc59b052108561f680c283fb115c275845283ab44bc12a86f483a306bc903852c8203064c08041c1a1ce3fec26684c3035e017c29641bf9fce130c84a41b19fea130c86d419f84a2143a028c0511531065623280c2831f0a9c60e418d976a2c845e0813f176d01261c180490c3a29420c4cbb9157203fc5ce418396b61c4c5c5417f88da030a0b9c725037d02b605683c282bf101c0e880c2823f18f40da410783fa030a053c0a7002500260048013812a004a068c0d10031030e0af817f199e057c0bf8705199a041c0af817f042a05cc534811f031a477c5ff810f0136062c06184c1169e06247068cc282e705fc0af821502e6062c5a7417382fe057c5348173031e1de40c18cc2831f041c08f815f02fe1d5c3958215026e1c146664185813a1e420bfc19302fd060e0af82bf169d057e3898184823f06440bf41078e16047c0838cca823f064c0c140c383221c4c0c9818b169e063429381370326067c6338cc1198e0a8428f80c30ed60abc3bb81890cca046c5d980c909322ffa061c18d06da054c2938543030a1b8c0af829f23be04442f88487033a065422c8713130633045ff819f0a3e387c24c8833100a0304206876b01860a7401687770452047c3324185830a062c0d88ccf16ca0254541818d0722063c68984ed0e3e026c6918837182906c60c98184831f063c685419f832629a20cec4f5136506561608ac4831f0e440b9871f012a06341b48e890eae065438987cb014e063c293854f18f21af45e541958e4a0e446838195031a0da45928d0e832b06440c1418f9a122d8c5408b251a21063657b81c103261c4c56f4189831232540c9824883131c4c652417f814e05fa080c18f014e004e15b801303120402009c19d04fa08640cf8195031a004c13f419f878a06c20cec219031a075413f8705033e20dc0ce41d5832a0634123801380260e8c467837d043506760ea819d036109d61a282748127024c1b042b58ad60ad2153c20f054e10fa160c20f0582286404d8af0858b0a4c146c71f0e262a9a143c287051a29d2161c27b05ce026c57042c184f62862149ca770e0a29e2146c71315490a1e392870b14f109ee04e809f005509de24f829284d31804226425780822042127c70b16bd09163898b8c847b1c1466e41678e3e34e205ec0bd02ce2faa066c24f019a2e5c30d8bd6819b033430c8b9a846b08d47528f7103ce3d9211ac2351d3e07a474e423583ea15b2106c20d20ce079c819420d83ea07bc80241fb906e03120e8c1d107ea0fcc77541dd80d610ca0e8cee907ee43320e6c57f18c106fe3898b1883731c4c58d41a78d2642d20d1c3451ebd068636c80570dbd06061ae855482d30e34186410f8d86050c22540bb860e0a2413b851b01760d92064c325063617942b8869b0192164a086c5270469041e39287131a4102c6389872518bd011623d8580805700ac5618713159500ae0c981d08027029c01581a706fa1b94086827b03aa06e41de8045031e06fc1b8810f020e07740d48315053a02c40d0827d175e004c14d85fb0a1608f42b981a30c9a03fc1ca82872375043e0c781bf03aa06e41468309062207740d0818104fa12cc0d8410d839a0ef4022827b03aa06e408681dd0352407c0d8818d0e1618640d09021229616e42df86dc821b0ef4022810d059e069c33582b6821b069c0b48113021e04341bb83bd04f61bdc11e81bf03aa1be42858ddd04fa02e40508f3d093a3cca0b4c10d037e044c11e851b06ee09ec02283bd039a09a407e81b9001607541d1824503f6095c1068169014209f416091c503020ade15b818c85830524341426986b61b943748e55238a0b2a10dc705033d073613d81d50be207342fa819f06fa09a2083c107232905a61b8816904350116053827b008a46748fc8611034d01160228009034f19ec0cf40458012069c1bb804504f60754058c26923d609f414e81be808b00240c680450e0a02c2022c009031a09ec0ea9201001a003c01781a7008a06fc14e827d03020ade38581a082c303b48758160818311cc06042b1866a2e12153c26b01362bf20e6c1cd0faa09f42fb81d4851f0a3c1958e4685330ff402083e6802b1b3400a429387de1f3c88f8266802b00543e9428d802a298a13fc015149d09f600a8a8684cf005426e4259802a1382126c01509c5092600a8ca0847b005454b4237802a2de210fc01519d5086600a8a22842b005466441dd802a296a0eac0151485074600a8ac88383005457a41bf802a286a0dcc015146d06c600a8a908343005454f419f802a2a820c6c0151545061600a8d1c8307005468c417f802a29fa0b7d01b20a607a485741678e3e2ef20afc7131989032e38f8725162d03160658717018905663828b5c825b1b9c3748026825704ac55b809f1575) (q (ReplayFast.packedGroup 6 0x40403684bd001a01fc0408243080211641be83d50036001424f8277006e099c3fb912b0eba0a9c2c285951fea40cc8ba8297038900167e684bd0d9a09643fa87e30ec6205c1018fb71f4609bc16982d5000a0a1c17980e6803705247e48243217e0f540068243010201fc0a283eb0a1213340a68101097a1b3412c87f703c61ccc104902704de0bdc8c982f103ae0bd400d82d503a603121eac00d048610041be8459028a05340a480950316040403684bd215e1b2406082d506b23f0413b82088183039c1ea8a25156203045b643d5850e0bce1c882f323a6349a179c2cb160603061b480c085970e448e94243828a00341f584f507120ffc1bd400d828a1334121800c847b08f412382ca847b433410a90be82ef08f40bb400d828a05241fb80b3099a0f540a6818b097a103c00682f322161032207c4bd01063944031840d85ce1034104d0bf21423fbc104905e881b127c1488ff5215e08dc03982d720cd101e007801701050fde7e482911f990fc61c4837a877f08dc63f80c714b1039e0738b5a847b1c7c11e42cb852242f20cec2cb033a48f40a382de865b11ac5a94321a0ee3b2c822807b212906764118389033a131a165c14305bd058e28d81630949032e1c483f10196101c1908101065a0b2c0808321050e0404190840701960cb41fb83bf0e2e339a1fbc5f1080e0b0404a8101019604fc57742c1830a1f7c3f387770eea0b02196ccd914ea339409f8d0282cf059c009846b19a1059e239845d14d9039e66c8a7515d6039c67240cb880e0c8404a83f7077e059c065839106d22c9438f832c880b0404143438587120fc2190c18b02020e241de815906420fdc1c483bd020202541c28b1b1a0a0e441b48d53164a0fc469e438586420fdc1c483bd02020dec1938713080a336a190c7050e3e0e241bd832702020c8420383f7012a0e1464e8e0d19d1101e1c483bd031604040ac4405827e339a1fbc389077a0fd608082c487ab122c1ea43f39e9e3a6c0fa8f1887e30c9c1bd427584ea32da1f7c2152109029e86b824721a100c62cc80310db1022e04580a68327064c053417182e2029a1afc35f014d0cd619a80a687db1b0c05341c18382029a1f5c677014d0f5641280a687a344cc05343c9901e029a1e3c427014d0f168ea80a681b7036c053419d833a029a087c10f014d0efe31380a6808b011405343bd8b02029a08ac115014d074e0e980a6876f116c05343318662029a1d5c61f014d017e02f80a684a7094c05343a9a3ae029a1d1cfe9014d0e7689d80a687371f9405343898a96029a1c1c54d014d062e0c580a686fb11ec053437b8aba029a1bcc55b014d0dde2ac80a6868f14a405343458a4e029a193c525014d0c6636280a68143028450b42458fda17420c6c18d14610566122815882ff09f40bf8012820f101408343158d0e029a187c30f21090bee80782fb0dad0c3e0618eca85f707940f88eba843f46c46bc815e81230924846408b8122022c89c418799be087c53783870a4e20dc8978cd30be233c40c38ae5030a1f9c3ba82a105f631b20c3c21f106e0c3c0c38236861f33c4537813f19a50646187819085f704dc17d419194de08dc1cf821f03222b9404d84ed19bd0c3e0c5821e85f71c2c6764193892619da0bbccdb0e2634f2059c2fb090a0bec0c980b305aa04f40bb84cd0d42120418a80c485f70404053854b064e1572163c26b042a3b8a134c4a1061d07e6857810d2141071e24d8d528167029c09e854b238609a416a813d038e0c747b192230bba13340598106838f09a416a813d029e2c8c08381c703f213320e3c54b0b321334264869f038e13d40ea4269863204f42a5814d0992141426686a10d3e1b0c16382d506ee09a489781d5068e0d142d282fb189244921bbc13d0a960b1c240855c863304f436182d50c2604f4266869f0632180c2a5855d05aa12041bb826922610dde0c980c4833f12cc523401380262a2c3898a6a82e305c433b40938126067a1b0c42b009612a41c7435f8a4a446219dc33b17e90d76676871f1ab50d6e29180a686af42f40618ee886ab015c3b443518e263542122c71f048905660ac8b5e849f1c4c594418383061c94127434f89423f3a1a0cfdb1d52079c7f1433b8bee31a219cd0d504923bb219ac54b095e19da196c7251a9d024e049850e86533bb406190c082cf1c940b343278642029c29380c486431a7409e8718863313d409e84f309910c5e8468635211d0c5613481d2862342341489084835306a4807430da1a6130c7f943059f32130c7ac42f3a28e09ba175c5f103090ba67c882471f1d0b9e7c682911f210b967a382911e81011e02384371fc10b8610b8118853b1e343fe412982520962126c24d223e0a7216fc0a7033a19da165c70b0e4a3372009c193002508de11b8b550e262dea11bc193046d03461d380d085270a4c1438013059629bc16f854b078629b453c854d143e18641d984c114bd0b7e1438a6b14da117416282cb14de0b7c0098a6d09e613f4334921b0ffe477c14f84b1084e285c1b18a3d0be20f3407e80a1236a109216fc51d0a3e29dc90d8a168597004c2a583c30a9a287c53c839f14da14dc30c82e1059620f416f42cb812a0b2c50b42e18026025450b8a790a9a287c332877905970b143ab81370ccd0576554809d16a1056e0ae815b0691) (ReplayFast.packedGroup 6 0x7d436480c0800709342e38107005a0cac099900f01221abc00083891732162c25e82590fc6205c00185c70ba216cc18b8215208a168425c402d812a000412685c70122057c1be81070dba1b7c34c826f228e0de4177802d06360332016c1010355000612685c70122057c1be810700020134099802d0656463c36f402d805a09342e3810702be000412981330d6e040405e402d849a171c08380010266057c12985a9020206bc0fb8ecb028e07bc0df9045022608648a385c3029e009c195831d0d510006126900f0002000e0fa8eca8003403c04a824d0b8e0244083815f056a083c765802d00aa1e1c181800100f2000c0298f29008e3de215ac095049a171c048815f06fa033605c80cd1e51093600a824d0c72423200ac14d20ee052412682b51f7a421400a908c856b0ad41fd908a856b422c1268311246a0c5a126c1010572093415a82c707dd0ad60a281bf06e6422a126c14507fa0adc1ff84bd037e09342ea82b4849b421484581bf0b761764357800d093e106419383ab01b613fc221802f201e00d412642c788b200961fe80250bbd0ae600281ae856f05247de42ab8682130c77b907303ce40f2153c0950202063438981eb15822f44594857d17ad0a960a68300853b040413ec7050e26339a13ccc3101362c6213bc391072509be1be83fb07a507665b7809d156906a619386ff031618cc0ec8a3b058a0a1c09b8837026a297414281a9148d07661348b5f19d2031c0ec854724561d4464e8777016605e426181ae84d31c9438f82470596099e1938d5317ae354409b8837026a320c14281a91841091e1938b8b16522e3409b8837026a2d1414281a9166909166af871f19e108366748c0f15de12cc66e41d1856e3d2a0dac5a507462a3c044841b088e463a0b8c5f10581059e0a281a68263062c50f40d3841a034a095cff505223fba050c2c30026028451e410d9e8a091c7a3410b9e8a09ac74b41098742297c518830914a903360958a14814f2ef45938bd5157e2f3c51c836900e10036053845d0019029e08081670e262a542398d28804b0404012827d04fe026604c871314d900960a282df035e0c3401285bb219a16fc31780a6804b06bc1868149004a042410c80cc8213010408681b507cd033608581af061a1ab40a4814d004a062c02083df0ac20a7c084802722aa05c41d284330c4a018c06791b308361e7c0d540258216062c0d7830d0082476c21e85a12296074410c86ad004e077c08485eb1f1e43bc01280630686176c1428131014e09cc0664219891a18fc1e341d1864e0e9430282ab1011042e02083cb05720f94336810a836b444c86780a70c524332069c0d31d65047e674870519cd02961c4835480f70a1413c828280b30164077830b07ad0146776805104d6433a028c3390652177c02b811f00a22c8c70d86d880a33bb408f804d21c201441ad833103a2130c7fb8e7108fa41a4052842b028e3f3c7398e7121621acc03d90de823f3bb4870805106b60cc40e884c31fee166c81a917921ba06d47e78219023e141423f86170daa42c415186ff175108660f381f120d2453485841b59ce639c410c411f892e1abc7e781b5023e437a0dace731ce201ee1bb800680a3166c710838f206a012c7e7805121be1b5485882a300f6304483440519f9e1abc1a7863d036a01d48bc805121b9090e56c871315a108661bb83610431088e733837a842b42343179090841730143898c248123024476542098be63372101c345225d07e638f87131aa507a6674870b19c9055e30686090446055a0f1c56f1fdd077e203818b21e907160948145075607142dd882a838b04048bf832706f60e240ddc1bf035d05c604a84ca82530b1c1ab4125906e0a12073c0610a6a020a042d0c301863bba03ec0e7010a16f42dc85bb21ca3bcc0a68005028a04040d781a720de07948c5925700f9039e042805d0b763bcc931800502020a140d581af0d4a09440c3871317b9021602e85b90b76030c87290c7010a120402e4085886a01f631590e080bb017413f85bd0b760854135906f218e3bcc020810d0106177c0a68061020242d41808ffd050a0b5c3528c970e3e32b202ec5bb21a5006e857829121410016002814507da02141fd81930692032c05a805d00360fac24885090a0e0434266814d029212f40738359241e0bdc16982d50416229c167807d20663eb481c86cd04d101f60928fcd21b20a8c03e41258d9a06ec0f98fd1054a2e92073d0671f6e401436687330f06096205ad19b206e02a41af408580ba006c002814507da04340208149016638843a38359200a41b47ef90671f6e07cc05a407d8d8e1284643405d828a0014073801b028a0534059835920a5006e002814507da0434020814d0292062c25e801b00ba02cc7288e210e8e0b3c03e80851f9a40cc86c81e50169021616b81ed05a228bc58f8bad018e3d5203ecfa31fea3f5c7fd81ed00f9017600d8005028a0fb40868193029212f41fd8349019601747fa8ff70d9a16cc0f68587048a096202ec08507f606641f6810d097a017416b81251f9a03bc8b281290eca1b1c0ef90d9006a13bc0b890330152466a092c6cd024a0a7412c401b828a00141f68041079a05340a48fc11fda07e400d80e787f60b7a00dce210e8e406c85981e9016900362358012800b05140a480950316))) (q (q (ReplayFast.packedGroup 6 0x44240188039006609b40238737043a06ea019c09504e20784195814f05c201dc6c04031840a0c9c22382410a1a098410b82b300c900b6011837d004a466c014815f0202181430385d3018900a6193802306fa062c012807f22aa1cf422380890499008e0128023057600b4083859d0bb60c3c08391b3010a040401d4023804a00a40198009047a00c40e791b30bbe468c1dc827300460dba019c02d004900a60128029005b04cc710919b0b060404062852b00dd00a60128101006200a40168033020e02142ce918d0bb609cc01dc07d024a0b1403a81a88067062c080806d000a05340a481cf01ce06bc1399257050a08ac41b84670066076c1b9807d034e0c1412884c3046e01cc16c8fde8067062c22c82e702020b140ac80c7053a09a4674402d805246cc0838005029a00b44f086dc805b0404016824c805300c40128101016606bc01491b3020e00fc0a681490106033c0308647050a2a3c41b86df096e0954128835c80630404141824d061d00a61d38029020e073c03d8272805316748c6807b02a100960148033029a00942de803b0bbe00c42ed403b806600a401282bd0316018c11c85bd029204041be8081004e00ec142860508661d1426d403b849a00ca012c033004a0932013c08b21e900960198029004a0df40ef837d2366498c1b98101050600140d7814d00da062c03d83a701ce462c0d381e50062176c03e81a920d5009602080270b7600940c58101050a0a0c00281af0292053401d823304620f4420990f5028a0eec18282a5061a069c0e882c901be042201dc18b02020a1414181490e8a05b48aa80a9038a05141dd80fb0691009e08082850076009c302859b075501060818265075500ee2b4857108220e942ff844504ca0f22019c02902020c9c019818b0012166c01d83dd01b60fc4280850300ba174c360804b0da61ab402082fb05060a141d38175074a016c00c8221249a03d40ee40418da60104035404b805200ec019805d0d82040419383f1035e012c02081bf028e01ae8078ecb03e241da025c03302020c9c1f881af00d6012c17d406b80660404193803b07e206bc014805d0d82174c06d85030a0200241ee83150b36062c141828506460e9441b805b0c0a098c926822f0152056403581470aed01ae08082c5060a01ac06382dd0cfe070413e81c680bb040401680090b3617642dd80090b3645742ec810105f603940d7804b828e06fa020c10105060a1412f83a4807700a4019803b0012166c2ed85bd0bbe46cc08080410d2a0bec02e826b03523bba020c6d5076d00ee0808029006600ec0d7800900ae062c1c7840b0366042c0208147061a0c1413f80df0131010601480330012177c01d859b0bb616f4080838f009615c40c5814f05f6068429a812505060bf433f403b80ae002419380cb014a45a42058446806700a401d803306fa015c0208ef300520df4019803b008246cc04281010351023e3898a948083030c81381f103ce42848a6905e80770df48d98033010a177c02b8101099a06bc8c581e300761b540a584b700821bfc0d4807504a22a62020c0c31de500ee08084cd035e0df40d381f103523bca019c37d00ae04042cd85db0b7a00cc26681af231600ec17d81a700fa130c0f28fde80770df402b8033099a04040d7859b0bb616f421a8051086e46cc2ef8459064a1b540c581d3038200ec14281a300f602fc16281590dda01d42a1808f0bce0e4464d403b820213340dd4033828e0df42cd85db0b7a10d421584370bbe04041938d7b05f604941428377028608fc0d0870f069a06f2014c0290066057c21b8106806705140808005035e0534014803b03164554020806301060df4200803307b610f405181a70b86483c19180270f76203412640a380c6040400281af03e609340d88285101a170c32d4041817a05ba014c079029a00a406080af02dd00a603c824d00520df420083db00f2040400281af029a0a0c142825d00b600cc2e1804103e6059a020c101000a06bc0a281b0805301e40a4814d000a040420c80a7053203340318083002200a402082e5003608f41fb903308b20a8c0cb801505060a140c5880d04ba083c1d282e7010e028c3a5874f063e1e1c0db841d0b0a3fc401381d70ce9033614c80c0817b02f4057c1f303da4012053c079080e040400281af028a062c87a80a708b20a640d880150182018c057841f05cd030603c814d02de02f681981e520cd02be08082850506081400281af02920534031903b2202170c20f83a5004e1814057801b07ee40cc35185ab0cda0a8c12883be814f053411e810d05d200cc02080df22021e6a03cc10102be0df4083843501220a1411f838701a60a0c12f805105320fd403a862b1de9016e19380270c0a016a017c327082243a401783d080ab13fc06d4053845a08ac1ce4047804e0e940e1402d83f60a12004c4030251000e080817680030024000824d00a6062c00185c70122057c1be810706f200b41778046805b04ec09e8101066a47ec7df871b091612442b38571018a0fa40ea860d0366081413a400980020934029818b0202000c04a85c70122057c1be8459020e053c1f6819304ae09bc08c90370012403c01680bc80a704040018095000209342e3809102be0df422c81070316051c1f69037201e00b4023c101012a1b2431780a6805b) (ReplayFast.packedGroup 6 0x2545548041065a05640d780490a36011c11b9129098220fc06c8b468093010401d8389012a0e0c5548159106e2cac04d8b5316be18640d784fd0b921dac41c80d9168e07240048b20808f14dc273844e808300ec1c182930e2628a201dc04b007601041438047016200ec1c18041050e011c31280d706ee1c947fc8d50808301341c1803b052a14dc093817d0ef644a40208a9500921afc1628837002501061c1803b012a189406b8053160a010456740538076014c023c3830c4a035c023405380a61abc026838300760a5429b812702fa1dec89487790eae3a2402d8383024e189406b8389035e1c7c6a981cd18c206541be8ff880a71abc026838300760a5429b812702fa1de43ab8053106e3a2402d404d870600ec093862501ae0a047bf83770c663dea01dc389012a06bc27e804b009a0a4c54a8a1d050e0b1409b8a5d00ae291c2598021002600ec0e480091475015e026804b058a0a1c09b8a5d0712025450e81af09e6128c18d816b0d4a17f454c82af0076013c128404d812a012c0268ce900622c141c8871f1aa2354c09b8c8300ae1a946a184df17ad015e025804d19d21c7c6a980311aa204dc6418391012a2c14610809b00ae01661668bd680af3084674871f006217dc1338d28809b02540258537018e11ac02b8aef009a303c04d83710f61013604a804b00ae2bbc279804d19ba0b042f885f309463412026c057018e0e2402581af0a6e20dc0628d0500ba01346a0817904520e2c08d832505fe0162026c389012a2bbc2908375035e13f43bc877b0eae20c489483b50e6203f402683c7032a1934930405d80ae012c41b8d05018a0e2404a8aef035e14dc28080d106fe327409183970bf203f4147805980122f0202bc0c7009614041c88e7d0e3e1c943bc87770eae1f2402c805706d2084402d883700ba034465f81690355017639280570422016c41b871f079e1af40d5405b9a7605dc09b86a5097631f202bc0950066015c0b94059872202540258e7d0eee1f2427687250e3e063c13c80550066015e09b82430d7a2b0202ace7d0eee1f243bc875707221b6c619813717f20d941ca8bfd09823092029c09515de33a414984f3106e128c0b88cdc8097012c3898292809b0df425f404b809601341cf8389012a06bc29b871304fa2b8c0298c0300ae0a7c66f869100aa1dac315877710722e8c3804057812a012c3898ae3009a09f40298c03013613cc27e85f100aa337c33484b50962052402b8111086a20b408540578cd204dc635809515c613f471a803f08ea2eda02ac09500961c4c571804d04fa014c601809b026e31ac28d821b176d014e09b8c6b0712025457181af09e60c6c352816b094617f40c382af04a2325c027c5d30b250136018871319c9012e1cf8d770ef644a40638619009500961428025049a015c048404b88d607f2023cc3f19d201061bb8ff8807f004c04a817715c2062c5a88cdd073e334415f870b09da1de466c82c30eae04dc352804f18d100f601186de804f0d1409a4023804e008c0a6815e804705340808027090200f441b8022807b009c083803f04a6120421b803c807f009c0838481086e10ac19383e10656194401ec079035500ce01984208077297c3898a66807309143898038804f1b4c3cb81010daa00bc0138147007600240bf8481061900ee01381ab0752009201cc70519dd00de3cb8035801206aa019c71f037100c6357872503d1001e2158006805f051c26640078c8216942878007078100b673682491b1500a650b80ff14a9006e083814d0036052401683f7062204040d78251020e42fc0179033054600c43c2875f22ea00a2018c2a30e7e1072017d0bf006e041c0e79257007e419c86a82850576020c0cc858d04560b9c03082e5010e04ac2118058805b041c18883f7052200b481392570c6a4302016c101035e09440838733054600d43c2875f020a03bc014c1450255009e0d7805f0a59009614281be80470a14048401986fa0e12004c02500460df40c5801908020024017859d23461b040ad802707c600c4029878904e50066011837d004a00f42d4804d0266466c00c82070052016c016815f000a05340a4807f02b6150419980310066034417685bf0d4e09cc02a81b48067466c099837f006200f487e824d04c61fe42e2403182020a0c126402d804600942d4919b003204cc026803d07fa00b40688032805b040401285a92336008c00c802906fa016c09985d3033a16f42dd85b907fa00b403d815101c60124056909e805b0404011837d064e062c0128029075a00b40448222805300640118025233604cc02685a906fa062c080841b006209340af8029075a00ce1be831d0c4a011c39b85bd060204bc09c84328053008c1be80250b52106c018824d02be04cc02686250052011c145831d0e6e1102014c03100460df410f80250b52106c080824d02660a5c0268327005218940238737028e0c82018c025233608942d4841b003204cc193802306fa00f408080d100621e9408b8069005100c601285a90836008c1be802d049a057a016c353004a00f4099919b01a200641038297009a0c9c011837d02020ff4014847d015609cc0f0855f06560c82014c3f1035e16d40df401980460f64012919b026601342d4837d031600f4080881301ae0064102802902be019c01680b501aa)) (q (ReplayFast.packedGroup 6 0x19408080450012051400382850f2e0c3c1e0807c8013040441b800500c60092002c005012a027401380630046029414d8101035e043c09b86e5068a006a002c09d004e018c08081af014a00140878013012a008c14d8137068a053c016808900120624014402d80c6008c36e802d007d00a608081af014a00140138063106e00ec0148051086a0a141874029813a04040d780a5000a009c0318023029e046c0c58837021e004c0668095053600ec22c83450be2080c0e9836306961934014804122d2121c0178097009a0f341c782530366010c025802b1552084c03b8f508097146c0b291cb0949010e5718079180500be02180a9005e2b8a021c39b005f058c06180ac80270254017809d004e018c01180a5053620dc08081af021e04dc37286eb068a062c05980130037050c1f58505014e095c021804d0bf6188c26640138e26017c0098ab515ba006c04f401380c6008c0098237166a2d3407f804b060e37a202fc7130202090c0098b44807f1314020402f814a009c41b809d00c604040d7810f026e1c4c5828c211906350c04087570f960d940598cae804f02740528137005e017c04a80270e2634a45828c21190611d45eb4027805e017c04a809d014a062c0808137007e02e4389818f004e052c08082851e4a0ec41898085049d009e09b8101011e0a140008027201e3cb415482a31e621b54792408f82020a14783403f84861c4c5fc84b318f900be04e80a5020206bc0878137005e17c48f580570142083419d86e3007e17dc601802b04161514047840902a6038428d8487193d00be04e80a50076120408081af005e062c04e81010182300c66880a5026e31ac04a8ae308ea0632060c1010182017c04a820c80bf027408081af014a00ec240802f80ae17f408a816b00be00ba060c09d014a00ec2408101035e023c24880c100ae17f408a816b005f1b0434c802f0ed903060478487013a029401d8459020206bc0878137031600fc2a286e30136102459f82371656146403a836b1c3e0cfc19b833d0851023e04e80a5020206bc02e809b011e04540c58b2b09660e6a052c09d014a04040d7808900690296080818b02b202540198003014a047c05e809b00790296389871f013201dc6a9409d820200660628101031600640c180d300ee151c068800d012a029404e4019906e060c06880d3010a006404a80c080331c4c04a801915d5034e1a881e881a30e441cf8d02819f0dc403c80cb05620242052c0a502e61c4c0398d3a80df01cc04590eb00dd01fe03f8c3e819b30140c88cf081631c14639407f8e0a30f202ac07f235e02c2020c3190082188c208806a8027015400940cb8db6004a064c1d90025031e8e98012818309e400940bf854e004a05ec2c1002502ee0ae8012807700ec1de40b78396004a05ac27b002502c60c28012815f00ec0c040ad82c2004a055c0b7002502a60748012814f00ec07940a58e4e004a051c0dd0025027e73e8012813b144c009409b827e004a04cc211002501c6038801281270a840094091855a004a047c03b0bc5022e7448012811300ec5cc408781d6004a042c4ed0025020e17c801281031a44009407f885e004a03ec03b0e9101ee01d80f680f3026c0094077818e004a03ac09f002501ce04e801280df03b4009406b8076143a034c8050025019e235801280cb00ec1bd403d8412341200cc013013609e43898c0a802700f40808131012a00f40808287058a04dc52a80190026285c03483c300ce019451e84751461019601e8101050e0b14352806480cf01a41e18101007a285c03382c5050e00640098a6d0c3212cc1d98a3d14be013e08a816b00ae17f40274069807600640098101007a285c28f80670a920e7c14382c5026e29540878a6f072a1dac41c8a6d0c3248c40bd4067807a040453c403d80ce00f43898a98807b1c4c146809500d21a9401e8a9480d30ebc1434067811e02541d782870076006414683bd026e12040338203078a167c3268069022a17f42e985930e2628741c08a5c80d31c4c01ec019007a004a033c28d0032004c1c38713007b067c50e401b8eee1f241b2400780760c9c00d803d005a001a014c6cf0bbd00660148019075e0a1c162804580760c9c3ff829f0cd2011414d83bd069617ec01e8023085a1ebc2dd819a8053025400c818b00522a6451483af143a0a1c162813714ba15e451d40298e2600660808287007600641e180290202036c16284c100cb09445374019803202cc014c10114f210140808a6d0c32297c0148a6f0316287c1d981af021e0b12014ca6d0c32062c50f81550a8a0e643718095142e146c1628137106e29540148a3d05120e541b6876b0eee20e43de86650e0208040ff8121023a1a2c16d868d035a03c2031c03b01b501861a280c880bf0d14580405d820200fa02bc3450945014e2cf8156809b0c9c224404b871a02ea024c03b22d6125404940418076141c2f1812c807704041c1803b0082060a023c6a5046d01061c1803b02b202542798041008e1c4c5ba8ab500922dbc74484b30ee22cd43f082eb094501261c1803b008e1c4c0ac86eb0d5e091a00ec15309120074070404780760e2404a83831552056409b8b3f06da054c5af86e316a601040d7804716a2147c20484b3085e2cac3b586a50a7208da023c38300762d7c5a986190712) (ReplayFast.packedGroup 5 0x62c0018101030600043928001000600140338101000e01dc2a3870b001201740628837181e01e40678069012218ac3a04009800e001403980bd0c5601c41978084800f040400087250e16025457740058002040401840038d5e00060808019012a00040038101000a3374001813718ea00241068aef00ae0db42f88054800b062c0048001000604dc003810100ba001404d8b3e800b1b8c00280090a7e000400180070202025402e809b155202ec259801d008e2caa004c001000604dc0038101000a33446748c6b03162d4c04a8ae300e6147c049876b0eee1994171811b192e0184601818d0bee086a000c18b00120004389800b184217dc03a8003026e320c13b8058801700043898003026e320c003801b00ca1204002818b16ea00840278cae8013000400387131a5100060c5800700021c4c04a8afd02022dbc1fc809f01961de460e875700b5000600181370e260254000829f0d4a17c41b380b500aa062c55a83910109000604a8713000604dc002800103a60ea42f8836700aa2c2401584890156062c55a4001812a1c4c0018137000a00041b3818b00122c2455a802b091202aa004c099096601dc59a40018006015c04a8001045a17f41c381150e26001c00d8065090200340c5804f03d60024036806f018e2ad2004c5f10036062c0038065090202fc00581010506174c001865f001204dc3728005097a00440d29219001e005c00f87030282012412d8263002500462f8801b0316001c05f800b00061b94035801b0316001c03284810ba6000c32f8009026e1b940808005097a142424a80f900f6004440980530e060eb412d8263017e004e11a82ab00ee18bc06483f28003001c00d80650902000c08a85d30cbe00240068005097a004c24a818b002a204c00080a28027001c721801b00060e1c02b865f001204dc37280af00d608ec90c800f151d002600186e5003601940038005097a20bc05c849500ae183c0468e4300d5000e00381010006002401180950066022c3b58777013e004a011c101004602540194023800e000c080800900460dd42f980548047040400380030012341404d80128037001c0068101000a0d141a384fb0a220d6c00180330072054c0398489001214fc204801b0046038401286e301621efc70f883d0fd617dc043807f004e303430c82270b4d009e1a2808300050096682803d0dc2387a011c53f09121dac3ba855704961b8c682401b868a04040038003001a0d1c0198009016e01dc009c18b02b1001e009800700c6040401b4013800e018c0118101104e00d2004c1f9023d001e14d88370dca001425e8063064e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26854 : (runProg 6 (evenMask 217) (s26854,get4 s26854 0) p26854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  intro h24 h35 h44 h56 h64 h72 h76 h80 h84 h99 h103 h108 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7490,(R u1 Z3 1)⟩,⟨(R u29 Z1051 29),Z4704,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5455,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2777,Z6254,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4048 u72 72) u127 127),(R Z7640 u24 24),(R u76 Z182 76)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4866 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5627 u103 103),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2998,Z6656,Z2998,Z2998⟩⟩,⟨⟨Z479,(R Z4294 u84 84),Z479,Z479⟩,⟨Z1410,(R Z5167 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z5750,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z6893,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z759 80),(R Z4510 u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R Z5302 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),(R Z5982 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,Z7118,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7518,(R u65 Z29 65)⟩,⟨Z1124,(R Z4775 u72 72),Z1124,Z1124⟩,⟨Z1937,(R (R Z5487 u103 103) u127 127),Z1937,Z1937⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6368 u35 35) u99 99),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R Z4160 u103 103),(R (R Z7688 u35 35) u99 99),Z267⟩,⟨Z1316,(R Z4896 u72 72),Z1316,Z1316⟩,⟨(R u44 Z2152 44),Z5667,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3045,(R Z6736 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z529,Z4358,Z529,Z529⟩,⟨(R u76 Z1445 76),(R Z5197 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2339 45),(R Z5787 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3280 64),Z6961,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4547,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5345 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z6035,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3538,Z7163,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R Z7567 u24 24),(R u65 Z65 65)⟩,⟨Z1145,(R Z4804 u72 72),Z1145,Z1145⟩,⟨Z1971,(R Z5543 u103 103),Z1971,Z1971⟩,⟨(R u113 Z2927 113),(R Z6452 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z302,Z4210,(R (R Z7736 u35 35) u99 99),Z302⟩,⟨Z1350,(R (R Z5087 u84 84) u127 127),Z1350,Z1350⟩,⟨(R u44 Z2196 44),Z5708,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u64 Z3065 64),Z6810,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z564,Z4404,Z564,Z564⟩,⟨(R u29 Z1481 29),Z5240,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2394 45),(R Z5820 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,(R (R Z6992 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z931 u84 84),Z4612,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5372 u84 84) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),Z6102,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3593,(R (R Z7239 u35 35) u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4016 u72 72),Z7591,(R u65 Z116 65)⟩,⟨Z1182,(R Z4842 u72 72),Z1182,Z1182⟩,⟨Z2035,(R Z5586 u127 127),Z2035,Z2035⟩,⟨Z2975,(R (R Z6536 u35 35) u99 99),Z2975,Z2975⟩⟩,⟨⟨Z360,(R Z4250 u127 127),(R (R Z7789 u35 35) u99 99),Z360⟩,⟨Z1380,Z5139,Z1380,Z1380⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5726 u103 103),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6836,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z692 u16 16),Z4450,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),Z5274,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),Z5854,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3418,Z7084,Z3418,Z3418⟩⟩,⟨⟨(R Z986 u84 84),Z4649,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,(R Z5406 u84 84),Z1756,Z1756⟩,⟨(R (R Z2680 u84 84) u120 120),Z6170,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3672,Z7324,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,Z7496,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R Z4726 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z5459,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2781 u120 120),Z6282,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4126 u84 84),(R Z7649 u24 24),(R u1 Z207 1)⟩,⟨(R u29 Z1255 29),(R Z4874 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5637 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3009,Z6666,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4312 u84 84) u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1415,(R Z5177 u127 127),Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z5759,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3268 64),Z6906,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4520,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1536 93),Z5310,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2525 49),Z5990,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7124,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7525,Z35⟩,⟨Z1132,(R (R Z4783 u72 72) u127 127),Z1132,Z1132⟩,⟨Z1948,(R Z5498 u127 127),Z1948,Z1948⟩,⟨(R u56 Z2841 56),(R Z6404 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z283,Z4170,Z7693,Z283⟩,⟨Z1327,Z5062,Z1327,Z1327⟩,⟨Z2171,(R Z5680 u103 103),Z2171,Z2171⟩,⟨Z3049,Z6773,Z3049,Z3049⟩⟩,⟨⟨(R Z536 u12 12),(R Z4366 u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1452,(R (R Z5207 u84 84) u127 127),Z1452,Z1452⟩,⟨(R u109 Z2359 109),(R (R Z5795 u103 103) u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R (R Z6973 u24 24) u35 35) u99 99),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z894,(R Z4552 u127 127),Z894,Z894⟩,⟨(R u93 Z1591 93),(R (R Z5351 u84 84) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z6058,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3564,Z7204,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u72 72),(R Z7572 u24 24),(R u65 Z69 65)⟩,⟨Z1164,(R Z4816 u72 72),Z1164,Z1164⟩,⟨Z1975,(R Z5561 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2939 113),(R Z6472 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z310,Z4218,Z7745,Z310⟩,⟨Z1354,Z5097,Z1354,Z1354⟩,⟨(R (R Z2237 u99 99) u108 108),Z5712,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u64 (R u44 Z3069 44) 64),(R Z6819 u24 24),(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4418 u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1486 93),Z5248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R Z5829 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,(R (R Z7006 u35 35) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z936,(R Z4618 u127 127),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5380 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2635 56),(R Z6122 u24 24),(R u56 Z2635 56),(R u56 Z2635 56)⟩,⟨Z3614,(R (R Z7248 u35 35) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4022 u72 72),(R (R Z7600 u35 35) u99 99),(R u65 Z128 65)⟩,⟨Z1191,(R Z4849 u72 72),Z1191,Z1191⟩,⟨Z2039,Z5599,Z2039,Z2039⟩,⟨Z2984,Z6562,Z2984,Z2984⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4258 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨(R u45 Z2300 45),(R (R Z5731 u103 103) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6848 u35 35) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,(R Z4466 u127 127),Z696,Z696⟩,⟨(R u29 Z1503 29),Z5279,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R Z5862 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3430,Z7096,Z3430,Z3430⟩⟩,⟨⟨Z993,Z4666,Z993,Z993⟩,⟨Z1763,(R (R Z5411 u84 84) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2713 113),Z6191,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3680,(R Z7335 u24 24),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R Z7506 u24 24),(R u65 Z21 65)⟩,⟨Z1101,(R Z4731 u127 127),Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z5464,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R Z6355 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),Z4142,(R (R (R Z7656 u24 24) u35 35) u99 99),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R (R Z4878 u72 72) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5651 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3020,Z6715,Z3020,Z3020⟩⟩,⟨⟨(R u76 Z500 76),Z4326,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1422,Z5184,Z1422,Z1422⟩,⟨Z2329,(R Z5766 u103 103),Z2329,Z2329⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z6947 u24 24),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4526,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5322 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),Z6006,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3524,(R (R Z7139 u35 35) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R (R Z7531 u35 35) u99 99),(R u1 Z41 1)⟩,⟨Z1136,(R (R Z4788 u72 72) u84 84),Z1136,Z1136⟩,⟨Z1960,(R Z5507 u127 127),Z1960,Z1960⟩,⟨(R u56 Z2846 56),(R (R Z6414 u35 35) u99 99),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z293,(R Z4186 u127 127),(R (R Z7700 u35 35) u99 99),Z293⟩,⟨Z1332,Z5070,Z1332,Z1332⟩,⟨(R Z2183 u108 108),Z5688,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3055 44),Z6796,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z542 76),Z4374,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1470 29),Z5217,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),Z5804,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,(R Z6979 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z905,(R Z4560 u103 103),Z905,Z905⟩,⟨(R u64 Z1613 64),(R Z5360 u84 84),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2577 49),Z6070,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3572,Z7210,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,(R Z3994 u72 72),Z7578,Z88⟩,⟨(R Z1171 u24 24),(R (R Z4825 u72 72) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1999 u35 35),(R Z5571 u127 127),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2959,Z6510,Z2959,Z2959⟩⟩,⟨⟨Z343,Z4232,(R (R Z7772 u35 35) u99 99),Z343⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨(R u44 Z2243 44),(R Z5717 u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3082,(R Z6825 u24 24),Z3082,Z3082⟩⟩,⟨⟨Z618,Z4426,Z618,Z618⟩,⟨(R u93 Z1490 93),Z5259,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z5836 u103 103) u127 127),Z2435,Z2435⟩,⟨Z3392,Z7039,Z3392,Z3392⟩⟩,⟨⟨Z960,(R Z4624 u103 103),Z960,Z960⟩,⟨Z1734,(R (R Z5389 u84 84) u127 127),Z1734,Z1734⟩,⟨Z2652,(R (R Z6134 u35 35) u99 99),Z2652,Z2652⟩,⟨Z3632,(R (R Z7262 u35 35) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z148,(R Z4032 u72 72),Z7606,Z148⟩,⟨Z1196,(R Z4853 u72 72),Z1196,Z1196⟩,⟨Z2045,Z5603,Z2045,Z2045⟩,⟨Z2988,(R (R Z6582 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5148,Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R Z5737 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3201,(R (R Z6853 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z722,Z4478,Z722,Z722⟩,⟨(R u29 Z1508 29),(R Z5287 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),(R Z5872 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,Z7101,Z3455,Z3455⟩⟩,⟨⟨Z1003,(R Z4671 u127 127),Z1003,Z1003⟩,⟨(R u44 Z1833 44),Z5426,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2734,Z6210,Z2734,Z2734⟩,⟨Z3710,Z7356,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7512,(R u65 Z25 65)⟩,⟨(R Z1118 u24 24),(R Z4758 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,Z5475,Z1924,Z1924⟩,⟨(R u56 Z2795 56),Z6362,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z249,Z4154,(R Z7663 u24 24),Z249⟩,⟨Z1309,(R (R Z4888 u72 72) u127 127),Z1309,Z1309⟩,⟨(R u44 Z2138 44),Z5658,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3033,Z6723,Z3033,Z3033⟩⟩,⟨⟨Z510,Z4342,Z510,Z510⟩,⟨(R Z1439 u12 12),(R Z5191 u127 127),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2334 45),Z5780,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3276 64),Z6955,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5335 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),Z6020,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,(R (R Z7143 u35 35) u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7536 u35 35) u99 99),(R u1 Z45 1)⟩,⟨Z1141,(R (R Z4796 u72 72) u84 84),Z1141,Z1141⟩,⟨Z1966,Z5527,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6434,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z297 u72 72),Z4194,Z7708,(R Z297 u72 72)⟩,⟨Z1343,(R Z5077 u84 84),Z1343,Z1343⟩,⟨Z2187,Z5700,Z2187,Z2187⟩,⟨(R u64 Z3059 64),Z6802,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4394,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1476 29),(R Z5227 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z5814,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨Z926,(R Z4591 u103 103),Z926,Z926⟩,⟨(R u80 Z1644 80),(R Z5366 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2602 113),Z6084,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3582,Z7221,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4007 u72 72),Z7583,(R u1 Z99 1)⟩,⟨Z1177,(R Z4831 u72 72),Z1177,Z1177⟩,⟨Z2030,Z5579,Z2030,Z2030⟩,⟨Z2969,Z6520,Z2969,Z2969⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4244,(R (R Z7784 u35 35) u99 99),(R (R Z351 u72 72) u103 103)⟩,⟨Z1369,(R Z5126 u127 127),Z1369,Z1369⟩,⟨(R u44 Z2253 44),Z5722,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6831,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4442,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5263,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2470 80),(R Z5846 u127 127),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3399,(R (R Z7059 u35 35) u99 99),Z3399,Z3399⟩⟩,⟨⟨Z982,(R Z4644 u103 103),Z982,Z982⟩,⟨Z1749,(R Z5400 u84 84),Z1749,Z1749⟩,⟨(R (R Z2676 u84 84) u120 120),Z6152,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3639,Z7312,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4043 u72 72),(R Z7635 u24 24),(R Z165 u12 12)⟩,⟨Z1200,(R (R Z4858 u72 72) u127 127),Z1200,Z1200⟩,⟨(R u56 Z2050 56),(R Z5616 u127 127),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2994,(R (R Z6590 u35 35) u99 99),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4282 u84 84) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,Z5159,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R Z5742 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3207 u128 128),Z6875,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4494,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),Z5293,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z5966,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,(R (R (R Z7109 u24 24) u35 35) u99 99),Z3462,Z3462⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4689 u127 127),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1856,(R Z5442 u127 127),Z1856,Z1856⟩,⟨Z2754,Z6226,Z2754,Z2754⟩,⟨Z3729,(R (R Z7366 u35 35) u99 99),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,Z7491,(R u1 Z8 1)⟩,⟨Z1065,(R Z4706 u127 127),Z1065,Z1065⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5456 u103 103),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2778,(R (R Z6258 u35 35) u99 99),Z2778,Z2778⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4122,(R Z7641 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4867 u72 72) u127 127),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5631 u103 103) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2999,Z6658,Z2999,Z2999⟩⟩,⟨⟨(R Z481 u12 12),(R Z4302 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1411,(R Z5169 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2321 109),(R Z5751 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3265 64),Z6895,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z776,Z4513,Z776,Z776⟩,⟨(R u93 Z1533 93),Z5304,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),(R Z5984 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(R (R Z7119 u35 35) u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,Z7519,(R u65 Z30 65)⟩,⟨Z1125,(R Z4779 u72 72),Z1125,Z1125⟩,⟨Z1943,Z5489,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),Z6378,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z270,Z4162,Z7689,Z270⟩,⟨Z1321,(R (R Z4897 u72 72) u127 127),Z1321,Z1321⟩,⟨Z2156,Z5669,Z2156,Z2156⟩,⟨(R Z3046 u127 127),Z6740,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z531,Z4360,Z531,Z531⟩,⟨Z1446,(R Z5198 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2356 109),(R Z5788 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6968,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5347 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),Z6046,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R (R Z7179 u35 35) u99 99),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u72 72),(R Z7568 u24 24),(R u65 Z66 65)⟩,⟨Z1146,(R Z4808 u72 72),Z1146,Z1146⟩,⟨Z1972,Z5546,Z1972,Z1972⟩,⟨(R u113 Z2928 113),(R (R (R Z6458 u24 24) u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z305,Z4211,(R (R Z7737 u35 35) u99 99),Z305⟩,⟨Z1351,Z5091,Z1351,Z1351⟩,⟨(R u44 Z2199 44),(R Z5709 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3066 44),Z6812,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4410,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1483 29),Z5242,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R (R Z5822 u103 103) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3352,Z6993,Z3352,Z3352⟩⟩,⟨⟨(R Z932 u84 84),Z4614,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5374 u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),Z6114,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3594,Z7242,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4018 u72 72) u103 103),Z7594,(R u65 Z117 65)⟩,⟨Z1183,(R Z4844 u72 72),Z1183,Z1183⟩,⟨(R u56 Z2036 56),Z5591,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2976,Z6546,Z2976,Z2976⟩⟩,⟨⟨Z366,(R Z4251 u127 127),(R (R Z7791 u35 35) u99 99),Z366⟩,⟨Z1382,(R Z5140 u103 103),Z1382,Z1382⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5727 u103 103),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6839 u35 35) u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4452,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,Z5275,Z1500,Z1500⟩,⟨(R u49 Z2496 49),Z5855,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3422,(R (R Z7086 u35 35) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z988,Z4654,Z988,Z988⟩,⟨Z1760,(R (R Z5407 u84 84) u127 127),Z1760,Z1760⟩,⟨(R u49 Z2682 49),Z6182,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,Z7326,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z7501 u24 24),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z4727 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),Z5461,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2782 u120 120),Z6286,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4130,(R (R (R Z7652 u24 24) u35 35) u99 99),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R (R Z4875 u72 72) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5644,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3012,Z6676,Z3012,Z3012⟩⟩,⟨⟨Z491,Z4314,Z491,Z491⟩,⟨Z1417,Z5178,Z1417,Z1417⟩,⟨(R u109 Z2325 109),(R Z5760 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6909,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4522 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1553,(R Z5311 u127 127),Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R (R Z5994 u35 35) u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3503,Z7125,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7526,(R u1 Z37 1)⟩,⟨Z1133,(R (R Z4784 u72 72) u84 84),Z1133,Z1133⟩,⟨Z1951,Z5500,Z1951,Z1951⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6406,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z290,Z4172,Z7694,Z290⟩,⟨Z1328,Z5064,Z1328,Z1328⟩,⟨Z2179,(R Z5682 u103 103),Z2179,Z2179⟩,⟨(R Z3050 u127 127),Z6793,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4367 u127 127),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u76 Z1455 76),Z5211,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2360 109),Z5797,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3317,(R Z6974 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z895,Z4553,Z895,Z895⟩,⟨(R u93 Z1593 93),(R Z5353 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2574,Z6062,Z2574,Z2574⟩,⟨Z3566,Z7205,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3986 u72 72) u84 84),(R Z7573 u24 24),(R u65 Z70 65)⟩,⟨Z1167,(R Z4817 u72 72),Z1167,Z1167⟩,⟨Z1976,(R (R Z5565 u103 103) u127 127),Z1976,Z1976⟩,⟨Z2942,Z6494,Z2942,Z2942⟩⟩,⟨⟨Z314,Z4220,Z7763,Z314⟩,⟨Z1355,(R Z5101 u127 127),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z5714,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u44 Z3071 44) 64),(R (R (R Z6820 u24 24) u35 35) u99 99),(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4419 u127 127),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z5830 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,(R (R Z7007 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z941,(R Z4619 u127 127),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5381 u84 84) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2641 56),Z6126,(R u56 Z2641 56),(R u56 Z2641 56)⟩,⟨Z3615,Z7249,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4028 u72 72),(R (R Z7601 u35 35) u99 99),(R Z139 u99 99)⟩,⟨Z1193,(R Z4850 u72 72),Z1193,Z1193⟩,⟨(R u56 Z2040 56),(R Z5600 u103 103),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2985,(R (R Z6572 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4260 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1395,Z5145,Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z5733,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R (R Z6850 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z708 80),(R Z4467 u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),Z5280,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z5866,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩,⟨⟨Z997,Z4667,Z997,Z997⟩,⟨Z1818,(R Z5415 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2714 113),Z6194,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3682,(R Z7341 u24 24),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7507 u24 24),(R u65 Z22 65)⟩,⟨Z1114,(R Z4732 u127 127),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z5468,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),(R Z6356 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4146,(R (R (R Z7657 u24 24) u35 35) u99 99),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),(R (R Z4880 u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5652 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3023,(R Z6719 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z501 76),Z4336,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1424,Z5185,Z1424,Z1424⟩,⟨(R u45 Z2330 45),(R (R Z5767 u103 103) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6948,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4527,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5325 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z6012,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3527,(R (R Z7140 u35 35) u99 99),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R Z7533 u35 35) u99 99),(R u1 Z42 1)⟩,⟨Z1137,(R (R Z4790 u72 72) u84 84),Z1137,Z1137⟩,⟨Z1961,(R Z5508 u127 127),Z1961,Z1961⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R Z6416 u35 35) u99 99),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4188 u127 127),(R (R Z7702 u35 35) u99 99),(R Z294 u72 72)⟩,⟨Z1335,Z5071,Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z5695,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3056,(R (R Z6797 u35 35) u99 99),Z3056,Z3056⟩⟩,⟨⟨(R u76 Z543 76),Z4378,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1473 29),Z5220,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),(R Z5806 u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3322,Z6982,Z3322,Z3322⟩⟩,⟨⟨Z906,Z4561,Z906,Z906⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5363 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2579 49),Z6071,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3574,(R Z7215 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3998 u72 72),(R (R Z7579 u35 35) u99 99),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),(R Z4826 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2000 u35 35),Z5572,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨Z2962,Z6512,Z2962,Z2962⟩⟩,⟨⟨(R Z347 u72 72),Z4234,(R (R Z7774 u35 35) u99 99),(R Z347 u72 72)⟩,⟨Z1360,Z5120,Z1360,Z1360⟩,⟨(R u44 Z2244 44),Z5718,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3087,(R Z6826 u24 24),Z3087,Z3087⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4434,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5260 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2446 44),(R (R Z5837 u103 103) u127 127),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3393,Z7042,Z3393,Z3393⟩⟩,⟨⟨Z962,(R Z4628 u103 103),Z962,Z962⟩,⟨Z1735,(R (R Z5392 u84 84) u103 103),Z1735,Z1735⟩,⟨Z2662,(R (R Z6136 u35 35) u99 99),Z2662,Z2662⟩,⟨Z3633,Z7269,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z153,(R Z4038 u72 72),Z7621,Z153⟩,⟨Z1197,(R Z4854 u72 72),Z1197,Z1197⟩,⟨(R u56 Z2046 56),Z5606,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2990,(R (R Z6584 u35 35) u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),(R Z4272 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z5150,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z5738,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R (R Z6854 u35 35) u99 99),Z3202,Z3202⟩⟩,⟨⟨Z724,(R Z4482 u103 103),Z724,Z724⟩,⟨(R u29 Z1509 29),(R Z5290 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z5954,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7103,Z3456,Z3456⟩⟩,⟨⟨Z1004,(R Z4672 u127 127),Z1004,Z1004⟩,⟨(R u44 Z1835 44),(R Z5430 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2748 56),Z6212,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3715,(R (R Z7362 u35 35) u99 99),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R (R Z7513 u35 35) u99 99),(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),(R Z4763 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1925,Z5476,Z1925,Z1925⟩,⟨(R u56 Z2796 56),(R (R Z6365 u35 35) u99 99),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z261,Z4155,(R Z7665 u24 24),Z261⟩,⟨Z1310,(R Z4889 u72 72),Z1310,Z1310⟩,⟨(R u44 Z2140 44),Z5661,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3034,Z6727,Z3034,Z3034⟩⟩,⟨⟨Z512,Z4345,Z512,Z512⟩,⟨Z1440,(R Z5192 u127 127),Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z5781,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3277 64),Z6957,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5339 u84 84) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z6022,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3533,Z7146,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7537 u35 35) u99 99),(R u65 Z62 65)⟩,⟨Z1142,(R (R (R Z4798 u72 72) u84 84) u127 127),Z1142,Z1142⟩,⟨Z1967,Z5537,Z1967,Z1967⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6438,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z298,Z4198,Z7719,Z298⟩,⟨Z1344,(R Z5079 u84 84),Z1344,Z1344⟩,⟨(R Z2188 u108 108),(R Z5701 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3060 44),(R Z6806 u24 24),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z547 76),Z4401,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1477 29),Z5230,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R Z5815 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,Z6987,Z3327,Z3327⟩⟩,⟨⟨Z927,(R Z4592 u103 103),Z927,Z927⟩,⟨(R u80 Z1646 80),(R Z5368 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2603 113),Z6086,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3585,(R Z7227 u24 24),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4008 u72 72),Z7584,(R u1 Z100 1)⟩,⟨Z1179,(R Z4833 u72 72),Z1179,Z1179⟩,⟨Z2032,(R Z5580 u127 127),Z2032,Z2032⟩,⟨Z2970,Z6524,Z2970,Z2970⟩⟩,⟨⟨(R Z352 u103 103),Z4246,(R (R Z7785 u35 35) u99 99),(R Z352 u103 103)⟩,⟨Z1370,Z5133,Z1370,Z1370⟩,⟨(R u44 Z2254 44),Z5723,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3102 u108 108),Z6833,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4444,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5265,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2476 80),Z5850,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3412,Z7060,Z3412,Z3412⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4646 u103 103) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,(R Z5401 u84 84),Z1750,Z1750⟩,⟨(R (R Z2677 u84 84) u120 120),Z6154,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3641,Z7314,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4044 u72 72),(R Z7637 u24 24),(R Z166 u12 12)⟩,⟨Z1229,(R Z4859 u72 72),Z1229,Z1229⟩,⟨Z2067,Z5620,Z2067,Z2067⟩,⟨Z2995,(R (R Z6592 u35 35) u99 99),Z2995,Z2995⟩⟩,⟨⟨Z455,(R (R Z4284 u84 84) u103 103),Z455,Z455⟩,⟨Z1407,Z5160,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z5744,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3208 u128 128),Z6878,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4496,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5297 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2516 113),Z5974,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,(R Z7110 u24 24),Z3464,Z3464⟩⟩,⟨⟨Z1042,(R Z4691 u127 127),Z1042,Z1042⟩,⟨Z1857,Z5449,Z1857,Z1857⟩,⟨Z2768,Z6242,Z2768,Z2768⟩,⟨Z3730,(R (R Z7367 u35 35) u99 99),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R (R Z7492 u35 35) u99 99),(R u1 Z9 1)⟩,⟨(R u93 Z1070 93),(R Z4708 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5457,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2779,(R (R Z6260 u35 35) u99 99),Z2779,Z2779⟩⟩,⟨⟨Z194,Z4123,(R (R (R Z7643 u24 24) u35 35) u99 99),Z194⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4868 u72 72) u103 103),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5633,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3005,Z6662,Z3005,Z3005⟩⟩,⟨⟨(R Z483 u12 12),(R Z4306 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,(R (R Z5171 u103 103) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z5752 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6903,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4516,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1534 93),Z5305,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,Z5986,Z2522,Z2522⟩,⟨Z3493,Z7120,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3852,Z7520,(R u65 Z31 65)⟩,⟨Z1127,(R Z4781 u72 72),Z1127,Z1127⟩,⟨Z1945,(R Z5493 u127 127),Z1945,Z1945⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6386,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z272,Z4164,Z7691,Z272⟩,⟨Z1322,(R (R Z4902 u72 72) u127 127),Z1322,Z1322⟩,⟨Z2161,(R Z5671 u127 127),Z2161,Z2161⟩,⟨(R Z3047 u127 127),Z6742,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z533 u12 12),Z4362,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1449 76),(R Z5203 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2357 109),(R Z5791 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z6971 u24 24),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4550 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5349 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z6050,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3542,Z7202,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u72 72),(R (R (R Z7569 u24 24) u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z1147,(R Z4811 u72 72),Z1147,Z1147⟩,⟨Z1973,(R Z5550 u127 127),Z1973,Z1973⟩,⟨(R u113 Z2933 113),(R (R (R Z6460 u24 24) u35 35) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z308,Z4212,(R (R Z7738 u35 35) u99 99),Z308⟩,⟨Z1352,Z5092,Z1352,Z1352⟩,⟨Z2231,Z5710,Z2231,Z2231⟩,⟨Z3067,Z6813,Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4414,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1484 93),(R Z5246 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),(R Z5825 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3355,(R (R Z7001 u35 35) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R Z933 u84 84),Z4615,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5377 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2626 u99 99),Z6118,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3595,Z7244,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4019 u72 72) u103 103),(R (R Z7597 u35 35) u99 99),(R u65 Z125 65)⟩,⟨Z1184,(R Z4846 u72 72),Z1184,Z1184⟩,⟨Z2037,Z5593,Z2037,Z2037⟩,⟨Z2979,Z6554,Z2979,Z2979⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4252 u127 127),(R (R Z7792 u35 35) u99 99),(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z5729 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6843,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z4458,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5276 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),(R Z5856 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3424,Z7089,Z3424,Z3424⟩⟩,⟨⟨Z991,Z4656,Z991,Z991⟩,⟨Z1761,(R Z5409 u84 84),Z1761,Z1761⟩,⟨(R u49 Z2693 49),(R Z6187 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3677,(R Z7332 u24 24),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7502 u24 24),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z4728 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),Z5462,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2783 u120 120),Z6350,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4134,(R (R (R Z7654 u24 24) u35 35) u99 99),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5645,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3017,Z6690,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z497 76),Z4318,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1418,Z5180,Z1418,Z1418⟩,⟨(R u109 Z2326 109),(R Z5763 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3270 64),(R (R Z6923 u35 35) u99 99),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4523 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),(R Z5312 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R (R Z5996 u35 35) u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R (R Z7128 u35 35) u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z7527,(R u1 Z38 1)⟩,⟨Z1134,(R (R Z4786 u72 72) u84 84),Z1134,Z1134⟩,⟨Z1953,Z5501,Z1953,Z1953⟩,⟨(R u56 Z2843 56),Z6408,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z291,Z4180,Z7695,Z291⟩,⟨Z1329,Z5067,Z1329,Z1329⟩,⟨Z2180,(R Z5685 u103 103),Z2180,Z2180⟩,⟨(R Z3051 u127 127),(R Z6794 u24 24),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4368 u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1458 76),Z5213,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2361 109),(R Z5801 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3318,(R Z6976 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z900,Z4556,Z900,Z900⟩,⟨(R Z1604 u127 127),(R (R Z5355 u84 84) u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2575,(R (R Z6066 u35 35) u99 99),Z2575,Z2575⟩,⟨Z3568,(R (R Z7206 u35 35) u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3988 u72 72) u84 84),(R Z7575 u24 24),(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),(R (R Z4818 u72 72) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1987,Z5567,Z1987,Z1987⟩,⟨Z2946,(R (R Z6498 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z320,Z4226,(R (R Z7770 u35 35) u99 99),Z320⟩,⟨Z1356,Z5110,Z1356,Z1356⟩,⟨(R (R Z2239 u99 99) u108 108),Z5715,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u44 Z3072 44),(R Z6821 u24 24),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4420 u127 127),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1488 93),(R Z5257 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),(R (R Z5831 u103 103) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,Z7010,Z3375,Z3375⟩⟩,⟨⟨Z957,(R Z4620 u127 127),Z957,Z957⟩,⟨Z1712,(R Z5385 u84 84),Z1712,Z1712⟩,⟨(R u56 Z2646 56),Z6127,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3617,(R (R Z7259 u35 35) u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,(R Z4030 u72 72),(R (R Z7602 u35 35) u99 99),Z141⟩,⟨Z1194,(R (R Z4851 u72 72) u103 103),Z1194,Z1194⟩,⟨(R u56 Z2042 56),Z5601,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2986,(R (R Z6578 u35 35) u99 99),Z2986,Z2986⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4266 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1396,Z5146,Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z5735,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3169 64),(R (R Z6851 u35 35) u99 99),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4468 u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1506 29),Z5282,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),(R Z5867 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R (R Z7098 u35 35) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z998,Z4668,Z998,Z998⟩,⟨(R u44 Z1829 44),(R (R Z5416 u84 84) u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2726 113),(R (R Z6198 u35 35) u99 99),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3684,(R (R Z7344 u35 35) u99 99),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R Z7509 u24 24),(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),(R (R Z4752 u72 72) u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5472 u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z6358,Z2787,Z2787⟩⟩,⟨⟨Z244,Z4147,(R (R (R Z7658 u24 24) u35 35) u99 99),Z244⟩,⟨Z1304,(R (R (R Z4882 u72 72) u103 103) u127 127),Z1304,Z1304⟩,⟨Z2133,Z5653,Z2133,Z2133⟩,⟨Z3028,Z6720,Z3028,Z3028⟩⟩,⟨⟨Z502,(R Z4338 u103 103),Z502,Z502⟩,⟨Z1428,(R Z5186 u127 127),Z1428,Z1428⟩,⟨(R u45 Z2331 45),Z5769,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3274 64),(R (R Z6950 u35 35) u99 99),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4533,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1564 29),(R (R Z5326 u84 84) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6016,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3528,(R (R Z7141 u35 35) u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R (R Z7534 u35 35) u99 99),(R u1 Z43 1)⟩,⟨Z1139,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1139,Z1139⟩,⟨Z1962,Z5516,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6426,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4190 u84 84),(R (R Z7703 u35 35) u99 99),(R Z295 u72 72)⟩,⟨Z1341,(R Z5072 u127 127),Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R Z5697 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z3057 64),Z6800,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4386,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1474 29),(R Z5221 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2365 109),Z5808,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3323,(R (R Z6983 u35 35) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z907,(R Z4588 u127 127),Z907,Z907⟩,⟨(R u80 Z1638 80),(R Z5364 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2586 49),Z6078,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3575,Z7216,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4002 u72 72),Z7580,(R u1 Z90 1)⟩,⟨(R Z1173 u24 24),(R Z4827 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2001,(R Z5576 u127 127),Z2001,Z2001⟩,⟨Z2965,Z6516,Z2965,Z2965⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4236,(R (R Z7782 u35 35) u99 99),(R (R Z348 u72 72) u103 103)⟩,⟨Z1362,Z5121,Z1362,Z1362⟩,⟨(R u44 Z2247 44),Z5719,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3093,Z6829,Z3093,Z3093⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4438 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z5261,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5844,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3395,(R (R Z7044 u35 35) u99 99),Z3395,Z3395⟩⟩,⟨⟨Z979,(R Z4640 u103 103),Z979,Z979⟩,⟨Z1736,(R (R Z5394 u84 84) u103 103),Z1736,Z1736⟩,⟨Z2668,Z6138,Z2668,Z2668⟩,⟨Z3635,(R Z7308 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z160,(R Z4040 u72 72),(R Z7633 u24 24),Z160⟩,⟨Z1198,(R Z4856 u72 72),Z1198,Z1198⟩,⟨(R u56 Z2047 56),(R Z5607 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2991,(R (R Z6586 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),(R Z4278 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5152,Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z5740,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3205 u128 128),Z6870,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z741,Z4486,Z741,Z741⟩,⟨(R u29 Z1510 29),(R (R Z5291 u103 103) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2513 113),Z5958,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,Z7104,Z3458,Z3458⟩⟩,⟨⟨Z1005,Z4682,Z1005,Z1005⟩,⟨(R u44 Z1836 44),Z5432,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2749 56),Z6218,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3725,(R (R Z7364 u35 35) u99 99),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,Z7516,(R u65 Z27 65)⟩,⟨(R Z1121 u24 24),(R (R Z4767 u72 72) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1934,(R Z5480 u127 127),Z1934,Z1934⟩,⟨(R u56 Z2797 56),(R (R Z6366 u35 35) u99 99),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z262,(R Z4158 u103 103),(R Z7674 u24 24),Z262⟩,⟨Z1311,(R (R Z4893 u72 72) u127 127),Z1311,Z1311⟩,⟨(R u44 Z2150 44),(R Z5662 u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3035,Z6734,Z3035,Z3035⟩⟩,⟨⟨Z524,Z4348,Z524,Z524⟩,⟨(R u76 Z1442 76),(R Z5194 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2337 45),(R Z5782 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z6959 u24 24),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4542,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5341 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z6030,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3534,Z7148,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7555,(R u65 Z63 65)⟩,⟨Z1143,(R Z4802 u72 72),Z1143,Z1143⟩,⟨Z1969,Z5540,Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R Z6449 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4202,(R (R Z7733 u35 35) u99 99),(R Z299 u72 72)⟩,⟨Z1347,(R Z5083 u84 84),Z1347,Z1347⟩,⟨Z2189,(R Z5706 u127 127),Z2189,Z2189⟩,⟨(R u44 Z3062 44),Z6807,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u76 Z548 76),Z4402,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1478 29),(R Z5234 u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2386 45),(R Z5816 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,Z6989,Z3335,Z3335⟩⟩,⟨⟨Z928,Z4594,Z928,Z928⟩,⟨(R u80 Z1649 80),(R Z5370 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2605 113),Z6090,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R (R (R Z7229 u24 24) u35 35) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4012 u72 72),Z7585,(R u1 Z102 1)⟩,⟨Z1180,(R (R Z4837 u72 72) u127 127),Z1180,Z1180⟩,⟨(R u56 Z2033 56),Z5584,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2972,Z6528,Z2972,Z2972⟩⟩,⟨⟨Z354,Z4247,(R (R Z7787 u35 35) u99 99),Z354⟩,⟨Z1374,(R Z5137 u127 127),Z1374,Z1374⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5724 u127 127),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6834,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4446,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5266,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5851 u127 127),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4647 u103 103) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,(R (R Z5402 u84 84) u127 127),Z1751,Z1751⟩,⟨(R Z2678 u84 84),Z6156,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3661,(R Z7320 u24 24),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4046 u72 72) u127 127),(R Z7638 u24 24),(R Z167 u12 12)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4860 u72 72) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5624 u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2996,(R (R Z6594 u35 35) u99 99),Z2996,Z2996⟩⟩,⟨⟨Z459,(R Z4286 u84 84),Z459,Z459⟩,⟨Z1408,(R Z5164 u127 127),Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z5745,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R Z6889 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R Z748 u16 16),Z4502,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),Z5298,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),Z5978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,(R Z7112 u24 24),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1044 29),Z4698,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z5453 u127 127),Z1860,Z1860⟩,⟨Z2769,Z6244,Z2769,Z2769⟩,⟨Z3732,(R (R Z7368 u35 35) u99 99),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,Z7495,(R u1 Z10 1)⟩,⟨(R u93 Z1076 93),Z4722,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5458,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2780,Z6270,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z195 1),Z4124,(R Z7647 u24 24),(R u1 Z195 1)⟩,⟨Z1254,(R Z4871 u72 72),Z1254,Z1254⟩,⟨Z2083,Z5635,Z2083,Z2083⟩,⟨Z3006,Z6664,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4310 u84 84) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1414,Z5173,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z5758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3267 64),(R Z6905 u24 24),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4518,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),(R Z5306 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z5988,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,(R (R Z7522 u35 35) u99 99),(R u65 Z34 65)⟩,⟨Z1128,(R Z4782 u72 72),Z1128,Z1128⟩,⟨Z1946,Z5496,Z1946,Z1946⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6402 u24 24),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z281,Z4165,Z7692,Z281⟩,⟨Z1323,(R (R Z4903 u72 72) u127 127),Z1323,Z1323⟩,⟨Z2170,Z5675,Z2170,Z2170⟩,⟨(R Z3048 u127 127),(R Z6752 u24 24),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z535 u12 12),Z4363,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u76 Z1451 76),(R Z5205 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2358 109),(R Z5793 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3283 64),(R Z6972 u24 24),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z883,(R Z4551 u127 127),Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z5350 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R Z6055 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3563,(R Z7203 u24 24),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3980 u72 72),(R Z7570 u24 24),(R u65 Z68 65)⟩,⟨Z1148,(R (R Z4812 u72 72) u127 127),Z1148,Z1148⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨(R u113 Z2934 113),(R Z6470 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z309,Z4216,(R (R Z7739 u35 35) u99 99),Z309⟩,⟨Z1353,Z5096,Z1353,Z1353⟩,⟨(R (R Z2236 u99 99) u108 108),Z5711,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u44 Z3068 44),(R Z6818 u24 24),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4415,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1485 93),Z5247,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),(R (R Z5827 u103 103) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3357,(R (R Z7003 u35 35) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z934,Z4616,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5379 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z6120,Z2628,Z2628⟩,⟨Z3613,Z7246,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4020 u72 72) u103 103),(R (R Z7599 u35 35) u99 99),(R u65 Z126 65)⟩,⟨Z1186,(R (R Z4848 u72 72) u127 127),Z1186,Z1186⟩,⟨(R u56 Z2038 56),Z5598,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2983,Z6558,Z2983,Z2983⟩⟩,⟨⟨(R Z375 u16 16),(R Z4254 u84 84),(R (R Z7794 u35 35) u99 99),(R Z375 u16 16)⟩,⟨Z1388,Z5142,Z1388,Z1388⟩,⟨(R u45 Z2299 45),(R Z5730 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6845,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4462,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5277 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R Z5861 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,(R Z7095 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z992,Z4662,Z992,Z992⟩,⟨Z1762,(R Z5410 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2708 113),Z6190,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3679,(R (R (R Z7334 u24 24) u35 35) u99 99),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R (R (R Z7503 u24 24) u35 35) u99 99),(R u65 Z20 65)⟩,⟨Z1095,(R Z4730 u127 127),Z1095,Z1095⟩,⟨Z1894,(R Z5463 u127 127),Z1894,Z1894⟩,⟨(R Z2784 u120 120),(R Z6353 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4138,(R (R (R Z7655 u24 24) u35 35) u99 99),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5646 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3018,Z6694,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z499 76),Z4322,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1420,(R Z5182 u127 127),Z1420,Z1420⟩,⟨(R u109 Z2328 109),(R Z5765 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3271 64),Z6946,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4524 u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5318 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z5998,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3510,(R (R Z7137 u35 35) u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7528,(R u1 Z39 1)⟩,⟨Z1135,(R (R Z4787 u72 72) u84 84),Z1135,Z1135⟩,⟨Z1956,(R Z5502 u127 127),Z1956,Z1956⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6410,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z292,Z4183,(R (R Z7699 u35 35) u99 99),Z292⟩,⟨Z1330,Z5068,Z1330,Z1330⟩,⟨Z2182,(R (R Z5686 u103 103) u127 127),Z2182,Z2182⟩,⟨Z3052,Z6795,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z541 76),Z4370,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1468 29),Z5216,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),Z5802,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3319,(R Z6977 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z901,(R Z4559 u103 103),Z901,Z901⟩,⟨Z1606,(R Z5358 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2576 49),(R (R Z6068 u35 35) u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3569,Z7209,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z87,(R Z3990 u72 72),(R Z7576 u24 24),Z87⟩,⟨(R Z1170 u24 24),(R Z4821 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1998 u35 35),Z5570,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2958,(R (R Z6500 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨Z340,Z4229,(R (R Z7771 u35 35) u99 99),Z340⟩,⟨Z1357,(R Z5114 u127 127),Z1357,Z1357⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5716 u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3080,(R Z6823 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4422,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1489 93),Z5258,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),(R Z5835 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3378,Z7023,Z3378,Z3378⟩⟩,⟨⟨Z959,(R Z4622 u103 103),Z959,Z959⟩,⟨Z1723,(R Z5387 u84 84),Z1723,Z1723⟩,⟨(R u56 Z2647 56),Z6130,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3620,(R (R Z7260 u35 35) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z147,(R Z4031 u72 72),(R (R Z7603 u35 35) u99 99),Z147⟩,⟨Z1195,(R Z4852 u72 72),Z1195,Z1195⟩,⟨(R u56 Z2044 56),Z5602,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2987,(R (R Z6580 u35 35) u99 99),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z408 1),(R Z4268 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5147 u127 127),Z1400,Z1400⟩,⟨(R u45 Z2310 45),Z5736,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3183,(R (R Z6852 u35 35) u99 99),Z3183,Z3183⟩⟩,⟨⟨Z714,Z4470,Z714,Z714⟩,⟨(R u29 Z1507 29),(R Z5284 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R Z5868 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,Z7099,Z3454,Z3454⟩⟩,⟨⟨Z999,(R Z4670 u127 127),Z999,Z999⟩,⟨(R u44 Z1832 44),(R (R Z5417 u84 84) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2731,(R (R Z6200 u35 35) u99 99),Z2731,Z2731⟩,⟨Z3688,(R (R Z7353 u35 35) u99 99),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7510 u24 24),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),(R Z4757 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1920 u103 103),Z5474,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2790 56),Z6360,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z247,Z4148,(R Z7661 u24 24),Z247⟩,⟨Z1307,(R Z4884 u72 72),Z1307,Z1307⟩,⟨Z2136,(R Z5655 u103 103),Z2136,Z2136⟩,⟨Z3029,(R (R Z6722 u35 35) u99 99),Z3029,Z3029⟩⟩,⟨⟨Z504,(R Z4339 u103 103),Z504,Z504⟩,⟨(R Z1437 u12 12),Z5190,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2333 45),Z5776,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6954,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z6018,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3530,(R (R Z7142 u35 35) u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R (R Z7535 u35 35) u99 99),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z4794 u72 72) u84 84),Z1140,Z1140⟩,⟨Z1963,(R Z5520 u127 127),Z1963,Z1963⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6432,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4192 u84 84),Z7706,(R Z296 u72 72)⟩,⟨Z1342,(R Z5073 u84 84),Z1342,Z1342⟩,⟨(R Z2186 u108 108),Z5699,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6801,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4392 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1475 29),Z5225,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,(R Z5810 u127 127),Z2382,Z2382⟩,⟨Z3325,Z6984,Z3325,Z3325⟩⟩,⟨⟨Z908,(R Z4590 u103 103),Z908,Z908⟩,⟨(R u80 Z1640 80),(R (R Z5365 u84 84) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2590 49),Z6080,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3581,(R (R Z7218 u35 35) u99 99),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u72 72),Z7582,(R u1 Z91 1)⟩,⟨Z1175,(R (R Z4830 u72 72) u103 103),Z1175,Z1175⟩,⟨(R Z2002 u35 35),Z5578,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2968,Z6518,Z2968,Z2968⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4242,(R (R Z7783 u35 35) u99 99),(R (R Z350 u72 72) u103 103)⟩,⟨Z1368,Z5122,Z1368,Z1368⟩,⟨(R u44 Z2250 44),Z5720,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3100 u128 128),(R (R Z6830 u35 35) u99 99),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4440 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5845,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3397,Z7045,Z3397,Z3397⟩⟩,⟨⟨Z980,(R Z4643 u103 103),Z980,Z980⟩,⟨Z1737,(R (R (R Z5396 u84 84) u103 103) u127 127),Z1737,Z1737⟩,⟨(R Z2675 u120 120),Z6146,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3637,(R (R Z7311 u35 35) u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4042 u72 72),(R (R (R Z7634 u24 24) u35 35) u99 99),(R Z163 u12 12)⟩,⟨Z1199,(R Z4857 u72 72),Z1199,Z1199⟩,⟨(R u56 Z2049 56),Z5610,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2993,(R (R Z6588 u35 35) u99 99),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z447 65),(R Z4280 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z5156 u127 127),Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z5741,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3206 u128 128),Z6872,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4492,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),Z5292,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z5962,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,(R Z7107 u24 24),Z3460,Z3460⟩⟩,⟨⟨Z1009,Z4686,Z1009,Z1009⟩,⟨(R u44 Z1838 44),Z5438,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2750 56),Z6222,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3726,(R (R Z7365 u35 35) u99 99),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,Z7517,(R u65 Z28 65)⟩,⟨Z1122,(R Z4773 u72 72),Z1122,Z1122⟩,⟨Z1936,(R Z5483 u103 103),Z1936,Z1936⟩,⟨Z2807,(R (R Z6367 u35 35) u99 99),Z2807,Z2807⟩⟩,⟨⟨Z263,(R Z4159 u103 103),(R Z7683 u24 24),Z263⟩,⟨Z1315,(R Z4895 u72 72),Z1315,Z1315⟩,⟨(R u44 Z2151 44),(R Z5664 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3041,Z6735,Z3041,Z3041⟩⟩,⟨⟨Z525,Z4350,Z525,Z525⟩,⟨Z1443,(R Z5196 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2338 45),Z5786,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6960,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5342 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),Z6034,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,Z7159,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7564,(R u65 Z64 65)⟩,⟨Z1144,(R Z4803 u72 72),Z1144,Z1144⟩,⟨Z1970,(R Z5541 u127 127),Z1970,Z1970⟩,⟨(R u113 Z2921 113),(R Z6450 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,Z4206,(R (R Z7735 u35 35) u99 99),Z300⟩,⟨Z1348,(R Z5085 u84 84),Z1348,Z1348⟩,⟨(R u44 Z2193 44),(R Z5707 u127 127),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),(R (R Z6809 u35 35) u99 99),(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z557,Z4403,Z557,Z557⟩,⟨(R u29 Z1480 29),Z5236,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2393 45),(R Z5818 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,Z6990,Z3337,Z3337⟩⟩,⟨⟨(R Z930 u84 84),Z4602,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1654 u128 128),(R Z5371 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2612 113),Z6094,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3591,(R Z7230 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4015 u72 72),(R (R Z7588 u35 35) u99 99),(R u65 Z115 65)⟩,⟨Z1181,(R Z4838 u72 72),Z1181,Z1181⟩,⟨Z2034,(R Z5585 u127 127),Z2034,Z2034⟩,⟨Z2973,(R (R Z6534 u35 35) u99 99),Z2973,Z2973⟩⟩,⟨⟨Z357,Z4248,(R (R Z7788 u35 35) u99 99),Z357⟩,⟨Z1375,Z5138,Z1375,Z1375⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5725 u103 103),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6835,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨(R u93 Z1497 93),(R Z5267 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R Z5852 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,(R Z7083 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4648 u103 103) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,(R Z5405 u84 84),Z1755,Z1755⟩,⟨(R (R Z2679 u84 84) u120 120),Z6158,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3671,(R (R Z7323 u35 35) u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4047 u72 72) u127 127),(R Z7639 u24 24),(R u76 Z176 76)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4863 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5625 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2997,(R (R Z6596 u35 35) u99 99),Z2997,Z2997⟩⟩,⟨⟨Z478,(R Z4292 u84 84),Z478,Z478⟩,⟨Z1409,(R Z5166 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z5746 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3216 64),Z6890,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4506,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),Z5300,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z5980,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,(R Z7114 u24 24),Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1050 29),Z4702,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1863,Z5454,Z1863,Z1863⟩,⟨Z2770,Z6252,Z2770,Z2770⟩,⟨Z3733,(R Z7489 u24 24),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26854 ok26854)
