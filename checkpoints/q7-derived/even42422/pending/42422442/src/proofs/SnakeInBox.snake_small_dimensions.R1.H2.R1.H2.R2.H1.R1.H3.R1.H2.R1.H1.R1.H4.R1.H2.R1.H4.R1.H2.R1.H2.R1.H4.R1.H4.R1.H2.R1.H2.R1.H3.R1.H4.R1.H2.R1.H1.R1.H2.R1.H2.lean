import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s36022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 936839987327270950) (lf 57349)) (node (lf 128104447402149) (lf 1080963977066709046) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910847266820) (lf 1144019869743693888) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443580645) (lf 1098968479434702884) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188989884648439812) (lf 3375425) (lf 9076897092324469669996) (lf 1188989884648439812)) (node (lf 96218744414351) (lf 139648446742556) (lf 96218744414351) (lf 96218744414351)) (node (lf 778321) (lf 918833285130944564) (lf 778321) (lf 778321)) (node (lf 139104127639757) (lf 1071964473856475204) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 3211639) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 116560447045686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401623) (lf 698139315229851656) (lf 5973401623) (lf 5973401623)) (node (lf 132507192074449) (lf 8781532959386884407304) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546511) (lf 878307491057238046) (lf 10671546511) (lf 10671546511)) (node (lf 2056363) (lf 918820090991411228) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 972862741193359374) (lf 14832804045) (lf 14832804045)) (node (lf 16577798329) (lf 6789077440436839301140) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335435) (lf 3522845) (lf 936856480001851440) (lf 1335435)) (node (lf 3154468875) (lf 1144021520621748288) (lf 3154468875) (lf 3154468875)) (node (lf 7047094345) (lf 6641611587432091074604) (lf 7047094345) (lf 7047094345)) (node (lf 909415) (lf 1062940781927301158) (lf 909415) (lf 909415))) (node (node (lf 42333143932939) (lf 3375437) (lf 42333143932939) (lf 42333143932939)) (node (lf 11216124835161333678124) (lf 11678318638) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843418185) (lf 954868679756546112) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368015970476) (lf 1130538760359821392) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954848892909928580) (lf 3408255) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730988573316399126) (lf 14362001480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1130522262853320712) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 6051171644292049518604) (lf 2007157) (lf 2007157))) (node (node (lf 123158188507292) (lf 138549740724348) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559197) (lf 7895981169550786134046) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 828747553519894548) (lf 8523603999) (lf 8523603999)) (node (lf 2072827) (lf 7969930269934786052116) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 8560172056890246201400) (lf 9463472261)) (node (lf 59926403915789) (lf 1080980471888609364) (lf 59926403915789) (lf 59926403915789)) (node (lf 614411) (lf 7822338316140471222316) (lf 614411) (lf 614411)) (node (lf 1621353597059760200) (lf 138004279394352) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835717) (lf 3359067) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 11543314476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 9298239982621621616704) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 1071986464089030764) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271937331252) (lf 123159664394326) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1007699) (lf 1130493675819008012) (lf 1007699) (lf 1007699)) (node (lf 16443547829) (lf 6789068429939049660430) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229469349) (lf 1008913530458210348) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341879) (lf 1080950779504295966) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 1130494776001740822) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 7969876227838769135638) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3506485) (lf 9076861041537218084932) (lf 1543626759)) (node (lf 1433647) (lf 1144052854756982908) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 7822284274044454305838) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1062950677531951160) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171597) (lf 3228009) (lf 1171597) (lf 1171597)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 9372026971011221946454) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913489) (lf 6124994647185017716744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 864783497901375516) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 1098963530625744908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783975) (lf 7969741115451901263886) (lf 17114783975) (lf 17114783975))) (node (node (lf 100617059377319) (lf 864790095440904244) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575921) (lf 819750800967778350) (lf 4362575921) (lf 4362575921)) (node (lf 1925283) (lf 747687708499165220) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7231952429390097743908) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 7969876236634862157862) (lf 155659)) (node (lf 101716168319113) (lf 1144014371850010678) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276964839618) (lf 131952670539848) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676933) (lf 91269867372582) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342520455) (lf 3522881) (lf 11342520455) (lf 11342520455)) (node (lf 131403384938639) (lf 98966650126366) (lf 131403384938639) (lf 131403384938639)) (node (lf 614415) (lf 9371864822732938641460) (lf 614415) (lf 614415)) (node (lf 132507057823949) (lf 1107993270875504708) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 3342711) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 138550679928886) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 738675560167014408) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919587536) (lf 8560226073697495678984) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 122606218043535) (lf 107214062026798) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575917) (lf 8855355975473992138780) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1071941932995690510) (lf 14832738461) (lf 14832738461)) (node (lf 16443449529) (lf 7231862348601457147924) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 1071964470836232240) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 117660831105096) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 7527082324569524437036) (lf 7047028745) (lf 7047028745)) (node (lf 843815) (lf 1130537658029604902) (lf 843815) (lf 843815))) (node (node (lf 9887797112474035109892) (lf 3539277) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369155863667154988) (lf 1376328) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16174948557) (lf 1144019866924679232) (lf 16174948557) (lf 16174948557)) (node (lf 7584211051) (lf 1130533263338471512) (lf 7584211051) (lf 7584211051))) (node (node (lf 954862087519248516) (lf 3539327) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 100617327796375) (lf 17046683720) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 1130533257969762312) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101522781798484) (lf 9002749775282748817420) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1351843) (lf 783720896249823267) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 8264952079822667284510) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 936833944576983060) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 9076861015148939018260) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 7969930296323065118788) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 1135024766928781398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 9371864818334892130348) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 138004682096688) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2080497675) (lf 3539291) (lf 2080497675) (lf 2080497675)) (node (lf 29140480991253) (lf 123156845821996) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 1080980466318344264) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 1108015258624950299) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963857191810515078) (lf 12886237248) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 171528109367348) (lf 131956428636256) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810635) (lf 137998104920076) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 738668407435853838) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6641602578041397330052) (lf 1135014320024813612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575607) (lf 9372080983420424912926) (lf 12953575607) (lf 12953575607)) (node (lf 13060808272824844976162) (lf 828747553654112278) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1148555359906676926) (lf 9076734915458884042774) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 188423) (lf 3178809) (lf 9002983999846767853648) (lf 188423)) (node (lf 61026184060967) (lf 94568469331996) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 963865983540854830) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 1098979474550980664) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1712271) (lf 3539307) (lf 1712271) (lf 1712271)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 9372081019704308629600) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856716849) (lf 7969732104954111623176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10478164998020038606868) (lf 16913031292) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 774704902646890524) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 698140415144149006) (lf 8389402717) (lf 8389402717)) (node (lf 16577781943) (lf 1062927584633159694) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005875314855) (lf 1008905283517022260) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559225) (lf 963865989043896366) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 828752501791981604) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7969876235535350530084) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 8781623047872106397734) (lf 1204357)) (node (lf 828755251310133384) (lf 963877535526600768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670172895966150788) (lf 1080976072030158924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 882796796832153638) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 112160789856286) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 9298239976024551850036) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 1044949473161969744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29139004465157) (lf 3375485) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508519) (lf 116561118134336) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 137997836484616) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 8560262102494514708488) (lf 1990771) (lf 1990771))) (node (node (lf 15100797085) (lf 100066833752118) (lf 15100797085) (lf 15100797085)) (node (lf 4094074909) (lf 783718704742776862) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 1130538755930636302) (lf 794719) (lf 794719)) (node (lf 135256306548920) (lf 9076545763175022510100) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 1071971067906097200) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1008918479804039244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 9297969755648862617644) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 138001057775664) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472331) (lf 3539279) (lf 13758472331) (lf 13758472331)) (node (lf 7717953587) (lf 15033761888) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 9298077853035035983936) (lf 5839167571) (lf 5839167571)) (node (lf 8523735147) (lf 1062977065811017832) (lf 8523735147) (lf 8523735147))) (node (node (lf 47832446984211) (lf 13087506460) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 131955086458956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346960968) (lf 1130537656016338952) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16443662549) (lf 1098955282677366796) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351717) (lf 864785697394393132) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 8264961087021922041886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510288977) (lf 1044920335634071572) (lf 6510288977) (lf 6510288977)) (node (lf 139104664527037) (lf 9076536757075279380502) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 9002947964452679057476) (lf 13221666949)) (node (lf 130304812884133) (lf 1135030262339436640) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 9298239971626505338924) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 138005219033136) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745222795) (lf 3514795) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1144037459110920264) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374702) (lf 1099009161364930670) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7896026205551422750854) (lf 13691543628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 139654083887216) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 936833944040112140) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 7969732108252646506510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 95662343831587) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 94569274867756) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1044920335768289302) (lf 1876163) (lf 1876163)) (node (lf 8523849793) (lf 9076545771971115532324) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 9003056057440805912656) (lf 11208302727)) (node (lf 34637770711055) (lf 105563585773596) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629901) (lf 8855392014166615818286) (lf 130306960629901) (lf 130306960629901)) (node (lf 59930162339885) (lf 936856485035114564) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1712265) (lf 3342701) (lf 1712265) (lf 1712265)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 90170356359204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194609) (lf 972852292208689160) (lf 7584194609) (lf 7584194609))) (node (node (lf 14832345237) (lf 878297595318222876) (lf 14832345237) (lf 14832345237)) (node (lf 1564851) (lf 7084333436405832597532) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 85221681004558) (lf 6241820701) (lf 6241820701)) (node (lf 140204310323415) (lf 8560172033800502018062) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005338427527) (lf 1135006073083625524) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 1008905283852566580) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 936838892849070116) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 8560226089090658467876) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 972878680487821360) (lf 1204359)) (node (lf 1044936279962468488) (lf 1080971125838446656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973286981) (lf 1135030262674980960) (lf 5973286981) (lf 5973286981)) (node (lf 7986815079) (lf 972868789379727398) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 131951999451166) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510223433) (lf 9371810780636921724982) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 1130534362313244752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 138551351017536) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1130511267736879112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 9076770936559321677832) (lf 16443662515) (lf 16443662515))) (node (node (lf 1581213) (lf 116561320149076) (lf 1581213) (lf 1581213)) (node (lf 8389107741) (lf 1008898686111711262) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 747682760227078164) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 1098959680723877908) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 1099008059235991600) (lf 4630618117)) (node (lf 26941055082509) (lf 1135019269370642508) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 8855301941074556616748) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 138002668585008) (lf 1908841) (lf 1908841))) (node (node (lf 11611119757) (lf 3424599) (lf 11611119757) (lf 11611119757)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 9371909865326282195008) (lf 16309199059) (lf 16309199059)) (node (lf 8523735087) (lf 1099005862830047336) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615985488019) (lf 1597608) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 123159530176596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 698139315498287116) (lf 15101272277) (lf 15101272277)) (node (lf 16980549861) (lf 8707800028486463782924) (lf 16980549861) (lf 16980549861))) (node (node (lf 10773348927598900822020) (lf 918828892922937388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 8265006123018195828766) (lf 4362592287) (lf 4362592287)) (node (lf 15101305049) (lf 1098963531162615828) (lf 15101305049) (lf 15101305049)) (node (lf 1139548160517701820) (lf 936831191234248726) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 8781623064364780814404) (lf 1006706695)) (node (lf 1062944631225090188) (lf 1135039058432458864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827885064449117683724) (lf 819750794525327406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 1130517868027969592) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 112161863598126) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 8855401037858544992332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946281) (lf 6789041405042750504968) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286299) (lf 14362632278) (lf 1286299) (lf 1286299)) (node (lf 12416622761) (lf 8264852999531353325596) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 113039213249465437307715638) (lf 9002749776382260445198) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10846928735012479320070) (lf 1008913530592428078) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325167) (lf 1008900885806055468) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 1130534358420930582) (lf 1892547) (lf 1892547)) (node (lf 8389533793) (lf 972867685371478052) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 747680011046158471) (lf 3506491) (lf 9076861052532334362712) (lf 747680011046158471)) (node (lf 91277957880799342247591950) (lf 117658213859356) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 7896071253637961613364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623227781164) (lf 1044942876092203076) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5570207763) (lf 3195253) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 698134917183275016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129454063665) (lf 7674728314962298044424) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960965571011592206) (lf 1144021518205829148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 864776895194464284) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 882790748645785614) (lf 15101305045) (lf 15101305045)) (node (lf 16577896681) (lf 8781623034677966864398) (lf 16577896681) (lf 16577896681))) (node (node (lf 8486322021408760414342) (lf 107214598111286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128261) (lf 954868685393788992) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 9076734923155465437220) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 972868784883105830) (lf 90117)) (node (lf 101716168335497) (lf 1080971125167358006) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940565911115702276) (lf 112161460944968) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15638241477) (lf 1130537657895387172) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188989884648439812) (lf 3408193) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 11275583518) (lf 131403384971431) (lf 131403384971431)) (node (lf 909393) (lf 1080962874132201524) (lf 909393) (lf 909393)) (node (lf 139104127639725) (lf 1130534361507938372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1130484879457419272) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856721) (lf 9002893888271801679880) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12819095703) (lf 94569275613228) (lf 12819095703) (lf 12819095703)) (node (lf 9224227824150015983770) (lf 954848888547246108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 1044920335231418382) (lf 16980353237) (lf 16980353237)) (node (lf 16577667257) (lf 9002686729286012026900) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1597579) (lf 3359007) (lf 972885277557686320) (lf 1597579)) (node (lf 7181033515) (lf 112155286896675) (lf 7181033515) (lf 7181033515)) (node (lf 5436416009) (lf 7527055302971760164908) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 1130533259983028262) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217674757) (lf 3391821) (lf 42334217674757) (lf 42334217674757)) (node (lf 1369155862660497452) (lf 12080971828) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62128917192781) (lf 1008911876090298432) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 1044953871208480856) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519248530) (lf 3441023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 15033172040) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1044920334828765192) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 6789140486433576091660) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 303139) (lf 138551552704636) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 8855220868584682405918) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1130504671472320532) (lf 15101321431) (lf 15101321431)) (node (lf 2089211) (lf 8560226080294565445652) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 7969930289725995352120) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 1144030866671910996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 8265060173910305767468) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551800392) (lf 129752774836272) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 9372026958916594040896) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192058031) (lf 1130534364192292972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 13087703092) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405158271937331252) (lf 131955757547606) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 104576584825608356753915930) (lf 747682759690207244) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443416757) (lf 6051207674188580175886) (lf 16443416757) (lf 16443416757))) (node (node (lf 125905424130181) (lf 1080958479508570156) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 8265105202209998159902) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 85222217875478) (lf 942181) (lf 942181)) (node (lf 1148555360443678942) (lf 8560172038198548529174) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 8560262142076933308496) (lf 2617368583)) (node (lf 26941189349415) (lf 1144052856904466556) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 8265006131814288850990) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 1130533261190987832) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026924173) (lf 3260777) (lf 14026924173) (lf 14026924173)) (node (lf 101716973740181) (lf 138550143057966) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237829) (lf 9372081014206750490710) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856913457) (lf 7674521149379438624776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 33537050976269) (lf 16107724912) (lf 33537050976269) (lf 33537050976269)) (node (lf 417835) (lf 92369446305820) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 17114783959) (lf 828740400520232974) (lf 17114783959) (lf 17114783959))) (node (node (lf 96218610196615) (lf 878307492533633076) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362543153) (lf 864786797241565230) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 1130494776941264932) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 7674674287159932289060) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 9518673074317735018500) (lf 3244303) (lf 7969930279830390702118) (lf 9518673074317735018500)) (node (lf 128105521160357) (lf 1144021519950659638) (lf 128105521160357) (lf 128105521160357)) (node (lf 954875284410613892) (lf 138549740404808) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676901) (lf 137999849750566) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520453) (lf 3547567) (lf 11342520453) (lf 11342520453)) (node (lf 131404458745999) (lf 100066161770526) (lf 131404458745999) (lf 131404458745999)) (node (lf 778255) (lf 9371900851529957670964) (lf 778255) (lf 778255)) (node (lf 132507057823917) (lf 1130538759554515012) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508531) (lf 139650191573046) (lf 65424767508531) (lf 65424767508531)) (node (lf 7986733143) (lf 747682759421771784) (lf 7986733143) (lf 7986733143)) (node (lf 132507124990160) (lf 8707800026287440527368) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 8191210140077751713934) (lf 98967321215011) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 9298077833243826683932) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 1130534357884059662) (lf 16980353181) (lf 16980353181)) (node (lf 15638143161) (lf 7674584206371291693076) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1089541) (lf 3490079) (lf 972891874627551280) (lf 1089541)) (node (lf 15772000427) (lf 131954482479176) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 7822230229749414133804) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 1107976778201088038) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 13691584588) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 7822338327135587500096) (lf 16175079633) (lf 16175079633)) (node (lf 8523751535) (lf 1071975468972752984) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 139651063988259) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 116561923440716) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549291054346977364) (lf 1071941932593037320) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13724936101522781798452) (lf 828739301008605196) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1368227) (lf 783720904101576748) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 8855247890182446678046) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 936830094608564244) (lf 14967038111) (lf 14967038111)) (node (lf 8389566573) (lf 6125057705276382412822) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 8560226106682844512324) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 1144031966183538774) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 8855392013067104190508) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 134150821412912) (lf 15638257833) (lf 15638257833))) (node (node (lf 25840603750407) (lf 3318163) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412517) (lf 131952938975276) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 1144030862041055304) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788374758) (lf 1108015261108060268) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 963870386419851410) (lf 13087801408) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 828747552983023628) (lf 2056413) (lf 2056413)) (node (lf 9298262528114529304756) (lf 6789140487533087719438) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8412526040113757855906) (lf 819750800632234030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 783720904437121068) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130504671606538262) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 9076861016248450646038) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 319495) (lf 3211577) (lf 9076770976141740277840) (lf 319495)) (node (lf 61026184060943) (lf 95667980976156) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 1080959575597318190) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1130537659237564472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155209) (lf 3195245) (lf 1155209) (lf 1155209)) (node (lf 101716973625493) (lf 12080185396) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 9372081028500401651824) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584194665) (lf 7674593206973476683784) (lf 7584194665) (lf 7584194665))) (node (node (lf 10478164998020038606860) (lf 17046986878) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 7527046286976412385308) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 738675560569667598) (lf 6510321693) (lf 6510321693)) (node (lf 16577650871) (lf 1107963581577953294) (lf 16577650871) (lf 16577650871))) (node (node (lf 127004935774343) (lf 1008913530995081268) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624304824) (lf 1008901985317683246) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1130504672546062372) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 9076861025044543668262) (lf 1335429)) (node (lf 1044936279962468516) (lf 1008911880586788928) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 712777) (lf 1135024765116842070) (lf 712777) (lf 712777)) (node (lf 9003074085041038983332) (lf 1130511269750145062) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 116558836432926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448841) (lf 9372026952319524274228) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 1130531063778312272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 117660629778496) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068439) (lf 828747552714588168) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986913395) (lf 8707836055084459556872) (lf 7986913395) (lf 7986913395))) (node (node (lf 1581215) (lf 107215269986368) (lf 1581215) (lf 1581215)) (node (lf 8389107765) (lf 864783498035593246) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 698140415546802196) (lf 8523620447) (lf 8523620447)) (node (lf 1108019664322756792) (lf 828743699055116308) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 1062968266563715120) (lf 4630585349)) (node (lf 1417261) (lf 1080976071694614604) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 9371756731943835041836) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 107762541953072) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3391829) (lf 10537246853) (lf 10537246853)) (node (lf 3691405331) (lf 16107503728) (lf 3691405331) (lf 3691405331)) (node (lf 7718215763) (lf 8855392024062220468288) (lf 7718215763) (lf 7718215763)) (node (lf 69826438324271) (lf 1130533264412213352) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447049751) (lf 10940039198) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 138552156323916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 1107970729612066824) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662517) (lf 8707691942095406694412) (lf 16443662517) (lf 16443662517))) (node (node (lf 29140078338053) (lf 94568939323436) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 9297978755151535980574) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1130531059751780372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703836) (lf 747680004737122326) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 9076734940747651481668) (lf 13221798021)) (node (lf 130303739076749) (lf 1135030264486920288) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 9372026947921477763116) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145129) (lf 882806692436803640) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671480967) (lf 3539297) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 100067235512366) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1144046255204073544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788341934) (lf 1108016360619688046) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 139654889193596) (lf 12416639145) (lf 12416639145)) (node (lf 2056415) (lf 972862741059141644) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386390102) (lf 8560027918612425900046) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368103) (lf 107214061240366) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 918828893258481708) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131)) (node (lf 8523751521) (lf 828752495148138532) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 9076843033735778336848) (lf 10134610055)) (node (lf 61026049777679) (lf 10469572636) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 9371954891426951331886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1130517868833275972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114358739894408) (lf 3162479) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702859460773) (lf 123157382692916) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406036) (lf 127553751703656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 7231952413996934955016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8117414155484147122316) (lf 819744752848519196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 8855220867485170778140) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 137998239137806) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 7969930266636251168782) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6715398561535624495238) (lf 1144013272338382900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 864791195288076342) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 936838890701586468) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 8707800041680603316260) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 1062950674377408560) (lf 1335431)) (node (lf 1044936279962452104) (lf 1135012670153392192) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028805) (lf 1144037461929738336) (lf 7047028805) (lf 7047028805)) (node (lf 860263) (lf 1130522264866586662) (lf 860263) (lf 860263))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 138549069316126) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583965257) (lf 1008906378532159542) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167116) (lf 1098992668690514000) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 139650862661696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270019068054) (lf 936833943771676680) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577880243) (lf 9003056017858387312648) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843357) (lf 123156577935456) (lf 1843357) (lf 1843357)) (node (lf 95509714830349899516968988) (lf 1080956280149770270) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376054815) (lf 1130494775867523092) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 9076626827968315326484) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 1108015258624950320) (lf 2483200005)) (node (lf 59926672416805) (lf 1144026466477916236) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 918828887084433452) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 118757658394672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13758603405) (lf 3178841) (lf 13758603405) (lf 13758603405)) (node (lf 12282388627) (lf 98967589650476) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8855446067257749012544) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834670) (lf 1130537662458789992) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118208171532435) (lf 11544059948) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 131955623329876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 666609718919331852) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980549845) (lf 8707836057283482812428) (lf 16980549845) (lf 16980549845))) (node (node (lf 99517413531813) (lf 918841537910636588) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 8855301933377975222302) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 1130537656821645332) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 1062931982679670806) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 9002983993249698086980) (lf 1543577607)) (node (lf 1062952877763674252) (lf 1135039060579942512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 7896026214343152943150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261412394) (lf 1130522266074546232) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 116559910174766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400518164) (lf 9298122895628379537484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211053) (lf 7231790284410349322248) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302683) (lf 14362894422) (lf 1302683) (lf 1302683)) (node (lf 12953526441) (lf 8855148809891132719132) (lf 12953526441) (lf 12953526441)) (node (lf 1728667) (lf 1130533258238197772) (lf 1728667) (lf 1728667)) (node (lf 17114783987) (lf 9076536752677232869390) (lf 17114783987) (lf 17114783987))) (node (node (lf 10847144907794593103878) (lf 1080959579020197934) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325151) (lf 1080958479844114476) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 1130537656955863062) (lf 1892515) (lf 1892515)) (node (lf 8389533761) (lf 1062939679261065252) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1122313) (lf 3522875) (lf 8781713156148537688168) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 123155772080156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 8855301945472603127860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 1130531062973005892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130480481410842632) (lf 1761367) (lf 1761367)) (node (lf 7583965233) (lf 7969876220142187741192) (lf 7583965233) (lf 7583965233))) (node (node (lf 10551960982613777399830) (lf 92369916772382) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 7527136358968959959068) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1130511268139532302) (lf 15101305037) (lf 15101305037)) (node (lf 16577896665) (lf 9076861011850404134926) (lf 16577896665) (lf 16577896665))) (node (node (lf 8486322024707295297670) (lf 954863187500105782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565911115726917) (lf 1008911880922333248) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852564517) (lf 1062939682415673380) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 8707836070477622345764) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 1107976775717486630) (lf 155653)) (node (lf 128105521160359) (lf 1135007172595253302) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377247941) (lf 116559507521608) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1107975678689460260) (lf 15638241445) (lf 15638241445))) (node (node (lf 145140366778374) (lf 3440961) (lf 145140366778374) (lf 145140366778374)) (node (lf 105015105872015) (lf 94568603549726) (lf 105015105872015) (lf 105015105872015)) (node (lf 663567) (lf 1144013269854912564) (lf 663567) (lf 663567)) (node (lf 130307900154029) (lf 1098986071620747332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 3277175) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 7986667603) (lf 698140414741495816) (lf 7986667603) (lf 7986667603)) (node (lf 1085498367919587536) (lf 9076680864566774104072) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14966579351) (lf 107213927809068) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 1144000075715379228) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1130531059349127182) (lf 14832803997) (lf 14832803997)) (node (lf 16443580633) (lf 9076473705580984451092) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1335443) (lf 3408159) (lf 1044942872669356080) (lf 1335443)) (node (lf 7181000715) (lf 112163272884296) (lf 7181000715) (lf 7181000715)) (node (lf 7047159881) (lf 7895990184446622285868) (lf 7047159881) (lf 7047159881)) (node (lf 974951) (lf 1071947981182058534) (lf 974951) (lf 974951))) (node (node (lf 42334217805837) (lf 3440973) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678124) (lf 12215189558) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353741) (lf 1080969471201968192) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 1130531064315183192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 3473791) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 16107044936) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 1130531058946473992) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329300533) (lf 7674584201973245181964) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 319523) (lf 139649252352126) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 9371729702649489375262) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 882790749048438804) (lf 17114603743) (lf 17114603743)) (node (lf 2056435) (lf 8560262109091584475156) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 8560226100085774745656) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 1008923977362178134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 8855355984270085161004) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551784008) (lf 138004547862576) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 116559775957036) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 9372081002112122585152) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735727) (lf 1099008061853302892) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782145159) (lf 12215148598) (lf 118209782145159) (lf 118209782145159)) (node (lf 171527639580724) (lf 138552827412566) (lf 171527639580724) (lf 171527639580724)) (node (lf 1827037) (lf 1130494775330652172) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 675618012652552206) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413499013) (lf 1080971124496269356) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 9298122870339612098590) (lf 8523341871) (lf 8523341871)) (node (lf 827427) (lf 82471626866710) (lf 827427) (lf 827427)) (node (lf 1148555360443678910) (lf 7969930271034297679894) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 122887) (lf 3408183) (lf 8707836094666878156880) (lf 122887)) (node (lf 34637904994343) (lf 86871887822876) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 8855301942174068244526) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1071957876786708536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171593) (lf 3309929) (lf 1171593) (lf 1171593)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 9298240000213807661152) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211025) (lf 7231862342004387381256) (lf 7584211025) (lf 7584211025))) (node (node (lf 51129237020685) (lf 16912449571) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558540946620442) (lf 918826693429919772) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1107970729880502284) (lf 6510321749) (lf 6510321749)) (node (lf 17114783927) (lf 936826793187737614) (lf 17114783927) (lf 17114783927))) (node (node (lf 127005338443943) (lf 107214463893556) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806208975238779568176) (lf 95668786495534) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 90170355744804) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 8707691955289546227748) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3424531) (lf 8707800042780114944038) (lf 1106053)) (node (lf 128104447385737) (lf 107215269199936) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026932878448541828) (lf 139649252048968) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 828753601303609382) (lf 16443547845) (lf 16443547845))) (node (node (lf 92368171745412) (lf 3178821) (lf 92368171745412) (lf 92368171745412)) (node (lf 855780147877691534) (lf 105563719991326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 909327) (lf 8265105214304626065460) (lf 909327) (lf 909327)) (node (lf 139104396091597) (lf 972891879123910736) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 65425170178103) (lf 12885491776) (lf 65425170178103) (lf 65425170178103)) (node (lf 7986667543) (lf 1130494775062216712) (lf 7986667543) (lf 7986667543)) (node (lf 132507124957392) (lf 8781587002582412951560) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1302685) (lf 98967322124340) (lf 1302685) (lf 1302685)) (node (lf 8389140541) (lf 9298113862040845713436) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1098963530759962638) (lf 1826911) (lf 1826911)) (node (lf 135256306680024) (lf 6789149498030877360148) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 872488965) (lf 3522847) (lf 1044949469739221040) (lf 872488965)) (node (lf 11745452171) (lf 138551552344136) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 8264952087519248678956) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1130538757541249062) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537246859) (lf 3408207) (lf 10537246859) (lf 10537246859)) (node (lf 3691421747) (lf 14228455508) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 7896125303430559924288) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826572574767) (lf 1130534362850115672) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650327059) (lf 10469269532) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322647) (lf 117661435084876) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549287205854937160) (lf 1130534357481406472) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13724904574675183108148) (lf 936825693676109836) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1400995) (lf 878297596391964716) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 9297969747952281223198) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 1130517865612050452) (lf 17114587295) (lf 17114587295)) (node (lf 8389566525) (lf 7674584207470803320854) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 8707800059272789360708) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 1080987066810892384) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 9371900847131911159852) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 138005084799024) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154370575) (lf 3375457) (lf 3154370575) (lf 3154370575)) (node (lf 64324987412501) (lf 138550008840236) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 1008923970718318664) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372026984762366017710) (lf 1108015258960576620) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870385950048390) (lf 1335368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 139653010145376) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 8412490009117514285188) (lf 864786796906020910) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 810742502201393196) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1130511268676403222) (lf 1925349) (lf 1925349)) (node (lf 8523849841) (lf 7674593222366639472676) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 8707908152260916215888) (lf 9597689991)) (node (lf 25841409253391) (lf 98966515908636) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1144009971320029230) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 1107986673805738040) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14026907785) (lf 3244397) (lf 14026907785) (lf 14026907785)) (node (lf 134702591025317) (lf 112162266251316) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 85221278965768) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 882780298319101960) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85837127663780156267462668) (lf 17047249022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 8264916049926136627228) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 747682759824424974) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421719) (lf 7674728318260832927758) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100617059360903) (lf 1080962877555081268) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 1080959579355742254) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 9002893903664964468772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 882806686598234160) (lf 1597573)) (node (lf 1044928033423917192) (lf 1008913531800387648) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1468229559387750406) (lf 1144031964371599446) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 1892455) (lf 936839992360697894) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 117658348077086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 9372080995515052818484) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 1062963871671484496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645083369476) (lf 3416479) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 123158187999296) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568621101266) (lf 1130504670667014152) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7852679219) (lf 8781623031379431981064) (lf 7852679219) (lf 7852679219))) (node (node (lf 1843359) (lf 11275624520) (lf 1843359) (lf 1843359)) (node (lf 4094009373) (lf 92369580523550) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1130485979774369812) (lf 6510338079) (lf 6510338079)) (node (lf 135255501242552) (lf 1062930883168043028) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1071975465952673840) (lf 1409392645)) (node (lf 26941055131685) (lf 1080976073842098252) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 864785691287486508) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 138001863180336) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 3424597) (lf 11610988677) (lf 11610988677)) (node (lf 12282405043) (lf 16912810108) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 8855401031261475225664) (lf 5704933395) (lf 5704933395)) (node (lf 8523735143) (lf 1071984265065775208) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777044238822162438) (lf 13087522846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 139651667968076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1130538755527983112) (lf 14564384981) (lf 14564384981)) (node (lf 139104664576213) (lf 7674728317161321299980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773132750418740527108) (lf 107213927022636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 7822284265248361283614) (lf 4362592311) (lf 4362592311)) (node (lf 15101321433) (lf 1062934734143586324) (lf 15101321433) (lf 15101321433)) (node (lf 1139548161054703804) (lf 6789149499130388987926) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 8560262135479863541828) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 1144037461594194016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 8264952088618760306734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461608) (lf 1130511270958104632) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222791) (lf 3162467) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 105564793733166) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 1144052852273938504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983726) (lf 1130538762775740532) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 237595) (lf 14228414548) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 756691609286066204) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 1044920335097200652) (lf 1826971) (lf 1826971)) (node (lf 13798732086116386390070) (lf 8707601871202370748430) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 30239724199943) (lf 918829992434565166) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325175) (lf 954857690277511212) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1062934734277804054) (lf 1925351) (lf 1925351)) (node (lf 8523751489) (lf 882795691481890852) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 8781713142954398154832) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 112160655638556) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 7896026217641687826484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630956) (lf 972885282054144068) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 134702859460757) (lf 131953475846196) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 129752774959212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584161873) (lf 7969822176946659196936) (lf 7584161873) (lf 7584161873))) (node (node (lf 1302559) (lf 107212853280796) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 8855247889082935050268) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 828747553117241358) (lf 6241755165) (lf 6241755165)) (node (lf 140204310192311) (lf 8707800029585975410702) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486322024707362447522) (lf 1144021519816441908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412161093) (lf 1008906383364194358) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1130517866685792292) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 8781587017975575740452) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 1071957873766367280) (lf 1597575)) (node (lf 1400875) (lf 1135014321366990912) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 1135039058768003184) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 1044926383417786406) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 139648580960286) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096337) (lf 8855401025763917086774) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167084) (lf 1130537660848177232) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 13690830920) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568621101206) (lf 1130517864806744072) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16309182643) (lf 9076842994153359736840) (lf 16309182643) (lf 16309182643))) (node (node (lf 15101075613) (lf 123158389915744) (lf 15101075613) (lf 15101075613)) (node (lf 12953559221) (lf 1134999475678314526) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 85222083657748) (lf 1040479) (lf 1040479)) (node (lf 1007731) (lf 7674728321559367811092) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 7674728341350577111096) (lf 4630683653)) (node (lf 33538393350157) (lf 963886881576763476) (lf 33538393350157) (lf 33538393350157)) (node (lf 57730333745161) (lf 954857684640268332) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551800420) (lf 138003205521456) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13758734477) (lf 3277145) (lf 13758734477) (lf 13758734477)) (node (lf 16308953267) (lf 100067101294636) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 9298167925027583557696) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 1108013062084804712) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145171) (lf 13087637548) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 698140415009931276) (lf 761939) (lf 761939)) (node (lf 16980549813) (lf 9076861010750892507148) (lf 16980549813) (lf 16980549813))) (node (node (lf 95119098552453) (lf 963864889196724268) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 9298023791147809767454) (lf 4228309039) (lf 4228309039)) (node (lf 15101272273) (lf 1130538756333289492) (lf 15101272273) (lf 15101272273)) (node (lf 2089087) (lf 1107967979624464406) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 9076770969544670511172) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 1144046257687216240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 8855256906177794457646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 1044936279022436408) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3178857) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 117659421818926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 9371909871923351961676) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946225) (lf 7674512142180183867400) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 864792845495992488) (lf 783718704608559132) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056395) (lf 1071941932861472780) (lf 2056395) (lf 2056395)) (node (lf 16577880279) (lf 747675606690611214) (lf 16577880279) (lf 16577880279))) (node (node (lf 10847144912192639614982) (lf 1135014320159031342) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9371810785588483047582) (lf 1135001675372658732) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990891) (lf 1107970730551590934) (lf 1990891) (lf 1990891)) (node (lf 8389402689) (lf 1071946878650023972) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 145136138895364) (lf 3244349) (lf 9076861061328427384936) (lf 145136138895364)) (node (lf 91277957943850287122137102) (lf 131951865233436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 9298023803242437673012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 1062957274601717828) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10134659219) (lf 3309941) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 12214403126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401683) (lf 698136016694919176) (lf 5973401683) (lf 5973401683)) (node (lf 132507192107241) (lf 8560172030501967134728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399822) (lf 774708756708950046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056371) (lf 7822284264148849655836) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 936833944174329870) (lf 16980386013) (lf 16980386013)) (node (lf 16577896633) (lf 6051207677487115059220) (lf 16577896633) (lf 16577896633))) (node (node (lf 101716168335525) (lf 963870386754863158) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953868503918762827780) (lf 1080969474960392256) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6778560549) (lf 1130533259848810532) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 9076861023945032040484) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 7674728331454972461094) (lf 286725)) (node (lf 128104447402121) (lf 1135014320695902262) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 123156577386568) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1130538757407031332) (lf 16443613413) (lf 16443613413))) (node (node (lf 145140366778372) (lf 3506497) (lf 145140366778372) (lf 145140366778372)) (node (lf 131404458746023) (lf 95668115193886) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449747471) (lf 8855355988668131672116) (lf 7449747471) (lf 7449747471)) (node (lf 139104396091621) (lf 1130537660042870852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3309943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 131953610063926) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151127) (lf 1130485978969063432) (lf 5839151127) (lf 5839151127)) (node (lf 132507124990184) (lf 7969930263337716285448) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 105014031999119) (lf 95668787241006) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 7822338307344378200092) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 1062934733740933134) (lf 16980353229) (lf 16980353229)) (node (lf 16443580601) (lf 6125057704176870785044) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1062957271447273520) (lf 1597587)) (node (lf 11745468587) (lf 116561319460936) (lf 11745468587) (lf 11745468587)) (node (lf 5973286921) (lf 8855220876281263800364) (lf 5973286921) (lf 5973286921)) (node (lf 7986798631) (lf 1130534359494672422) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887652997285959254020) (lf 3457357) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369155863667154990) (lf 12886278208) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15101206733) (lf 1135012667535720512) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 1062968269717995608) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 16912449608) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 1062934733338279944) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329169461) (lf 7969732107153134878732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 352291) (lf 139651064332414) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 7084360459103108497438) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 1130511268542185492) (lf 15101321375) (lf 15101321375)) (node (lf 2056427) (lf 8707836061681529323540) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 9076861034940148318264) (lf 13221568645)) (node (lf 90673421184014633310388236) (lf 1080981571400237142) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1053954476615417994) (lf 9298077842039919706156) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145191) (lf 130852286480432) (lf 16175145191) (lf 16175145191))) (node (node (lf 25840603750411) (lf 3490139) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579221) (lf 117659287601196) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 1144026463994478664) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203773485231) (lf 1130537662727225452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819742003734659206) (lf 13087719478) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 171528109367350) (lf 139652339056726) (lf 171528109367350) (lf 171528109367350)) (node (lf 1810643) (lf 85221546786828) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 6125057700878335901710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 1135001675037114412) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 9371909846634584522782) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 137998776008726) (lf 876647) (lf 876647)) (node (lf 1148555360443547838) (lf 8560226081394077073430) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 8781623070961850581072) (lf 2617434119)) (node (lf 26941189316623) (lf 11275567132) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 9371810776238875213870) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1130534360702631992) (lf 1941613) (lf 1941613))) (node (node (lf 14026924169) (lf 3342697) (lf 14026924169) (lf 14026924169)) (node (lf 134702322573477) (lf 100067638165556) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 9372026976508780085344) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584210993) (lf 7674584199774221926408) (lf 7584210993) (lf 7584210993))) (node (node (lf 10478164980977407000588) (lf 16912769148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 6420241642551826022428) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 698139315632504846) (lf 6510321741) (lf 6510321741)) (node (lf 16577781975) (lf 972855590743572494) (lf 16577781975) (lf 16577781975))) (node (node (lf 100616656707719) (lf 954862087988478004) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575609) (lf 954858789789138990) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 137999715532836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 7674728330355460833316) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 8781587019075087368230) (lf 1138821)) (node (lf 128105521160329) (lf 918841539252813888) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026937276495052932) (lf 954875282463555660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 1130504672680280102) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3195205) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260774) (lf 10603790366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407054862) (lf 9298122882434240004148) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104396091565) (lf 1130522267685158992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772698647) (lf 112163071557696) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 85221278351368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132506990739664) (lf 9076734907762302648328) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12953313437) (lf 100066832859171) (lf 12953313437) (lf 12953313437)) (node (lf 4094074925) (lf 774711505488019486) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1107970730014720014) (lf 6510338135) (lf 6510338135)) (node (lf 135256306679992) (lf 9002758786880050085908) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1062963868517138480) (lf 1409359877)) (node (lf 15772016811) (lf 139651063988296) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 8855247897879028072492) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 101165472088112) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 3457359) (lf 11610988683) (lf 11610988683)) (node (lf 3557187603) (lf 14362673238) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 8855355995265201438784) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1130538760896692312) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830836371475) (lf 10940022812) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 123158993305676) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054346977352) (lf 1098963530357309448) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980549875) (lf 972854491231944716) (lf 16980549875) (lf 16980549875))) (node (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 9371756724247253647390) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 972862741596012564) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 9002749780780306956310) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 8781587035567761784900) (lf 11074183301)) (node (lf 130303739125925) (lf 1080987068958376032) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 9298122878036193493036) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 135250333057072) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448981879698046982) (lf 3408225) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538930286613) (lf 139649520484396) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045589) (lf 1135030259721961544) (lf 64327672045589) (lf 64327672045589)) (node (lf 1080995317913796782) (lf 1130538762238869612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870386419851398) (lf 1597512) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719529) (lf 138554572243056) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 1130511268005314572) (lf 1827027) (lf 1827027)) (node (lf 65428660084791) (lf 7674584203072756809742) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8412526037914533249156) (lf 878307492130979886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 864785697729937452) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 936833944711200790) (lf 1990885) (lf 1990885)) (node (lf 8523849825) (lf 9002758795676143108132) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 10134560903) (lf 3309881) (lf 8781695128555888640080) (lf 10134560903)) (node (lf 61026049810471) (lf 100066027552796) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 7896161322331974303790) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 1130538758749208632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1712269) (lf 3309933) (lf 1712269) (lf 1712269)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 85221547401228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194641) (lf 936823494652854280) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537312397) (lf 92369916755996) (lf 10537312397) (lf 10537312397)) (node (lf 2056381) (lf 8855211860285916020764) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1130494775464869902) (lf 8389369941) (lf 8389369941)) (node (lf 140204310421687) (lf 7969876223440722624526) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 127005875364007) (lf 1080971125033140276) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 1144009974139043886) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 936838887815544859) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 7969930278730879074340) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 936849882931986480) (lf 1138823)) (node (lf 8560118005452542083208) (lf 1080969474624847936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436416069) (lf 1080987067146436704) (lf 5436416069) (lf 5436416069)) (node (lf 7449944167) (lf 1130517866820010022) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622125) (lf 123155906297886) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583965261) (lf 7822284278442500816950) (lf 7583965261) (lf 7583965261)) (node (lf 130307497500845) (lf 1071971070926241872) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626131) (lf 3441021) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258007) (lf 131954281152576) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962176150) (lf 882790748243132424) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577896691) (lf 9002983960264349253640) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075615) (lf 13087604808) (lf 15101075615) (lf 15101075615)) (node (lf 8389107757) (lf 918826693564137502) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 1130493676355878932) (lf 778327) (lf 778327)) (node (lf 134155989614776) (lf 1071938082557001748) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 1062977062656868400) (lf 2483134469)) (node (lf 26941055131661) (lf 1135019267223158860) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333810761) (lf 8265006130714777223212) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365787996326) (lf 114359611818032) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 13758472325) (lf 3539285) (lf 13758472325) (lf 13758472325)) (node (lf 12148170899) (lf 17047027838) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 9298122889031309770816) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 1130534363923857512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256777044239291965446) (lf 1376419) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 117661971955796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 698136016963354636) (lf 15101272279) (lf 15101272279)) (node (lf 139104664576181) (lf 7969930265536739541004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348923200854310916) (lf 918828887084204067) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 7896071241543333707806) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 1071941933398343700) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054572732) (lf 828744798566744086) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1105927) (lf 3211569) (lf 8707836088069808390212) (lf 1105927)) (node (lf 1062952877763674276) (lf 1144037463741677664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 7084369475098456277038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 936849887965347896) (lf 1925227) (lf 1925227))) (node (node (lf 11745353871) (lf 3195235) (lf 11745353871) (lf 11745353871)) (node (lf 64325524299797) (lf 11677532206) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974708232082422267924) (lf 9371900864724097204300) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385))) (node (node (lf 253979) (lf 14228676692) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 7084261378811794538524) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1130531059214909452) (lf 1728715) (lf 1728715)) (node (lf 13798700558169410289718) (lf 8781388847497343172622) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 56628540203047) (lf 918841538044854318) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819226783) (lf 963864889532268588) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1071941933532561430) (lf 1990887) (lf 1990887)) (node (lf 8523620417) (lf 936838887815643172) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 9076861048134287851600) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 116558702215196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 864790089333997620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 1130522266879852612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 130852286586990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584161841) (lf 8560117987306438590472) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551816850382935736334) (lf 918841536836894748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056383) (lf 9371756723147742019612) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1130504671069667342) (lf 8389369885) (lf 8389369885)) (node (lf 9372058511608756486326) (lf 8781587005880947834894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486285992611741450374) (lf 878307492667850806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 105564391145536) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 972867689868099620) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 9002947946860493013028) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 1107986671322202160) (lf 1204363)) (node (lf 3154485291) (lf 1144019869408149568) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 1144052855092527228) (lf 5973352521) (lf 5973352521)) (node (lf 7986864231) (lf 1130531060959739942) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888523) (lf 3342663) (lf 24740957888523) (lf 24740957888523)) (node (lf 1369129474381430828) (lf 11544100908) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750395977) (lf 9298122883533751631926) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 1107999867945271376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 14227767368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 972862740790706184) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 9076861008551869251592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843393) (lf 131954482937968) (lf 1843393) (lf 1843393)) (node (lf 12953559213) (lf 7527046288075924013086) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 137998641790996) (lf 778271) (lf 778271)) (node (lf 1007723) (lf 8560172037099036901396) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 7969876246530466807864) (lf 4630814725)) (node (lf 59926672416781) (lf 1008922877850550356) (lf 59926672416781) (lf 59926672416781)) (node (lf 630859) (lf 963864884029227052) (lf 630859) (lf 630859)) (node (lf 13282160193960349040712) (lf 127553751547952) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 3342681) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 9371954901322555981888) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 1130538761970434152) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 11678277678) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 139652204838996) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 738675560435449868) (lf 761931) (lf 761931)) (node (lf 16443547861) (lf 6051198666989325418510) (lf 16443547861) (lf 16443547861))) (node (node (lf 99517145063557) (lf 1008900885470511148) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 9371810767442782191646) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 738675561106538518) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8523800687) (lf 7674728322658879438870) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 73735) (lf 3424565) (lf 9003056050843736145988) (lf 73735)) (node (lf 1062952877763625100) (lf 1144046259834699888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 9297978763947629002798) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 1130531062167699512) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722761) (lf 3211625) (lf 9597722761) (lf 9597722761)) (node (lf 93091568025198314593337364) (lf 123156980039726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 9298239994716249522262) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211049) (lf 7969660047360073564168) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 819747501627588636) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1130534357749841932) (lf 1663131) (lf 1663131)) (node (lf 16577880247) (lf 7674593210272011567118) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952352403462) (lf 819754099167117364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 810743601713020974) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1130538756467507222) (lf 1925315) (lf 1925315)) (node (lf 7584096321) (lf 1098968476816900132) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1188989884648439812) (lf 3350935) (lf 9076870070726705397868) (lf 1188989884648439812)) (node (lf 91277957943849737030778894) (lf 138548935098396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 663627) (lf 9371810779537410097204) (lf 663627) (lf 663627)) (node (lf 132507057873069) (lf 1130533261996294212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 3342709) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986683991) (lf 1130481580922486792) (lf 7986683991) (lf 7986683991)) (node (lf 132507192107217) (lf 8707745983091911983112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664369572064459407374) (lf 878296495940796446) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 9298023790048298139676) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1130517865209397262) (lf 15101304989) (lf 15101304989)) (node (lf 16577798361) (lf 6124994653782087483412) (lf 16577798361) (lf 16577798361))) (node (node (lf 92919941079177) (lf 1008906383028650038) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512800755716) (lf 1135012670488936512) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906709733) (lf 1071946881670430756) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 828753594659766310) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p36022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c7f180850ffe232c421885b03b63f5c1338f4f0de20f8c154823f01c23c928d7cfef035618bc8d7820521fa07e47d683252377140428d8aaea35f017c7f78fe3010a200443f889f23623fe43ff88cb10b621bc31781ab235e3d3c8dd8fad065e07ec13082891fae3fd436e80e1054646f611f8f24a3773d3c8d88ff90356140420a86211fea0a248a591b99fae46de18291b387c60d1a8d7c05f1fde0214400887f113e46c47fc87f9121e223c03d80c5235e3eb407991b31fce00cc20084cb09823e2c8dac16f009232fa8d9c1ab07da180c026840f081a1604058802901fa04143bc84f2a363189427f8414a35f031402f8fef010a200443f88bf113e1fe4487888f00f614048bf852d1ff213048d78fe70066465c3bc8ff6a35f180c07983ed009a103a8d6c6eb230b46144225167861e0b546739166a357003400e860d09ca103a8d4c00d0032139c09051a79196210a8d2c55108e5468e2f58640a34318c43bb919f8bba1b528ced11711b9000e03b8fcd0c5201cc7a780030002001c133880b03b605d4422887f113e105427d84ff0296466e1938ff8a33309a40ed51978bf213242005195891a464e7a7851d8302052a28dc51b0a9e14728c8c4b70a31463e38b860d0bcd46362658400a3171834272911a91ab0fb446a5189826a001404151878632459a8c2c87f11ce18f28c1c031005a3c928c0c501164145fe312850d082945f68b1805f22f723948bcc08322ef232c3ff433980de023219bc33706e20ce2887c1a3221d459e0d29166a2eb09843685173a24e190a8b8c7c70da9202e0d2826703b6033c41f8903101545be008800d028d45b60068148a2d706940ed9169a266020a8b3c61d00ce07728b2c1a501ee0c3c0ee8303826a210447a881285ff0c0c1b482fe983f17243a988d7121e240260dcc1b0fba1f5c60f4c1b98321f4460d414f8a9615141ea87c68297053c00c814a8d4b1d9427541c98352012c0e446a181fa047a2e6c6a50b9a1a823e4c36f06ce1f22425c8f71095458e30d8640a2c3087c13d515f8c2207428aec32f064e084a8adc3d307ae07ea8acca8d15120cfc545515787a20cc28aac0fd0291454e86f8348a2a321fc47341b7834600dc12081b6a29f03f409246d9a05e40c436c902ca29b06ac8a5c63503f545261e590bc925324a443dc365111621ea491c92310cf242c433514789721c7a8a2c90f11f10b8e171811e845306b41148028a287448404251418622077289fc01b0bcd44f6035841491f720d447a88faa2770db41bf8254a27301440905137835618cc2f3513583ba44ce36987f6a2630204418c831225f243c3fc512d91c244ae4818858a25318fc0ed91278da62372892c90d10a9448e0409121912e24343fb511f844e0a3288ece6b05a236ea269c4d3122e22d648588b4a2370fb4023840ea23301442075117921a225a88ac54d0abe11d2889c1a3036d44462f7842d07fd443e16885f1007606e2674c5ef08621902673c345107624344344ce58e921eda65fc0fd024132f621f856708ad1dd62d683db0f911d163d185a90eea1f1a39ac157078603340be453f8f461d6c3e3445f8e8a1cd42f3445988b214fc22f47ef8f42160c39d87ba8a1f143c3f788269977339465f8cbb0f9a32f2672cce919ce1f446724ce98faa1f6c674510d96922d2c3ed8b148f73161c3dc41298f421edc3dc87170c0e179a091c123002204a2885c1a9008a183c1768209039d4426028840a8fcf002c3f387e4a20f198422351058f461d6c3e3854f0e3d440e1ec87caa203180c20450ff8c0a080432a50fd83560c8c10281f8a1f71b8c30b8642a1f317c40db44eb87aa1f1226fc4df09d6158287bc62f03f143d631a8794a1e7185c36f8642a1e31d5c2e18640a19f000486750ef857a0e0a876c58108f143ae3a18792a1d3014409250e7a1aa21aa872c01f0291438e48688dca1c303f40a647cb8f461f2a86fc8e321bb23d443642f387da06a4029802885cf0b9c179838291fb089c12a480f921e203a479c90d11e51fae3f588fca1b7362c6c48560a1b31844029840ca1af232c44950d5921e20c2869c33f154543463ea8ace907303fc1c147ed8fda20e204dc15f0135433e2f78641215e100245cc8f51179208e45c8822a19b0f2c1f550bfa17e208a865c7f1105143263d187c8a18f197436550c58c6a07e2861c1ab03f5430607e8146a17f247c46650bd844e0a4a85dcb510fb22d4a85cc891100f240c40348ab923e22aa408c8f5102123b648188eca16f1e843dc4911921e223a457c819119d1fc63f888ae9093245442448b9923e24423f7c7ef117142d644988cb106d42ce1cf90a0a163217c485881a8f8b1e8c3e250af911e243c46f50ad8cba1a72855c227051d42a62eb85dd0d95429e2e585cd0d95429633390a0a14706b40d78382a143089c12d5093876a424a84fc8831033245440c509d83760e9412a485d922a217284dc3ef07e2158284cc2b5212f089c1d28382a12b05542bb8168a1270ab418f48d58c1a103a444c82f0da7243441d46d18da2175436947f58fea2222429c7f510a51f8e3f188d50b91213e47b884ea12303f4014508f896e13ca489c91512254236440908b923e208a844c92710572344415491d923e2472843c36906651fce3f9881ea10b05542b5838b02d1420e332837f0ac1) (ReplayFast.packedGroup 6 0x3fba87bc1a5238122f626680771f5a22f47f787810a36460245ec78b099b015c7f184cd00de01c47d68fcd0c5222f47f78501228522f67e68fad0efe46547fc44cd9fc6015c77388bd1fde13347e687551f5a01cc7a78629034a3b9c02b80010ffe232c421914103b51d562808754899b3f8c77388bd003a01dc7d68fef099a3b9a45ec8bd00ee478c7e648bd9fc6015c7d6877f0f0a3fe47fb86250a1a0c4c8bf871323d51fae2ff865d0dfa1a7a266c7eb099a3fdc3bc8ff906264622266c501099a14b445e88f50ffa00023f5c6030c023f9c8f48ff68eab18a48a145f3861e474a27cc5f31dce3fc43aa820f0f161e043c38fef1ff23fdc27f871309f23eb48e68fcd00d646c444c890f111e02340158047232e3f9a27cc62500d245fc44e88cb120e1d5c18283191f9a06ac87b44f589ea151c27c4755a4123f8c3aa87eb10163f328efc06b23f91fae7f781ab040e18bc0fc808d065e011c0218ff91fce3e2c27f84cb163e2c8425b84f10a8a14523aac77f0f0a3fe47fb86250e261fac04686530c96081c7e68fd700d60c440438845107621fc486890910aa47dc3aa8ff50f7a477c3688ff304c247423f5c02b008e010c7f38f8b0bf20b5426884010fd61cb28a1c30f228548361cf8254a4133eb47f192091f9a0c3c57e83370efe1dac8c08feea4133eb40d582070c5e07e4046804324161e147f792092301482e7c58fe31fee0bfc16a8aeaa4131dac28d519b89f613fc8cd814ca40f0fb42075135a26a1052437d1d3010e0c144378ff8901703ac7928fd7240a18a403581a504ce023c0ed880b107a21140ba890f10fe1f9444f841509f645540a48f8b01ea00d40055143a2861052902c0e51e9d480e0ed82a7224b449441d5201861e077287ec3ed21f947fe2e185c10a1a45fc18991eb913a47ac3ab51b989ce13a48dc8fe6a3fb46c489a8086a3ef1dfc3c28ff91fee1efc3898754810f069404351f38cb219da8f8c0f70269469e2ec85db0051465618c917f2287474c89ad1a7113943f6026846f081911b623684630ac121be288814c8be73fc48ca85c50b8221bc7fc85f31f9a43f47f1878b228543f602e8311226917ce43785f31fc6081487e51b98bf23fda2f9c86f1ff217cc8fb8feea243448400045f380be18bc0d5886f1ff217cc7f985e90b8617046fa91cb0f0a02047fb88010ffe17e48ef887f11963f9c44f890910b60fb420a917f0eaa13ec7d6830503f207ec32982611fae0f8c15386e71fea197414386cb0bce1f1c88282bf23e521be00085e90be63fcc3bc8ff70bf23f9c1f6886f1f9a017431691f090df1e047f180010ffe232c42d886f0c5a06ac8dc81f903f6194c1308fd707c60a9c3738ff50cba47ee36591f98eb6179a2f9c5f31fee1e143bc9142a3ef0004400887f113e47d602f91b0a3e347c47eb51f38b5a05428f8c5c50b821ffc465884303b609841348ff50dfa479287ec78b1fde3fe40d5862f03f243f418291891f5947a602d91e8a31318948c451ef90fe24228f6c90f11ae17223acc62522fe143444e875923d7232c4834893835607e23f5c7eb112547a6019919723cf44bc03f518980be140420a88971136243447a87f710264622395c8f90e5545061338fd6899b130426640878c4e4502042c65d0d3d00060428001010d476619281f8a3870f8c1a451af806610028cad1af1fe2017c8e18fcd034a18a48f191430c5a1e047f191c71f5a021440087ff10fe232c44f8843082a474c0ed84fb060a465437e91d91fe9465613091e5232a3fd28f2c65d0d9d478e02f91cb0efe1e2c0408ff91fc61ffc18888cb1086474a8f0c6fd0c561b3a8e1d1af1fe218bc8e18fe30f1643f410287811f5a3fe428d850d155d470e31781ab00be17fc6fa91c31fde021440087ff10fe232c44f886f10b646c47fc8779237207e40fd865304c23f5c1f1829f054e08cc3738ff50cba1a7c34e85870f6e0e8c58651c38c5e06ac02f85ff1bea472c3bf878501023fe47fb87f910021ffc3128713121e21fc46588f9113e242442d917f082a3eb427d91df0eaa0c140fc81fb0ca609847eb83e3053e0a9c11986e71fea197414386cb0d3a1f1c3d485ad0e56054416a91c2a3bf1ef43df8ff50dfa431a8eec6d7239d44661f69118a3b71bf436751d984d23f5a266c4c9099a3f9c88c8f8aa3af2064412512fa25e223a8eac033232d46f60d28627063207728d7cff31fe246f48d751d3834a18a40ee51cd8c5e43f28dec05f239602043ff88cb10b6200443f889f0ff2243c47c91cd1f9a18bc8e98ff922fe3eb487e8fe30f0a3fdc38987ab0e521cac26082c305aa3e2c07e8fd7024a0f8c3788049237a0aa28e9d1cd1f9a017c8e580810ffe232c42d886f23a60c141928fe3068e0f8c7eb51d38c5e06ac0fc81fb040a09847eb8fe323a31bc48e7c3e3054d473602f91cb01021ffc4658843100221fc44f81a50c521dfc7fc917f03ba3eb418291cca39700ac019802f239547367fc8629034a37d43fc88010ffe243c43f88cb11ae227c421841503ba076c27d874f04c2052c2e486570cb23fd431586d507b616b43e351cb9f163f9c27391c987da180c20751c7834a0c3c89ad135010947160c08f4ea38703f47c551c184ce076a8d7d1af0f02450a8dfc26101b9450e7f7805f1ff2450c8d851af9fe646bc7e68629034a)) (q (ReplayFast.packedGroup 6 0xc30d88eb00e2080c8a08ff9026a3fbc21284ff2362227444d88cb11ea2394483881303f20c1419191f11f5907e6475820300e245047fc81ab000607e43198ff50dbe1efc31d85c30ea504d6475810f040601c40018135083647f209ac10f1f1623ac101807122823fe40d580030c36202c7d680f70a1a45fc44e889b119623d44728813026a0c140fc8633111e3fd2405c8eb040601c40d580030c360c8c0f981f90c663fd440584fb082a227446588e5111f1e247fb85ed0dbe18ea405c14b01ae12347a744c58b52440a087c10f1fde3f8c7c580030c3613147e6880b1f5a14048b2480b91d6000c7f78425098a3f34037880a902b1c5c1f688eb102a03947a7848d1fea18c432e87650d952056475806f029605340c080251e9e12347fa86310fcb19742f344c58006109430d84c506173eb42808415113a232c472830a898b3e2c2628ff90c6a06ac00184250c363b9c1978fd70a163f9c90188dd121a225c20a84fb02961f948788ff48fcb482c3a7c3ed0e2e463c36387768a1700f467490af2421131600184252362227446588e50006186c185c0030c861bdc7eb410f8616043a186c1350eae47bc40a430b9f163f8c475800308363f9c8c58ff705aa000c7f188eb08363f9c8c58ff70bda186c7eb86f707c6454c31e42cf88262bc2112d1270c81069e0d5832f2189043e7c58fe324323f9c01e80030bde186c6f98def1fae48547fc864111be2374471890f121a23d446b888f0fca225c43683ff080210542b6843f098a142c2a188c711a221e41f1834706920c2c186874f059e043c1b281a7001608942e4521991d6462c9055215807a000c2f7861b0c82237c487888f0802134490a521781ca23aa90ac77b1fed0c960d583250c6a07d28a0c1ab2281484e46788b3922a22ca908c5ef2319427e84f83e4a1e7000c32091a30bda3fcc7fb918f0cba43cc7fa48eb91d63f5a907c4d1080148060d281dca38b069430e9200a1e312348e24ee780ee06ac197914a921318740d281dd108a21fc473890921e123ae77388eb000610f40008003087a200443f88e7240617047f88644a407000c7f88642a3ef140420a5199834a46628dcc61d21ed460e2f786170dc618fa475cee711d6017c00184290c3600bc8fb48eb9fde3b9c4758fad00be000c214861b1f1646e48da918323ef0204400887f11ce476637b8642a373017c001842909ce46e47f38df522c523ae02f8003085223ac8bf8ff90ef63fdc8d9c5ed22c61ffe47288cb0ffe00028a8c5ed22c5450631a91d89fe31bdc0014f25805e02026fac03322f537c640091510c7d23e68a8880091d7000c21491208a271bb431f440f8ffe0a8c465885a8687019c8b241378b0213ca001cff10686015c0018ee700de01c40368fad1f9a3d3c0d28629026e3f8c3c587810f0e3fbc7fc8ff70a020c643898757120a23d4420914103bd04de0018ee7081e04dc7f7440f8686000c77380711f9a01bc7d6830f0c52015c7f8877f0f0a3fe47fb850d0e261d5c48288f5108217ca001c34300ae003400e80031fe2109c20e8fef1fce1e2c3bf87850c0621c42078fe31ff23fdc7c582ff0a6a0b542898af11f9a143403b8fac826f0d0c0388fcd00de3eb4006801d00063fc420c8fe70c0610342078449026d144e16a91f689c3243c475434380063fc41a1878b1fde109c20c8ee71fce083c47c434386863fc40018fef08323f9c2138ee7008e1384325808c89c33f5c0018fef08323f9c7f884271dce3f8c9078fcd00d613847fc8311010e20ec4868869236513867f18ff100063fbc20c8fe70c060fb42138ee7008e1034224840f241e3f3409b8fad0b021de490884e10a26194c0464513884e3b9c20c8fe7008e03f47eb83e31fee0fb46fa8df124060c140a685130ec6158422284630886118401486cb1e4a3fcc3d981ad1fea08fc36e87ab04b23142901c06b2406474a908cfd71fc60f8c7fb806b1f1613cc16a84b709760d2443688f51082474c182814ca41f011c8e5c20701190d0e7f18ff10f0a472c7738fd71fe21dfc7fc83e3241e3f343178342a41f0f8c03592098622021c901c83b121a21a41a3486b831a1a821a1cff10efe3fe43c28ff70e2606ac10381f923ba0c147c582d5068621ac8fecfe711f3011c046486b8bf2134439643439fe21e147fb820723ba3e2c16a88f9121e21ac1a151cb9fee3f8c0018ff100be10748e58fe710e23e2c16a91f31fad47de1888ce7010d47ce1f1834910da23d43fe807c9013243440451eb847e17d422991f28607017c07b8302a3d3449415151e381ba098415148bf803e0372181c3190a1a0c0c8e9452b834a480a09bc4c100d60c3c28085f3107a211441d8841121e21fc48688f5100a22fc4348813026a04dc002800902ea14ac1a385af07be0684075816101523c928eec043011921c63018870a38320ec48691898fee01f247fc8450e5a21fc47f486f80d621ba8c0c23f230121c6273911889f3247c4388364899b09848ee400389f2015c7f884cd000601bc0388fad1f9a18a43c587810f0e3fbc7fc8ff70a0246c4389831923d546060758f24a2871eac62348bda372446c7f340039fe213e42668ee7117a3f34314878b0f021e1c7f78ff91fee47d427f8713113a232c483875706323eb47eb80731e9e015c87b883b121a1fdc04091cb0006) (ReplayFast.packedGroup 6 0x3d4485833d0e9e45740a58193090a3d2479f877b05fe243c7ac474f921603d4075833d090a3d247a98f211e7e1be430d80350c86237c48889150e9e3d3248ac44f2221243e16a83e318ed1d3e8c5878e81eb242c037833d04261d3c8aa80f5031a32fc87586a08e9f0cf410981ab090a23a47a48f511ea63cfc37c861b04be190c5908f4d11c213fc8958f5b22ba3b9c57e82610e9e0a9c17f833f15d524363cb87170f29242e21084851ea5241e8aa80f5032a14ec274878e920b108420b8fea9207182420649018ca21dfc3c2871f0bcd02b6056802891ef121479f48f58c56431a474c48509063d5a473c63303ed238e20f84171fd11d3e318874e91b701748b548d9885245f2405c61d1015144e2f5851291af18748ec475980d21d623aac06b0ea923463d390828e570fb439540f580ee03d2465c42522a1232602c91b8918f1b748f548c580ba43da461c3ed231d230603591948be701ac2f942e381fe0b8a45ec1a321f122ee3d08ce49117125465e416982aa05a20bbc15702ed05f60ab817c8f5f1e643d741b5834606d20dcc1a3037105ae0aa816a82db05540b6416782aa059a43fc33f212505fe0ab817e82f7055c0bd417982ae05e20efc1a503bd07660d281d883b706940ed47c18f361f021a4c431069120b6445882c9043222c410480190fe20023f4c8cb0fd12276465889c914f23dc45340fb921603ea42fc90b10bd21d648a88748fc324543f048a3922a228a43bc91f10ed218e48f8862913723d4482439b92060e6a402c90f1009002e486800a8cb723a432d45c991b6172243ec8d90b91150e464854290f323142a148779182150a43ac8c30a850e6e43e839a86cb21e41b2487390ea0d92406c87706c91f86439836481f7203407d400b8fc2002a3f4c7e90015225e03591d2911f109c8fa486f8356456a436c1a922bd21ae3d29146836f17dc0db47c98b4a1f22434c3ef220d1ee63d087b88e6b167c39a485987da4422422c3ed220120ee31790fe820f0574083471f8f4a1c7a118c1ad04611f0e3d187c28f8f1e8c3e341f7835607da0fac1ab03e9111e1f7844682e705640b941d1835207420e7c1a9039d072e0d481ca839b06a40e641f3835607ca205c3ed081510461f684108ccb1e9c33247b78f421eda3dac7a10f691ece3d087b2858306bc160418b82b6062a3ddc7a10f7510361f6840c88130fb420441a780ee069a40fc07723991d161ea87448eeb1e8c3ba481587da4362409c06500d63d1a395c4670819142e1bc83730665000e00180650a1514be25b85148a17485c7a7425f8862142a112c7170eed077630e81a5044a077212cc25906d6097a087c54306ca043c463452d87c61bdc1a390df0c890d2601e9210865b0cb40c181468617186c39590e322c507ee30490fc83f30f4484c4135903e0d94087c8d110f103d607e81348007000c07a8fef084a186c18581f9000603d47f7842511d6043c021861b00de03f48cd8415112e243445d852d098232fc092834d03f507e60fc800301ea3fbc212861b1fc60d247d68501226a47121a4cfe301ea3fbc001842503f2477c7fc88eb021e186c03780fd0e56243443488bb11ba33a48b191512346190c7f385e91fee3fcc36b84ed21d20b0c40a834909f61f7c297472b834a20ec44b81dd082a0c1427d814c83f323ac7e68071000603d47f78425021e010c0fc820322823fe427f91b1112e243445d852d09821cac28d88eb04062aba395c323197e07ee0c690c083f303d47f7810f1fc607e47d68fd70006186c2128501082a227446588e5035607ec87d8ce922c6009c7fa8fe723fe18cc8798ff883f33fbc07e81f9113a232c4728fd703f7000c212861b19d2458c8a891a321f63f9c2f48ff71fe63fd41f684ed0cba43a4399913683f323ac0388003084a186c20a91b109f63fe409ac32f029903d608788eb026a000c20d8fe707da139c884911b0ba618240fc8fad1fe6172c8c58ff71026186c0fd8fcd108a3f8c3c18ff90f56143418c8713061a1d5c07a890121d2243c161872a908b000c30d813508363f9c1f684e7221223ac88d85d30b9618240fd8fcd03f23eb47f98813235a47120fcc04300de07e20fdcff3102623ac021800300e202341018fe31fae1bb431e88e111c6240c47a885910da211413091b703f5211600186ed11d6460415141f981fa32fc01480bb0b12111423c4135826a3f3442281f91fc5211640988eb0006186c32088dd121a20ec8e28fad00de03f4437413591d601c409a820323b904d67eb8fe3026a3eb447580710356204c001861b0c82237447088e3121a240c47a889710b221b48bf8ff91fe20f8c1a3830522960984153413591d601c440980030c3604d4320481391d6000c2f485ef117904d600180fd11d6010c30d88dd11c6243447a889710da105427d9155029a0c141a282c310d5043e08781351f9a3f5c4758003084a069430d91d911ba243441d81db04ce4812186c7130a1a0c64186410f800623ac7f7810f08363f9c8c58ff70bda04d47e681a50c363f5c90b8f4f04ce076c422887f11ce3fc431e480b834a09a437191288ea7227446588e50b871bdc31f410f9fde043c09a8fcd03f307e47d691950f063fe20fccfd7034a000c30d87891fee17b48b188dd121a20ec44b81dd03b61054182826709f6464a09ac10f1f16))) (q (q (ReplayFast.packedGroup 6 0x1e1c84085fb22fa40ec88990fd1e7a012490e907d10d2411c1029211207641fc7678ecb15660a6414e8aa1154e0a1c141816f07d20b8c1c14869a43a41f48438f1f1ef640ec02c92331ffa00c48ae87f9122243548a99081223247cc83082c305a217f47d490fd221221a479e5233a43a41f4908883aa3773f2c8dd9078a233180c8f982d105a63ea484084ed223148c641d8ffca213421c78f8033098213a48848400a3e7421c78f803100b247ca90dd21b0001262e48890871e3e00b488188050396073c1198053014e41842f78401022604344c587e6a20717a4308860f22064182917c0770646224a916c1b9245720dc914d17700f9489e027860f05ee073a912d21b0101488e24a8b48a4430134205521f810245dc47286f7120d48768438f1f207610a48fb921ba2ee239490cc6f70c89485e2f890fca42b18440298410a4233dec83f921120fa1c0484152118dae421c78f84291fef3fdc000520f81023fde8bb8ff6a417186c21480310be247aa902c6630461480e8438f1f083a44b68968654a3ff1b5c32251fd805a016404051f7a10e000478f51f5805a02028f8c053240d47be01686170dc247ae6f88080902320440dc51d988920ffa8e9d08701023c7a8e6c27318694716175811ea37317bc8ca51b78c2242628d6c4ed20f2232c840519d8c0642628ccc4232331466e0288ccca1330134395507fa0fe4264241919981d241da8cac40107fe15b4258919388b6229c43c518f8bf643f241ad0871e3e10e4217883520f146063119198a13342647bd517da10e3c7c0158031005e3ff47d49173841618148b2c2eb039d457e31188c4a2a70b4c8a9515da10e01f478f515b8bfa0ffa894c623005a44a28a9c5fb0371204e2fe8812a2971e1c84051478886199289ad08121cf17e426891e708010d1687383449023204408a4fefa10e3c7c7f7841d009a4182896c60320c144a6139916aa24f1e2c884c43320f1441e3c59078a207483c8404fefa10e3c7c211841d1fdd4406038808ca1ff1be4210863ea1fb00dc11c9112a1f300f416881b8a1e7019c1879200a1e31b4c46e90eb8dee18f2871c6f90c3618f286fc60f039d4366151912d0c8943162a28518a1730e948505099891a41fa849c74310d5421e07280f11ef6420e24290769ff318140e6463ba1aa18ea7fbc8e50c893fd607584789fe700fc2fe918d05a222543f681b89fe3119c83b4fefa0ee4184301872a9fdb17f488990b508013fae37c907683f3224c0fb81cf03f207327f3c611039d3f8e1b9825a9fc318440e6483590e24182408c81110693c96274812485931fe43fb90d50da606e488981db24020e3c164821f077a1f84432831e88fb0174792447788ee152423e4f21807a3c827ebc2891fab18cc86148e78512239a0c1c18312293f3603491f69f631cbc2f34fad87920faa7adc84b10193d6615e886a9ea708bc2f3463b91be18ea7a8c4ed0821024e331809304613d363a184ee9e9717d40478039047e02ac85c83fe9e9305d47a1c5af03413c8626583fc9dcf15f43d94cbd80ce4712177c2ef09dd21a60b781228e9f15ec239452d8cba230a07ac00301ea1d3c4348cbd1e862aa40388069040e080c7a98f4b1e92186c37c864511be23744708911222e44ac8bf84151eb614047a880eb1e4224547a6918b1eb217b41f1852d1dce0a9a7a3c119020d3cfe2f68640922b00e448a48698e9e03d44348cbd15523d1c3148f4300ce083c4608f4b1eb617cc421889d082a14043bf8f5091ef17e420048698e9e2aa465e8f47042603d47a1874f11823d6c59085010f063d423a7ccbd0e9e000c47b878b197a000c3a788f710d221c479f918b1eb23d2c17f82d5059d3e2e1b3833a9f13011c7abc60308193d568ce86449e9f153c2df4ee784c20c148a64df38b820ffa6f7c55708e9339610386548c8b19142e0864299a303dc01a808f0fcd333627688d48a6316c42984cbd890a000a652c5ad0315326e2d285be9217111404d41dd861e0c447d840f581ea07745544813889e0ffa07ac06f102603d402180470022000c471814903261e2c3c282ff0006105c7f08f891faa3fb4484c3e305aa2ba2482c78509ed21a620b8f4c902703d402080470056000c48284851ea63c847a6861b122a24447a488df0df2241a0eec08b01e9060e857890681eb01bc00180f50306023410781dc830701bc04680f50006242c0c1820303bb12147a54183842612144098f491ea63d1c37c861b10d23d440ee8183032a052c1829173112d060e66683530f06326c0a58f5b0ea2060c0c287c719a1077630d85af0a760d4c3c1878906b61304321814b1eb63d6446f88dd030606142f68713228a445c3e381dd0e5210543a887dd195121a67a38f531026084c2d88b23032a052c18283271eb613fc4844095812a118c434490b9216000a646c063237130d630e81da920f17bc31f48f788423d4a07ac06f000603d4483833901d6323424288e91e921bec1f18c350326455465e88f6986b3c847a48ca50dfa09647aa823f186932f619e86530f0a3d6417f82d51905323619e8417093212142098f491e9a462c43883e31eb20bfc79f82d5191a067c63c491f87c614aa487d08707d5241e00180f500de02343a784851e921bec3298b248e9f000c20f84851ea103d6037808d00de0cf407a8213120e) (ReplayFast.packedGroup 6 0x46b2267d2050705131e03a8fd68883060403988bf02a10bc68438f1f20fa10a48e9917711ca40ec83e80fb210e3c7c214861b01d241dc37c8642830f17c401887f90fee435436988bd037230d41c7821f030d062683e81891e7a421c78f805f085240ec173c0312262485a0c4d0871e3e017c83e80fb2076038c7f5920a830f187402e8c3524020ab41de827b109e2032069c3db0b5a1f1a004c0d300123ff40c3907d031241dc81d82e70bf642043c38785208e41e41f185b105d32fdc0cf8c0685cf41fc81d80fb02c2404c8438f1f00ba034c0048ffd00620b9604087f921aa43f40708f3c831341fc31587010caa17a40c4428b8b4a1f1a0c3c0091ffa41fc07d81612026421c78f805d051641dc0c380d30dea3022145c0091ffa17c40c4c0d3210e3c7c0048ffd006241fc07d81612026017404080e30ff240ec79e90d521f9061e36b920a81a7421c78f842920fa41fc31590871e3e108c88c9202801341fc8438f1f001210a4211907d20ee18ac30280978e021952004c0d320fe03ec0b09013210e3c7c004907d0c0a025c7d4802f0312061c14582ed05d2420417281cd05ce05bc83083ed05e608a4048825a85cf421c78f802f00ba479a172d0871e3e00bc02e805321ce4182145c189210e3c7c04b8fa9005e002483e860520fe03ec0b0901300ba073c02990610f0e44d2110c0830fee445c7e69106830f06248438f1f012e3ea4017800920fa181483f862b01f6058480980d3035201747678ecb0022073c17082ed05d242040c381070976020c3fc891102de481c8304187804e007c082871f0bce198c1c1828b030e03720c4d0871e3e025c7d4802f20fe03ec0b090130c52034c41a88db04c2062400f82e6831341fc07d8161202618a48438f1f00ba025c7d4802f01061fdc88b841509f61b4c44b8305106a034c0c0815082df134447b4097801241f4302907f0c56034c8438f1f01f60584809805d009e45cc0e7883505ca0bc407e80970fee05bc041409781fa41fc07d8161202618a48438f1f00ba3b3c76586d3222e225c0ed8415060a098427d8151030e06241c1866322e100268438f1f012e00247d4804f244e0bac84081cf0bda133a004c09720fe03ec0b090130c52421c78f805d005e020c3fc87f7222e105400482ed210217b446c40098b2e421c78f802f1222440c83f80fb02c2404c02e80c50d4e3b2476681cf00a6012c8308f3d0bde100448a898b096200242204097a0fe03ec0b090130c52034c8438f1f00ba3b3c765883504423ea4017808311b61fe43fb917704c22444369911711ca440c44b8415060a13ec79f9081098e007c04b818702a1131e07d82e78302037204bc00f012e0b9c0e7422181a603ec8438f1f244e03f484085ed11b205be019802d20c23cf404882f2822b01748b440d381f601cc8438f1f02de41f4214883520fe058480986291f9601740699077108e0bac7d4802f01061fdc36981db01ee225c1de90871e3e10a402e82eb1f5200bc04184810ff2203c1769081058604542638220908f421c78f816f20fa00340e785e9099f1844830803311b108868438f1f085218a402e81a501f6031483f86a71d923b3416182eb05da3ea4840802f0bda020c3fc87f722ee203c3f386d311ca04540ed90ff099e088423f827b10a6150a069d0871e3e03ec0b7907d085241fc0b090130c5201cc7e5805d108e210c44b80010fee445c20a813301a62e52220c91100ba069401985ef0fce10041ff84410ada123c3f88878908f421c78f9177010600cc0169061236e3cf241ad07f01f6058480986291f96421c78f805d238e411a0b7d07f01f6058480980731f96003430281cf058605bc82385f3061e339a0b7c0fb00e61e2c8dd416180ea239a07dc16f202618a40b090871e3e3dec02c80fb20c200cc04087f70da605bc8ae901289fb18746744161a10e3c7c07d841d20c103ee434816f2026421c78f8f7b00b23b2476680fb1e7a058483c887109ce41f427e8ffd006209c4040843b1fe22162138c5f10062187402c87f90fee435436988bd0372232461a9201055a0e3c136827109f2211c12444fd90d201440b0907909ce1844903416181f63cf443484fd20fa467483b883502c113f68438f1f087a05868fb816f2026421c78f8f7b0fee1b4c0b0907d119240ea0b0c0fb1e7a3dec8ce908281f721a4028816f20263dec8438f1f01f641f430e8ccd210217b40b09079087a47f447c864082c303ec83e886900a2333484085ed02de404c30e90871e3e3dec04784e7240e102c30884491ffa058441e84fc82c3421c78f802d100a435405481b902c20b0c09144fd918a40ea07dc86910e241e48438f1f084e05bc80986290c063dec047802d00a204240d280591d923b34206844923fa1fe43fb88050fce1b4c88b80ab0152076c44b8fcd082a0e541368271056613f407d8872a3e300bc219918ca2bb43dc81d512d85a206d2434c8691f51449e30891f0a2331c0483b4869a0763dec0b79013210e3c7c017805900fa1fdc369862921ed05be8438f1f1ef60164908921d20fa21a4823917d0f0e42040b78fa9246244262fd82d9245905be90e907d10d2411c102921120fe18cc1718ffd02de44b2171c04f22e505be90e907d10d2411c8be90871e3e3dec02c816f106e45dc893808082df487483e8869208e)) (q (ReplayFast.packedGroup 6 0x57c0ae82f31bc203a40af815d07da00a41798375246235ac2e3c267247d112e0af815d07da00a44c185d3081a11240ad897d0bc2176c17983750bee06dc41990d511da237c225821501ce48c4367923f0dae033433b8d830b8e18f2225c5e10bb60dfc1ba87010d9e03a414642eb86da0dfc12d921f0abe05742aa83750a9a057c6ac8e2105d600a40d485d30bb617846fd8239115a39f420689b308f2104c22589bd107a435490b8eb10e021b2c3b187c6915b38840d48dfb1ab2190c41786d30897057c0ad862900d6112a175c36d06fe096c90f8e211ab21a9c0af815b07da39f401c862900d60bac6fd82390bfa444c456882e85d73884035862907da39f401c85d102be056c0e681d105d63ac41068d27083a02043fb88ad8da6112e87b81db237e361a175ce2100d618a41f68e7d007233d41bf815302b20dd420d85ef05d6491c86b889d08020ffc48a84150ada112c258859710ea22b424780c504ce0a344b880a51359491e314884311ca323487f8d8701ce3a52175c3ed1cfa106c31c8e2100d600e4693821905d60bb40408db51d8a1fe4488816ea43f05740af81ab00520fb42e892471ab239f401c924b1bf607340ff82011a4e3ac421a805f0c36487a925c2392493492c75883ed1cfa17f411c8039130a081c693841d2491492e1f68e7d083626d2923c54d0abe0fb423d9243047617dc4dd92471a9a00fc9258d55249b1bb430d841b0c7622f2925c54d0abe0fb423d823b1376491c6a6844d24963542923c23b07da00dc22984511ce2491c73c924b8e021bc44e2524980be20d2923c23b0bee1bb430d88bd248b435446f863ca48717441f69243047e26ec2298ded039a07fc1008d171cf210a44da52439a9a34fc2fa81cd03fe080467c8d55006610d402f86ed23d7186c8f552419aba35642f5836d06fe096c6a3815d06ea057c6a1828f04d248fc11d8d3f05e63534035841b101548fe0ae815f135a26ac014523d847634fa8bcc15f02ba0bcc6a68617035648ec01485d1039a106c0ff863f19f22394019805f22f148ee0af815d05e635340228cf9086a1ffc31f48bb8b060ea445d523985da072a91bc0a502d548d633e86890bcd239e24a8567014a05ac4739204a4670ebc2c591bb216e1cbc901488590ce2212918c1ad03560a32916c13b028200a290ec2f7235948461f683ef08e548162b3903aa4071a1c33d85e6a3ef1cdc3a385e686bf163c2c98cb8849b05cc8cd8476817f18348cd9207017e05ca123c24d06be091a8f9d04b083a3c22042c6ff0109474e2c2873b23770ebc3db50618b1641828bec389052e45f28d6c60f03a146661ec82958ec616a43e34291852a0dcc148517d843e09228b9c68d08e545760f08336a2971b14881513583c24466285828ea20f1694881c3d9219107d631a81f4a1cf1c9c16f5089874642da0bfc5a1078e1d440bf427b843e033413d42db8c16073211ac23505b50bc638d82f09247248c3e0417f82661f04844817ea1231cf417d5087a0fe09ea841c60b039542063b287c6a0ff20ac428507d8c1e182c3dd5079843e0a6412450778ce615cc3d75061875e42da16ec363046a0b72823c6c50d4940ee21f845aa0271cf43db4ffd8c0e021243ec7e910f93fc6345867f0bcd3b362be83ad0b4a0f5485b87c721921a0c7664f1f875a3c7a057c0b5015e00a27f7c55108f13fae23a8fcb8c12481a7d4c3ad1ef715f43db4f3d887e1152792c867104d3c7e2be89249dc318cc0fa4ecf8d8a0f64147807505253b363188128916f208445b4ecb8b3e03340bf4ec984aa182c0e74ce7896e145a494c43f091d21e62e78878924b1a3c85b49178d2202f412d48b1a196123a3f8c79b0ea20ab44944509819a167c3cd86b9091e22b445887f110ea20b4492817f0a121f02430c3930e4e044c16f886110be1fcc48b816d0f5e333604e866704b5301e1b98256925324a43e042cb8596092a5fbc38f0ada0294089816c9317035c14948e7914e2072464c25504561a6a45fc051120521e62ee869a90e7078414648698c0a072a418c0cd17d9203e02f806b00d23b823aac05d084e18a442346438bfa43f21a2c605008a07321a0d15305a60d12172c05900f90b2687c8221906200020c4c0fd00923c9207dc03f22a642d48cb400981f6421c78f864310d21d54004880f05ca40ea004c0091f52203c2fe85fb20c2466c8404009901e1d5432181890012421c78f8ec91d9a21a41a09047040a404c314822110e60b2404048738682411c40781890bf6452a110c00903120d048238205202618a443487550c86421c1108f1e868321a440781b10eaa41fc07d86430012421c78f82d101061ff486e834107c640ea1a0c33d06820c14263821090d303ec84391991e3d203e07d90871e3e46640c480091ffa082c82390871e3e03ec10090130c521d5432191d311b61fdc13086d3222e203a3aac0fb031200248438f1f005600c4019802f005a45f47fe90611f523cf482381a904020fb443880911fde404c83c87551f962166039909090a718a40ed480f8be6225c20a880f1f95211e8918414906b44c487e480f860a203627d84408c87421c02f8f1e8313421c78f805f03110bc607f82c0831306247fe907d210e3c7c178802b006600bc8308fa90c2220343219206901b41f48438f1f0cc710a43ff464389ce) (q (ReplayFast.packedGroup 6 0x19de07282928b8f134416c8c2a89c30dfc2e3826105d60db412d86770056216c36e84e119f2011c0228d4d247a34fc2fa82a32226435442b44e18dba08fc151885709c2435446381b711a3234402980471a11234668b80451bd9216e2af854d1aba34ac11f804708f6312474046778b8e0984175802b10b648f433b85f7222620cc89586f10545216e1bf83750b8e0a3c175836d04b6157c0ae854d02be0bcc23d804f02be057417982610056017c46886dd11de435c11f82a32452216a86bc41d1a9923be36e815f02ba0bcc04087f90ff6244489582a3047e353469c85f523e205bc6a98d6122f21e146aa48d184c23574740823f08a62f4c1008eb50dda10d486c4677805648f46ff86dd0546216c8bb921e8b8f171c86b86771a120db41bf825b05d623bc36e923d02be056c91d87fb225646fc468523f883a37b2468c0dd1ad519de2fb88d121ae0db41bf825b05d6171c47786dd0cb248f40db883311da44ac33b91bf08a248fc68d924181d233f291fc8d1036e20dc8bb82eb247700ac90fc05f00f9234686b836d06fe096c17585c711de48f42a685550abe156c468802b1a7e33e42fb9113105e1b4c90f923b1a8601748c0523b8cb21b7469f85f70056444c86a88df105e068c009801506da0dec91d8d550c5e08146a586210fc61c442f386010c9e358417d82d3185d48ee30b84290c7d487e1b6837f04b6057c0ad924f1795435e1b6837f04b60bac2e388ef247a435c69f85f7008e1b7432c802b222620cc476912b0cee113407391bf1a6d435e2a6855f05d6011c23d836d06fe096c2e388ef0dba196491e90d70bee06dc41988ed2256231c33b844d237e039c6bc51bf84d60a8a86bc0471bda31262298c2381162f4a477d23d11de37fa4bfc45317a523be6ae802b036e20dc8bb88ef008e34ac2af85550a9a156c0af815b05ca23e606e90da91df35742af854d08f63a042298ac28b8f0db41bf825b0abe05742a6815f05e611ec2e38e811aba114c11f8ac2915b18bc0fb45c78a9a157c0af815d05e611ec175804500560db41bf825b0dba22b44778d4d19f217d42e38d4303ee1854317923b1aa923be0af815b047e23bc2298c2311f2037492548f9984615541ba81f70c6a1f2c35c8c4891df08fc68b88ef1c2207dc3178e7908522f42477c269179522b636e804f008a057c0ae82f3005606fc456823f11de345c47c8e1112e309a4311805d054644940ed48f982be057417982011cf2185c21487ff0a2523be11f815908a617d44638c2316d630a4477826921ae0ffc20181131b32340410084351b6122b636e804502be0574179802b1a9a33e42fa85c71a8608046aa86172475171e0af815b04d2188c02e81db108645dc06e82e51a6d0bae1b6837f04b6157c0ae83750a9a057c17585c7035206c4179844b237e00a423d88ad11f208fc9218d5d1a9a350c920828f04d235541068cf9083a274a47cc54d0abe11ec1bf815906ea35647608e7d11f20a3c710826913ae02944b848f98c4200e40ff82011a4e3ac420e805f01021b8c47c8906915b0db41bf825b0b8e057c0ae854d0abe0bcc23d91bf05d60dd44bf88ad1ab23b0473e844f1d2a487c91f924981d20a4a90fc26b135b03a46c348ad86da0dfc12d854d0abe057c0ae85c705e611ec0d48029237e06c4175837524860a3c45645c785d60db41bf825b02ba0dd40af921f0b8e48f44bf925105260a3c0d5802907da26b491e8d59249237ea928d23d02ba057c91f9251115a3b046fd82691c4206ac9248028915b48fc0af815b01ba05740af924b035600a41f688aca4a348fc0af815b1aba493e13580dd1a6d48f6927923d1ab1171e90f82eb06da0dfc12d855f02ba0dd42a6815f08f60fb401481ab051e491c925923f249e171c6ac524f847208fc6fd524ba49609ac1338e24a497157c2aa854d0ab635b413490daa48f057c0ad80dca43f0bac1b6837f04b6157c0ae83750a9a057c0ad8e431a8e391c6f2921f048211ec1f6802903560a3c704923f04e625f606e8d7085d70db41bf825b0abe05742a6815f02b60bac7218d47237e3794120921f08f60fb401481ab12fa38240db882f0c5201ac36981db04c203740668d70a43f3794120815d02be25fc2298e3307da00a42e9840ca37f351c721836d06fe096c2af815d0a9a057c0d482f3089600a423d8e3308a628944dec41b083a38fc1068d0e8b8f350c69b8d3f04ce08ec91f444b82ba057c2e342eb85d60db41bf825b243e157c0ae854d02be112c11d823f1a7e06a4179802908f635344de844d1aa245ae20b8a24937b08fc0af815d047634fc1798d4d0a9a157c23d8d4306fe0dd48b5828d1a6e26f4133867313ad45ae035862901ce33e4019841d137126f66a1837f06da0dd42a6828d1a6e099c85b89dc9373057c0ad80dd04c245aa2e3c1cd03521744014444b86da0dfc12d921f05d6112c2a6855f08f6171c4bf89ad81d211324bfc15d02be26e44dd8028889b25fc228844d1a9925fe6a884531ce1171e1bf815d06ea057c0ad828d247e22b4014897d0b8e26e2456c15b137625fc2e3c0cd1af2114c69b444b86da0dfc12d815f02ba0fb401485d305e60bac90f855f06ea15342069207136611e445689830896350c20989bd135a085407392310b8e34da4d6c5e10bb615542ad87010d961d8c29a8514915b) (ReplayFast.packedGroup 6 0x187c8a987ed0b910d060db88ed037e391c6ce8e3306da15541ba854d06f6156c3c2877f0f16392c27b90c91c9e38bc17e84d10f7e0b5464541bf805606dc1bf836d00a6011c02882551bca343c0df844d09c238dc33c8e0911da26dc3c286530f16392c4498e2f060a0d024dbce471b3a37941b6855506ea0dec3c28e4b06021dfc16c90c91c9e1b943df8c9291db004c00a85ff06f6156c468c6fd0cba240432a467980ba18a42118485137235c2270c36d0a9a1c0c23287850f6e1732226c37f06ea057c0ad862b0c5e391c147848d12f910e60ae815b029106fe0238d0f00a215342ad81bf0e06119442285cd05d71cec27941bf9c7638dc21c8e371c7615542a685b10b7e2c8a0dbc2eb037e390c6a3844d1c6613840298047005619e471f8de5036e20dc8bb8d0f00be10a4040467980a6351c028836d06fe096c6f28e43048236741b6854d06f61e143dd8e4b06020b643d58c3089c3011c6878e3b084e011c68780531bca08840db444d837e351c72182eb0bea114c22682411bca0114687802b083a0ffc44a88010b8d11362a6855f07e611ec0df8d471c86114c1b6837f04b62b0a0dfc2eb06da0dfc12d855f0a9a06fc6ac844d08f639f42708d27008a48f433c8d8701ce3a543f7c44f16d519e607884851d29170e0788e9489c306fc1b6837f04b60bac2268e7d1ab200ac2708dfb009e19e475885c3086a057c0ad805f0c3602048bb80dd13722394710918305123b022e1c1bf06da0dfc12d82eb089a39f40158d5909c237ec02786791d6210d42f78d8723fa45dc472861b0b8519e673e841d1cfa36d42e387f9122205bc76287851b6a39f40ac854d0ab63a9c2788f21099630f40528b828b8f017c04044e18c8620dc8bb805f083a0202226c02b00a6011c028923d1bf6349c6da844d2475016e02d807c889b35643fc90d52226485c89685fb1d6239843c38ec4837f0bac1b6837f04b613840df844d0cf20db41bf825b05d613840df85c7047e347c47689b708a6234468b85f700a206dc86a88df0fde348c376861b084a18fa3f7c4490a9a156c42287ef09e526de0df84e105d60db41bf825b0b8e19e44768d1f047e00ac4db88d1036e20cc4039241173f023c05549b78abe15341f9841908f630ea476cd1f047e0db41bf825b0abe15542a684791a3611442df85b1188519e61b6837f04b60bac27081bf0b8e08fc2af854d089a26dc23c8d1b0de611445cf88d11a2e17dc61d81b7106610844768d230cf2211427287ab1a5d2e7e11f845116d7105c61d49b7837e0db41bf825b05d613842268ced0a42171c11f802b0abe054c0ac854d02b6124461183f30bea114c23d89b716d62e7c2de80e9188633f42ca856b0b66023c46680ab1006201c44884031882002c25a848910ed308e1b6837f04b60bac27081bf089a171c11f802b11a2345c0d881a300a206dc62080e919fa023c6114c4180ca4902611cd0106da0dec41788330016201c053810d02162b1455d84e5060111362e3855f0a9a011c23d80f1008e08fc2268c228b8f00ac2af854d19f2011c022804308f6353491e8d3f1be235542e38cc9089a1e1469c8d4d0a9a156c6a984f109963102664cd391a9a15342ad87010f0a354c27886f10832132c66445c79a7234fc6a6836d0a9a0dec2ad8d61060213dc2e34df18bea4932615c61b0c7d06fe0df84e105d600ac1b6837f04b615346298d551be2107421184271a9a35446a980530e0248f43c287bb185635826f8c02b18a6355402f80810ff2244486a8f4b1a7e17dc6f84f4b805605740af82f3009e353469c85f523e205bc6a987851ac137c691e91131a7d36be02f815f02b603741448d4318a318a44dc41bf89c20bac01581bf00be31446298d83248e09841448e1d0c52076c4dc883d083a435473c81b700a637e2629c05f0dda17ac21491ea98a3017c0158c5118a639e40298df9245606da629c41d10b5314637685eb0852186c6f891fc988f39e46238e10989344cc8fe4c4780ba18744dc4c398e1e31120dfc1bf05d617dc87e883722ee48ea615c6f10f5631424bfc423084e3a323f7c449108a0db42aa83750e021e1c3bc87ef07d61f1c3788c5118721f4462942e587c630e20dfc4e1047e0bac015836d06fe096c2af815d0a9a057c172897f18560bcc02781bf041611ec6238c4908a6394c708805d00fa1fdc36980870ef23a22624c15916d630a42a6855b1892044c620878509e131266d28785187610cc6d74c478a9a157c23d836d02b2156c3dd84f7189230a45b58c47188236e639381131b713126229844d1ca63a146d2870105aa30bc3358c30985708fc03d836d06fe096c2a6855b04221e1c3dd8e01185611242298ded0f1601442798844985730ac38086f1159530ae2af854d08f2450a5eed1e707fd25fe11f84e106da0dfc12d855f0a9a25fc3788bdb0e0211e4001845117a525fe11f84e106da0dfc12d855f02ba15340af82f30c0a11ec615897f24721eec5e98bdd089a19ac3808bda92ff08fc4bf8e52985708fc1b68375067a0fac5e7c3e3179d0b9611f807b09c20db41bf825b05ca058407987010de22f6a172c4e104020b94477c15f02b6231e14480dc85cb138411f807b05d600ac6b580f3011e1c0417287f9100a231c05542e580560b92463c449095a16f46fb86f1084e2c9242dc4531e95))))) (q (q (q (ReplayFast.packedGroup 6 0x322c00186f9164930ae5c18dec918f00b431c815d02be056c1798c2b1ce2120c2428e811af2231c6234c2b805a186c02f8c2a9917322c3f24cc98bba1a8a110c221242d322e000917711ca47fa620c15d02be308c30d805f05e635340198c2ba2f6241a611cd3f1707017c90547e58fca34ac2468cfd01d226de69584831a3526560748d1a913f01ac40547e5836e197467c87e51a2e00e42f7825f1a3e06fc1b6854d0dee227c68d86ff0c36241c46f88dd1222435436983ff242e1124684860b0d361edc3bd861b0aaa0dd43e386cb0da218cc1308d0b00d6076a476c7c70d95227e37b88018bde245448888df18551f9667c81bf02ba057c400425f837e05740af825f0fca33e468b880185e6342490b90d511be057c0ae82f31a1217c48b147e5a43606fa30cc4650109097e12f81be86930d2431986311c550d2676986351c490c9e02f841484bf17bc0ae81590c36190412f88df11ca244486a9177000233e468080390c8610048cb8d09098234bc02782f7024d0bbe32e9136837f06dc6a381bf1c7e26dc1778e2f064e343c016843d00021fe48bb891121aa23941a483ed1c66186c6744349869238cc2f7919709fa33a430c8e4b1c12185430b8e4f0c0e1c5c0d587e51c8d0d260ae815f05e62e0c6f280290be206ac320861d1c110c9e0df8e3f136e0bbc0db8327069206a40d5821313290d260df8e3f136e0bbc71781b7064e0d240ae815f00520fb471981bf1c7e26dc0db83271a8e157c2a680f11c6e10c623a88ec8693011c02280431c6637947f98d9c864f10c4400889e85df26dc0ae815b05de05240a383270ab614842aa851485df26dc1a48c230a4205742a6855b02be38cc1778d9d09e2132c4ab895500510bbe0ae81590a9a156c09082ef023d308e0df8e3f036e26dc1a4889f02ba057c1f6894d0051227e2188437113338cc5b58e36869326dc0df83489003011c71943498056370c71f861b084a3f340348899113e2444400834900fe343a1a4c047008638cc1a48d9c936f06fc71f89b7184631042148d0e9883011c719842d01e238da611c9b71a8e157c2a68c23008e03c47198e3708ea113c58e4c23837e38fc4db8c43005638ec687805f0102308c6208e2e988717bc2f88e3300a63792620cc410f06393a620d17711ca186630c86409863071412a4c23a2ee23943fc90d5170638cc607c5ef22c52e0e02980511bca443c6ce49b79c7626dc0df8b83036d30160ae815902412e0e71f8b6b1c6617bc6a3803901e223646874b6b8c1228ee232840c936f06fc71f8d47036e0dfc0ae836d02be38dc4db8029035206ac2e985e104aa379470480370be2187451d8b6b084218fc46f90d503723f2c27384e51b3a0b647254b6b837e38fc37a8e36947738dc6a3855f0a9a38cc23a842d03061b5c34f49b79c6e06fc71f8d470abe15341f68e3308ea10b4476c44f144906fe6a3855f02ba15340af81bf11da00a41f68e33136e38dc23a844f22d526f64ea869a936f351c0af815d037e23b401483ed1c6600e42ef8679036e17fc1bf836d0e0626dc71d8419137a09546f2869f0bfa11241ff8895100203c42e38d0e937b0fb47198e3b007226f24fcce3b07da38cc2aa854d0ab61e1c3c08e4b09de393c28a84c909fe28f24dec4190caa20ec1068e091a1e01ac226c44d010526de38183ed1c66177c2ff837f06da0dd42a6837b0caa1e143bf878b0f6e393c717869d04aa20ec4de8e0906660c444fc48ed836e17fc1bf836d0a9a06a42f0825511da38ec4db87030d3a27563c287b6936f23b471d836d06fe06a412a85e1035606fc0db85ff1a8e157c2aa83750a9a38dc4db8e3308ea113c34f86fd1c8e0a3c86489d50d7228ea4dbc1a91bca0db41bd88711b3a481c2728e4b06020b644a048ed837e06dc47681ab1c1206a46f2836d06fe09542f085ff02ba05641ba854d06f626dc381869d0f6e1e1c3bc873b0e7a38bc1998e4f024e0c446ce82d113bd26de0d4836d06fe09542f085ff0a9a194c34f869d222a481c4bec73b0f6d23b60df8679036e17fc4ca841f0caa1c0c71b467982ba057c8d345c98bfe1952226c4330ff21fdc488911723aa223c72587791c9d0d0614780dc837f06fc719802b036e17fc1bf836d068238ec22686fd0cba18ac2e48d0f008a010c12a8de51b3a1a7c2fe84cb0892100c44a86550fda083c87c8e2e8b93113431581b70bfe004c00a865d0bce0d0471d81bf1c6610cc000805f08661fe43fb8911222e47548d88e4b0e2e393a226c1bf1c660d0471d85c91a1e10cc723802b1a8e05642aa8375089a013c6f285fd00021fe448890d523aa0ffc8898e4b014a43243bc8e4f0f7e2e12226c1bf1c660d0471d85c91a1e10cc7238d4706fe0dd42a6855b1b3a015427884cb180a0804704828f089917261a08e3b037e38cc0db85ff0a9a156c0218d9d09e2132c2e487030cf218bc67246799c8e0dfc1ba8e09051e039c6b8827301162f9a2e4c1bf1c660d0471d80431b3a132c2ad854d09e2351c71b9115089e022c6074341837e38cc6a3837f06ea0d04315862f1c8e3824147844d1a1e03c471b9115089e105c0458c02889b01ac0af815b083a44a44be4341837e38cc0158013002a06dc2ff837b0ab60d040278de5034617f44768e47090638dc38187850caa1dfc3c589011c96393c71786570e26) (ReplayFast.packedGroup 6 0x82c685828f184d132e695815f02ba0bcc1bf83750c5e18b433c8d0b051e013c13484cb0f1623b2265cd011a66345c2aa854d0ab6347c28a84f1099613fc637405986da0dfc02a8255036e1c0c18181bf06ea03a41498db900b2276441d924b17c901660df80e906fe0c0c1ba829302be05741b6805504aa0bcc17281b70e06157c2aa854d0ab62d7430a862f0c5a492c7028df10f9601645f78bed0d56436a5aecdb9037e03a41bf830306ea0a4c0af815d06da015412a82f305ca06a40ac854d0ab637c40fb924b1bee00a40e2804f09e2381402e8b5d17be02045f387f702261b4c6db915f1acd38167128e01891a35b26fbd24b131137c618180e91b7206fc1bf83750526057c0ae836d00aa09540d481bd040200a492589d29b73057c0ae836d06fe015412a82f319ca0c0c0df80e906da0dfc02a8255036e1c0c41d924b06ea0a4c0af815d05e617fc1bd878b13b219543168679066607141f589dd17c62f7c19f8be093bb107472949d9836e1c0c1b6837f00aa09543c58303037e03a441d924b06ea0a4c0d4815d02be06f40148c4713ba0fac2de89cf0fba2762674c28f248d26f62ff836d0a9a19542ea89bc85d735346a991d5236235843bc8d6485cb00b40198d4c80ab0c0c1bf8375249201549238303037e0bac92582e485d70db41ba8ce885cb06dc17582e51b72339456b4db986da0dd43c583ea80ab01540ac815b094e0682674c62f03ee08141f54055836e1c0c1b6854d0b9a01543db4c659da212346c646278ff644ac3138d5d0dce473a313c7fb22561fe486a82390c860a8c3738e808a07352c7298de900be13862fe883489a3359474486431c0901560db87030b9a057c0ae85ff0d3e177c2f0802900560bac0ac87850ef21cf439d878709a221a4091805489a306dc17582e50e060c0c0df837f06ea0a3c074924b09a23b4c7128d890c4e0162268c4d10c46016402e8d750dce247a268ce191c2210cc3738c6a80b30164462884322ee339404042eb8e0617fc2a6855b08ca22fc20485cd09c20baa172c3031a560dfc1ba82e5051e491c2468cfc85cb06fc18181b70bfe1c0c67c84d10d3a17546958655040a33e40df82011a1208e417244d19a2e34ac2ff837f06ea15342ad850310d2342c147826918ca082c91c82e31a5e340427b84d117cd319638188691a16309e13488ed9a260db41ba83eb0dce0f8c632486986da0dec317820110d2112c449873d009e0d3417e45039a561c0c61387031a1223b411c850305cb344c1b6837507d61b9c17245038aaa156c1029141245e1e2c6998d050a32347c2818bd6984f342411c8d2b06fe0dd4685828f04d21b9c61348ed9a1218543178d0b04d201ac321888903b5185e3c387b6860706dc32e86ff060623b430b4ce5884e107473a4c4786da15344ea4901806200b469f48efa1021b2a476c5ff0d3a18ac1b6855506ea153436587b70ef21f1a30bc1b70606186411081bf1aaa348c73c802d0c2e37e432185fd106e45dc20e883523fa01746c188ef1c39185e69186ff0cba182c30b89010c2a18cc02f8e1d01021fdc4dc88ec9203311c480805911de360a480c60b010a112432e86ff0c3239e42aa837501021fe448883ff0bf23ae46458db11e423a8c36589010f8d322e027921c988f387402e80810fee03a431488ed8da623146c14847a3ee1eda181c1b7044206fc1bf836d04aa211c4768d550466197437f860b0c2e0c0c751815f02ba0bcc73c802d03520dfc1ba8c470c62017c5ee8c8b01021fe40748911051a465c75c87170bce265c0fe83e31cb9311e7518ebd0873017c891888e860700b402f8c470c2a19e43188633009e3af470e8db1060602046e887f70872445c27d8326988f311c645c05f005a02045ee87fb04c244ac14f4c4782b2056c1ef85bd03412f7637f91e492030db42a6877b1d721edc2fc869b08922f72476c8ed0efe2402476c1b70aaa18ac37f865d06ea23b2480c62b037e08840db865d0dfe0db41bf82550c16185c0af815d05e606a42a6855b0ef213bc3db89010052311c84e8654988f05740ac8127144e28b44f28db912e9240631581a9002a47ea423c1bf044206dc32e86ff06da0dfc12a860b0c2e348c31581a906fe05741ba815f0caa20ec0de8d0b01d200a467e828d04ce274a30bc15f02ba0bcc0d4836d06ea0dec2ad88471a2e348c20c862b0caa20ec68f820b0efe24046858d1306660fac30b8d32908f10740d4836d06ea0dec2ad8e79084e18ac32a883b1cea082c3bf89011c22394c19983eb1d12185e18883e313ed08860db837f02ba0db40af82210c2e311c42382f304aa1862623c221188e108468d4c478852088202dc05b1b9d185e11084290c2d310616c8bcc8c2f31040df8cf91a56342437186170be2491490b4c41844205740af82f3108f10a43f2c41b1a2d17a68c1825f891a35e2110c7e5037e088412f85e9005a017c91245e982be057417981b70cce35340198c411aba17a430d805f108d31060df86e3188117a601984910bd1231e6a686198c1218622f4c05f19de054c04085970ff236bc4888d37091246e212fc1bf0dee08843f2825f036e308c016861b00be2e0c0408df722ee239431f89070bd217b46f68e0108ca13942044221837e1f941108d510df23102110c1bf0fca088437b88c6844306fc3f28221037e)) (q (ReplayFast.packedGroup 6 0x112a474cb690472120c6ff467780aa027c1bf8375040e18bc270c67703ed103e6a8823900050c0e2708d4c85e719748f041a782ba057c1f680470051027e04f81a7054e0dd41bf81a7051a157c207836d05e6095404f8055037e06dc2a688e9135e11d41a0844f060626124d7c37506fe0a34474815d02be011c01489b3047226162428d6a91d305740af84170682011c33c80290bc226148ed924b135608e4474498586da0dec210841f1f9637e475184e509ce08e475c8db106020b644d747eb86fe0dd4674440f834e103a270c2391bd9103e2ef836d06fe0bcc12a81b70ba2157c2a683ed08ea1a7c36b809f037e0dd414682a7081e492c3f584e085e7027c02a81bf036e157c1bf815d06ea15340af81a905e6011423a86790052069c14682a7081e492c8f286d70dfa138627084851ad9138631482671af2105c0c18d82881f275c2278341890a35e2153c4851a6d069e0728054813f385402a809f034d08860728d7c834f354402a81bf034e06da0dec15d02be260c4c28028834f18a4035815f02b603746be826721ee20f441f848d21aa44ac74b865d021a1b3c31586791d22011490b8002821b1b5c15182a7046608e41f180031cae0114104844a813f0dfc1ba807f81ca0a3202ac37f06ea057c0ad8055021a0d0402a809f1a36017c0de81bf1aa2088403f837f02ba0db40af81ab034e095400182391372081472b89d9081e00a41f68e71083a1382207c05f081e014420e8e7093b3395c6d4922b225926e60018239035605742aa855b02be261401489b9103e450428f8dcf1d3e14345eb49b9800608e402f836d06f6395c207897f0f0a3a6c17d82d31799103e11c8081106a1fe42fe90d51ce244b44ec41a7837e0154110807f013e346c0de862f021a3a5c310805f02ba057c17982011ce2224c20e80810fee445c19384fb081e26e40d38dcf1f9a1dfc74649b982ba0dd41bd815b02920cd2207c81f2282373c8bf8e9e821b04340db865d037e088402a807f0dfa18ac367809f1a36017c0de837f06ea103c1468c511c29103e0db865d037e088402a807f0dfa18ac367828901e5043602a809f1a3606fc110807f036e0dfc0ae836d02be25fc20e83fd1ce20bcc12a409f821a06f404f81bf0442015403f81b70926103c5c0844f13712e0602f8483090a3a046bc865d0dfa18ac367828918a23842207c09f021a06f424b8493037e0154224822100fe06dc1bf815d06da057c17982550fd62da42af85550a9a156c0af815b00be120c2428dff21b608e406e808104c2103a0dec15d02be240417982e4821b027c22481bf0442015403f81b706fe05741b6815f19f2113c68b82f304aa1fac5c0409f836e06fc110805500fe157c0ae854d02be027c0868d0905e611d45c087eb0dfa06a40ae815f0df628d401481bd182104361b6837f0362095404f81bf036e088402a807f0bfe04345c0c4831a550d061a080f2821b197437e862b0fd61a7488a810d0c2f0db42a686550c2e08421fec5ff07f9027e211809e87fb197437e8c470d39027e0df8055044201fc04f83fc96d3120c6ae43fd82ba057c1fe8d3f05e60b944dcc4831aba12146d78d3687fb017c0db85ff06fe0db40d8803104aa02043fc891122b635342418d5d0cba1bf434e810d1a86121431489b91a6d027e0df822100aa01fc0db855f06fe0db42a6802d07fa06c42658255013e11d43f58a2389063a0204fc09f07fa0db41bf81b104aa2f4461d83ed06da0dfc0d8825502ba057c51189b30051288e1b6837f036209540df805502b201442038b69187a03cc016815f02b6017c2418835010217043fc90d5036a03744dc81131b3236dc0f08fd687fb06fc02a822100fe06dc1bf836d07fa095401685ff090637fc32e86fd0fd61a7488a810d14452d967408b651af10ff602f855f00aa15340af815d05e611d404f802d037e088403f81b70102120c3fc8805173e0ff410081a902ba057c47c87eb037a289401443fd8abe01542a683fc96cb058470848f98abe0dfc2aa83750a9a156c0af815b051e23e2511c05f1445027e00087f9037e08e4119802d00aa06dc110807f0bfe017c241809f1bfe197437e87eb0d3a44540868a239bc2121431489b91ad504361f6836d0a9a204c89b409f89062444119802d0abe05740ac85550a9a156c0af82f308ea1fac74083ff0b8217142fc8ed1090a322c86d8db7137238941008b65013e04321fec475180501fe2af815d02b215340af8d551a463a44016842300be31bc03f82391bf206a417984751cf22e045118a25013e00a40278db1021a1fe4040410d92221f9c08683fc80ff35546918e9118de017c211802d0abe05740ac854d02be36e46fc81a905e611d473c8b8118762894014804f038a36c4640811300fe44bc1fe4db998de017c211802d02be056c2418081106a3ad43fc85c1100a2e7c6c189b901ba0a2470e4c6f80be108c016815d02be056c2278e7905e637e411c80810ff644ac242849723c6360a265c42f0996190a613c72f0e3d2f9e0d58bdf8bfe0dec2ad865d0bce1e1c3c0871e96bb0204899918093b301446d448ed80ba47048c048138e5e1eda265d0b510250c0e11c8c3a80b305740ac804f23890156110805506063ad424680e91b05015618181bf036e0dfc1b683750bfe1c0c02a825500b234ac26586550402) (q (ReplayFast.packedGroup 6 0x15c00d81db107a20fc36989112256237401a8d2701aa02a44ca862921fe120c48a85ed1a56345c697865d0c62230a054cd051a1615541ba837b0ab634cc19d851f0a1a0c6462d40a78dee0a8a01ac23f0dda0a8a002c0c501e600d40538d0f000a09ac695863304c207c468f8cf9011e0154006837f06da0dec07c81fd0402348c054861116d6481c8d5825b09ce0bf40e840a99a2e02a43f2822081f3015403b8d0519f2343c02b800d0abe0dfc1b6854d06f609546848239006e03e468082a51a26086c4388d170f0a0ff469782fb1a4e11ec169845318510a960ae8159040a048469184c109ce1f947f68d1681f300dc11c81a301ee002c4179217225a348c1028d12806b343c0028cf906fe0db40ad803504aa342411c8039819a2e3a01ac0c501e6029c687800504d634ac1308ee1006a348c182863300aa01dc68281f11a3e33e400e82a51a2e1f94054885b1a4e197430586cd226e1ef4388876f0eb234ca01ac05500ee003400e837f06da3fe4207825a800b03e401a8055014e078c0f88d1f19f20a9468b803900090a9667c8d0f00aa00341bf836d02b20dec5b591a92356096c6938d011a5e08fc7f08d0906023102002cd0f19f207c468f803506fe03141ba829301f2001405481658b7a12b2054cd170dfe1c046938d230fca216a002cd1700aa343c67c81f11a3e029c03b8d05006a078c0f6837f018a0dd414980f900ae0014047800d0abe153422484a908f602a40ef8b9f1006002c2e281a307fe059468441df8466113a054c88d1122002c40381a30156342411982da800b16f40478057001a056400280f71a0230148d484e90982345c69785f90152223440480cf025a2a920b2c83b0fca348a07cc0c501e500d606280f303e2347c2de815b02b206841ef8055014e33e40478d0f00ae0dfc1b6848b09121234695863302ca34040ef86ff01f2096c6938857047e26a401a41df99f2343c1bf836d23ca096c693823f157105962de800d02b230148d484e90982345c69780390bf202a44488807225603e48f28d27047e114c5cf40f98dae1bfc152823f1a4d02a668b840108061f942248d230e0212b2053c1f11a3e33e404780c51a1e015402b800d06fe05641ba815b1a160a3403c81a50c52099c07985bd03420f7c2458489091a34ac21686d10862052c18281df107a244456e8413006a340460291a909d2130468b8d2f007223da01ac805092233b40a980350fce03e405380a9046608fc11c84491a4e3424305808481f303e40b2887715be23342d944318aaa0dd428887c6885b1b5c29541f1818a03cc02a842d1a1601dc68285010a4215542ad851719f2343c1bf836d02b607c4130826b1a5610c412d8d27047e03345d044318c662f72207c65d0c660dd41bd85ff17ce44dc3af833483e301542168d0b00ee341429085550ab6145c20781e303e2140467c8d0f06fe0db412d8d27047e2f5a0f8c37f018a0dd4149805503c601dc67c8d0f001a07c4218844f84720b6c68444318c32345c20c8d050a0214842aa855b0a2e30fa0f8c37f018a0dd414986ff0cba01540f881e300ee34142808cf900ae006c006801d06da153411982550c16073c21888470d3510c622484651a2e00e420c8b9f1006201c88b88911be61052207c40f091a34aa207c05500ee341428085210aaa156c28b840f18d110b6062805503a60dd41bf828d1a1e099c314805721ee210c3698485091a227446e8d1b1a56103c8d88d33085a235c691442d8c621c048f28c6b0de2349a207c52119f2343c1bf836d0aaa156c21284131a461c0431586d123ca096c693823f184a0a9e3b185148443479442d8d26837f14043aa41bd82ba05640178901238a34e20d3c6e3145505861f18a0c821b18240238a3a80ab027c0788054813f01540db809f044218cc0b0810d1d22081c2168892821b015404f81ab034e0584738815d02be0a9c08680450052106c4cb410d82c235440df809f04420a9c31981f704c201540d581a71ce206dc32e855f0a9a11d41bf836d0ab609542078003242e06f45e98833008644ac5e8810d07ea1a7c5ea860709ed0a9e02a809f0356069c0b08e710bde35440db82210cba157c2a68475037e0dfc0ae836d02be07fc12a800321fa435446f808b0052174434f841b0c361b5c483416180aa027c0d581a7037e0a9c0b0820703fe10c473c8df9089e00e411c85fd2226105c85a83fe88631be421088011bda186c90b85f10c7505862708421013e088435380550356069c0e98161090a2d920b0c15f02ba027c0d5816100520a9c2af854d00aa069c2184161837e138404f80550356069c1108161054e0dfc1b6804504aa19dc48a88950fda485c4c24677808a0c0c5e844e1836e027c1108633112610b40b0844b890a360a216c6330cba15541ba86fd11dd0a9e04f8221085a0584153442d80aa027c0d581a71a9a06fc103820303fe35546a58d3f011600fc2f7842d02ba056430d90ff11be244486a84010372443c26082c3024e34e2110c55f00aa027c2a681ab034e11d433b822106da0dfc0ff8255036e022c474422188963a5c02a848d0441112e02a809f06fe0dd422580450cf21382225c1bf00aa027c22581ab034e0dfc1b682550abe153423a8b690fde288a474c15d02be00a42e885df0e1a1a7a225c233089623a4207444b808a) (ReplayFast.packedGroup 6 0x10a4042c08508463a4201cc055001a01ec01a80f300720216214841d16d639e201cc08517ca0e6c02a8057120202043fc90d5060600e43578299117a3ad201cd13b00aa015c0ad816305ce08e401c8d82873735ac2468dfe860735c42468e46810b01ec07989012276015402b80350cba1bfc30c8303073638fc71980810bde1fe448883ff0d9e11242e58084860701ec07980352276186437f871117960c0c20e8be48e2344ec02a805702b61c440b18bdb173608e44188d6a8e230a6437b8df91cf2107409846799c3a38948c18e108cef17b438b8d8c8cb7119440a46578dfe03ca31dce1504ce35f2265c04b0995187e1ba85550cae4324723881f1b86068c31781ab0bfe0dec2ad8e4f0f0e187c3df851f1c961c7c28687130bf618ea32bc62f03562f7c3c589f88c77307c52586570bcd170e91f8d088997182c12981cc88a7037c02a445186da15342e6869f0c0e1eda0ecc15d02be177c2f08028813f03c4075809e836f1b443e3812d8c621b3a076c05500da38dc2428d70806f017c01980810ff21fdc24584891222445c8ca8326806b00d474a81b7001a132c73e812d006e361c03680731a4e375421484271d623a9c8ce860310e246ac6ac92071b6a3b14076802d098203dc6fd85fb05b2204201bc4531c4204b42658e7d036e003401a8e9506fe0db41ba837b018a00dc6ea806f1a4e10a42138eb11d4e467443891ab1b6a3b140768dfb04ba0c0416c8e43051a099c91e8c2081db21c48ce837f06da03b412d8fe081db0dfc1b6837b0416096c17e886c806f132c73e81b7001a00d474a81d9006e349c018802d1bf63564308872a806f07642658e7d036e003401a8e9506fe0db404480ed1ab2096c01b845083b3170c2298e21099639f40db8057001a00d474a80891a4e18ec6ac808f1c86099c0ec91888c77467439586110429170e06284531c42132c73e81b7001a00d474a837f06da0dd4721828d04ce03bc12d8fe1247a2f2a229c12d099639f40db8057001a00d474a80711a4e10a42138eb11d4e4674301862f10e246ac6ac840d1b6a3b14016845309521952229c201221237ea096c4cb1cfa06dc00680351d2a0dfc1b6815b08a6349c2e1807500ee361c6ea80ef1c86096c6ac802d23fa023c3fc863b025a2a3a31dcbd11fc248f2096c05703ce078c09687e7019a2742096c12d019a31622e1c0351d2a26b471084531a4e18a401a8e9501de390c6ac8c491189132e0db85c300e2349c0198e4300ea361c2658057001a00d474a837f06da05640af80810ff2244486a848d1d8218ec2e0861b07fe3ac42248701107637ec12b9113018648f231dc1b70b8601d46c384cb00e2349c019805701021fdc88b848d1d8245dc47280771baa0fcc01a8e950abe15347e68ea70b7a18ec25680ef08f518ee01a8e950dae1c044838eb08b87390c26581b700ae38842298d27006618a42e180351d2a04ac07480788b8737540398d8722d22312265c453083a349a229c0350b8506de01a8e95030f03bc02a41318bfa00fc8989112806b00d42428d86806b00d40708d58806b02742428d870cb618ec0c384531a4e12146c38491013a132c75881b7005a017404087f7222e1b4c3fc81d3034a157c2a6809d08f205640ad80731baa00d43148897082a082c0998131172e2d5405087e68997114c693802d00ba02043fc8911030e12442af854d013a11e448a88151cf9061e2298d27005a121467a81531bf6132c758843b0be219dc710805d23de020417381868cef12146c3809d00ea06da31dce2100ea0152265cdfb099618ec73e465b88a6349c04e865a8c77180c248855f0a9a027423c863a8997114c693802d0996390a229c4851b0e0274229465b8922157c2a68479087610bc7588e7d0c0618ee206800d036d07660d288090da60764067812d0015171606a805489c316840be445380da06da228cfe11bf5113e2f5863e886338dc74b91811c2910b66eb8e25037e3aaa207c3752191100e2418e3687c304cc3a88ddc873710a471f42db97ca03345ca42d7890a08f2152c88307c908f62af85550a9a156c6be848321b507c60ac815b0341077e3c487b682c7308c6aa4059805a314a01ace211baa398474a86290846471a002c03502c6194c0028cfd1a1e01641b6837f04b603a467c8d27047e157c2a68d1b08f21bcc2288c4482c7343c1b6837f00b2096c6938cf9047e2a7a02ccd0f02c601643738d2a80b300d402a800500b233f20b1c03500aa001467e80751a1618a40398d0519f2343c02b800d0aaa0dd41bd855b03e208e40ef8d090416344c198830f047a1bf40b18d1f0a2e140464e423d9a16343c695822184d2247a0f8c03500aa001467e80751a16343c02b80f91a560166315805882c700d4054805481f309a48f49180815317fc00d801d06f6156c31588d080b31bf432e80d50d9d00d602a800519fa01d46858629034a01cc6828ced19f2343c00d801d02a6348c01a826504d2098c69580a91a361be421088c1030634cc68b863101f2199c32e86091186179c69787110bda43fc46f88dd11c243548f686d3242e17cc44b8d091a260c5423f80590cb6340443d823d02c60b5c1f087ad073503e669180a91a36343c37c8cf90abe0dfc1b6854d04b6349c23c823f08a230e2054c005248100d667e80751a16343c691862900e6)))) (q (q (ReplayFast.packedGroup 6 0x57c061823304a622f4097800304e32dac6f641b7834606dc3fc85c6836f1be404e803502b2057c4888265036e444422480c304a604ba132c1fb006906de01a8c2b0362058e070848502c5068e01a865d016a02dc0258049009a02740d187f90001068e01a90d5034636946158ded0dae17c40dc869f05b2181c74241a3922204be2f7815300be186c04087f722ee445c472841504e21e743cf8cf103461f8a087c03502b2057c02f861b014e02043fc917712224354472810f025e030c621863f0dae1142097c44908d211bc71b91111c65043e01a823304a622f46f240a782b2057c09740858016021405381b7013a00d40a9815902be017c30d80810ff21fdc8bb891121aa445c472841504ca33dc17382711d02043c23788bd0466030a138c5970c3617bc87f827107fd0b9e67b85970c3602740a9804d00963a046ff85ef22b643fc138c43f2329099601a86e3091a120c8c18b8304ca01340258c2a84cb06f40ac815f02c6030c0718253000506f6234846f1ce106de0d5803502ba05640af802b006600c408786e3091a058c03a802907da30ac12980c308d2120c738410f82b2057c740810f1bfd058e0ac815f1af2043c6b540a7814e002a097c02b025d02160058085014f391c24680a71ae104be01980311c663794087c46f0157094c06140a781c6100a042c08500ba002c04e8153014e33dc055800d0056012c0408dff04e223e2055c0a719ee017404e803502a605640af80ab08d2030c07182531b1237fc0188271010102ae053855f0aaa15342ad8e97090a038486d40a780ba00d40ac815f0dc6460440580f9108617bc1199177010200ac061846908de288c7384085801600d40ac815f1c1238943718b831bc2094c02580c308d2120c70a400b806a01540068057001601d40428711014e38246a18e25005a120c0408e1522ee23945b58678814f01540058075010a00d438880a700e6015c30e810f005a351c69e80ab1aba227c8e385ed1a961df46b0410f8c3a015402b800d006a02043fb91770da6239461a810f04d2100c3578b6b120e38ca087c05500ae187403a80731bae10b446091c71da61e0c73240a780aa015c71f8d551c3a3ad40168b5c810b002c0748084811f09840ed4085811e00d432e8055001601cc03a80a70b8a021470e8dd1118204b475e40858016023c05385c5006a19740968055001601cc03a8057001a02ac042802d01021fdc88b80cf0df238546e788c11d3d033e6e1917f1c9d029e21184291d21023e01a865d00aa002c039807500ae0034053808f0dae015400580750036007403d803502b248d42f3860b0d161c4410a816316c62f440528c02814f1b5c3188085806a02ac01680a7010a38746e888c11d7902ae6aa8d3d1a86359421488c0811f0154005807300ea015c006808f005a355469e8d430852186c8e381bd1a95023e02a8057001601d403980350dfe175c32e801b001a00740a9836d02b215340ad80ab1c7e33cc0428e1d1ba23a440408629118211fc24087f71d7a1b4c88b812903b6225c20a826304ca0c540998507011d02ae36b805500ae029e214920e811f299454d85770732043a01bc1290aaa0dd43e3400b806a002c02a8057001a00dc214808f015600b404087f70ff645dc88b912b11ca029c6b880cf047a36245b585e8819f015c03b8d6922fe363c6b8861b006a182c00e86a70cba033c89b867721fd029e02a8077006a182c0068485091a033c6e18dcf1bae197431986ff0d9e09840f181cd0466029a067c057006a182c00d917f181e033c0e98349006a39c474b8e9f0cba230c8a88e9a819f074c1a4800d003a00d45b58e811d12197437f86cb0eb644da055c61b085200d40a98cef1a6e00043fc87f71222445c20a8489091612146a88b6b05ca46e46a6408f80aa003401a808f05ca00b469b848516d63542047c07b00aa01e430d842900ae056c04087f70da6445c20a84fb011e02ac6b6408f8852186c02a805701021fdc88b841509f61b4c1ba837f051a01ec03c815b011e3824055c897060a052a047c485006a15541ba8c8d1c0a385432e86ff036d00e62f783fe806f015402b800d006a38fc6aa8d83005a021404087f70da600dc6e880771c3a18a44624037806a38fc6c18d5500aa123475a800b00f604ac03c8633006e098432b91e4806f00d40068085091a3ad4319865d00ae182c00d801d006e12141198e91039a1bfc0f186ce806f00d432e808f005a0db42a680810ff21fdc3fd8805222e44ac055917f0546112475e86d702521a6a005c05500ae00d41bf837502b644ec480871101021fe43fb91170072098414681ed052601dc0f1800b1c7e37e46aa8d831ba2068c41a8239011e1f9c2e08b8f025e1052005c05500ae240404087f71012445c89d861b082a00dc6b58d3f1b7e023c067812f0266263c005403780aa015c04087f7222e186c20a88090ff2068c01b8d711a8e370c04787e7025e033a01bc5f11706186c01a815305ce1be46778d37006e231c6a8403980aa00e403d821503d6015c01a87110a5a1d541cd8b8306060b9c3718d5c8eab01ec01a865d0d9e1b5c37f8b830e572614475452d80aa01ec10a81eb00ee015c48080350e2202043fb91170ff2435400d8e3f1bf235546c18dd10c8620d4246917f1cf217ec75a8ebd0a5a3ae2388c055001a) (ReplayFast.packedGroup 6 0x344c3e383eb05a60f8c63d8c7f0f9a31f201cc037006a17fc01c862b01520ff432a805504a61e2c02dc0eb042100e601b803500160dfc2aa837506f6156c147807b0072003402b80ab00da01bc92580890b9218b43c587cb0666147c02d40ab801600d40ac815f000a34ac68581fb2302345c4db883d08d24354061823304a63424053c03f0bfa444a01cc00b006a015401c8041025e26da01cc03500aa00dc2ff800b03b2311c34d8469007101ee6878e4704e2391c03681b680b7056c5c88bef17d20f845f04037806a1bf4381800b006e00e601c8054809305740af8987131200a201bc0350dfa1c0c0058037007303ac4db4037806a1bf41ba855521921c0c005800500da01c4076924b06ea01c41bf806d051a01bc0448bef0efe1e2c0ad837506fe0a345c8836d06f60cc41f581f117c214dc1f08be8801700d40ae815f00f6002c01c8037009206ac02d8703021e0fb40fd802900ea03ca02dc035007200dc00580b5009218bc09380ab014e17fc03d883b0caa311c3c2820500b6015c03a80c1120203cc5b585c313ba01f43fc862721aa09ac8a98d8c818307ec08784690181016e02a81d900b5049e2ff865d0dfa02a4623805500b71a6c0fd8469021d012601a800b007200dc05a85ff00f6016c37e862b01520ff432a804900a9016e01a8039006e016c05acce516d625fa02dc035006e002c03d80b5021e07ec438805500ae03cc0398127108645dc02d802d005e34e2093c4230861016e211805a816b00dc01a803916d602ac20e80e904bd02ae20e84231d022dac74b4037814e00e4005815d02b200dc016802f016a240469c82e31a9600043fe90dd0156049c16191c28157002c05a8037005a00bc69c82e510e2354c00087fd117200d401c80ab1aa2130429840b5806a00e401b80ab006200cc05a8163000502d601a8039006e00cc0ac815f04a6030c23781a3037902ae018803302b2057c5b582e51bda11a4055403780be00e401a815902be02d401b816516d611a407180c30466094c1cd81310629059601b80b501c2033e11e82d7091a3a5a01bc0b5006a002c2ff865d0dfa00dc34d80bd0d3900de005862b006a1bf432e80b500be00e42ff807b06fe05641ba815f006e033c04087f912221b3c13080e1051a44dc15180c310d21124234816522b61caa0b2c3ed006a17fc32e862b019e0592151c05f006a02d404087fb2256029c1198253054603bc1f680a7001601ec16486fb11d50b2602f8035026205965c08e70819f007489f40378c561bf432e85e30bca00da05ac05f01021fdc3698055001601ec01a80a9016a03cc03a80730862120c88b86d300be056c7128dd70c52225c20a8133151d02d601a800b00aa02a402f80810fee1b4c05380390bfe1c0c5b580e9016a18bc02f80810fee445c41d839b0ff243544888655040a140c8a98c650f0a1de417584d10c8610e473a40b59c0a492c42940a9803600742ff865d0dfa18ac2f386cb0aaa0dd429f40a78072002c01a80b5059238dc05382e71c8e059402a80a9019d059601a800b05ce391c31586fd0cba00e405a855506ea07ec71981651c761b2c3bf87c685cf0b2420140a98c5a006c00e8e370bfe0db42aa83750a9a197437e80a90bce38ec09485bf0f021d6c2d883eb1975029e01680a71a8d033e02f80810fee121488b8d7100e6033a164c035001600e45b58e33016a0b24234805502ca38ec0548e47091a03a46b842c9806a00e405a800b16d638cc0608e3b02cb00cc02f844c81831c0c0b240b5883a108c44c40498f16094c1084039801a015402680b51c6610740068055009202d46ce804b1bca0134719802b006a002c2ff805f007238bc06082e71c8e09c63f581b7891a35c2060c2052282187a05ac00d00aa012c026802b001600d41bf8375018218bc0db80b504e20a4c0fb820500be0b24181831500720e6a18ac25f1d010c0e0068055009236dc2468d66859339942468d74807344c401c4271801a09960708054816b003402a804d19ca043c3818469188e02d42e641b780160304317800d00aa00d42ff865d0dfa09c2060c0c1001a015401a800b0bfe0b9c0068e250fd63802060c00d00aa0134005803503a601740db8ce5018209943f5924b05921fdc3698852859300ac04042658e06003402a85ff0cba0b22060c00d00aa01340db8ce503a6012c01a800b0bfe01ec132865d0dfa18ac30b80c0836f074c0068055006a002c2ff807b036e04bc13282e78cba1bf4164c62b04e3030432e8013002a00de1b6854d006e1b2a132c1d3005600343f5823d00ba074c04087f70da61214218412f801a0154025812e836f003402a804b009a01ec087812f8e0611a44de878b0421043e20e84231ce1030634d80c10d3900e62fe90f8801700e42148039001600d40fd8e79085e03bc74840398072002c01a815902be043c6fc82530096030c2348e9101c2112a087c05f04ca39e408780491b6217f402f803301020b243fc8e5d122205bc8c68eb90f123a8a087c2651cf217f4019815902be020409887f9046624448ec80c2810b1be47fb4039801600d4042865d021e00e401580330062058c09741a381c20d02097c07b006a05640af81bd0186094c13888ea807306dc0d1803500be02043fc8911025e112401c81bc825f017c04087f921aa244401a809d02b2)) (q (ReplayFast.packedGroup 6 0x2f76390878e86530ca41464bdb85760e0a5ebc25717ab012c5e9c605039d2f4615e827d8e6221aa13cc27d06c209e2442c88510fd2f3608990e6910b22141f24bcb872215c408981689743010c08f447d877e11f25cdc0531fcd0c7e099859b063e3c940bd4b9790be209a5cad0b105bd1cfe39f85e6912315dc1cc889104e12e0e12d82570096437a5c0c3f107da13ba5b6d1d7085d09161c4824489171b1c2454249871209225b4c2fd009e0bea5b2c63b0f692d8e2d083c702f51d261d487490b061eea270c3c709c1293e52b86ab149d2d560238476947734c43d58d289447284c3e88a5493f306b40d5828e93bb406c7e982411e552766305869c93af079414849d18ea21f0209fc5d50d3904e609f8139005126f61ce90cc93730a4c14689b78c66224a4d7c3a9202526b6851858b02b241843f5865d0ee926a62c387b90d021faa4cac7d1169913461e984d0931f0f54840498787a60cca4c2c21f11ed25fe2b9866b0f5d247e41583648c770bec305863a922b249c3e049078426086c03890c283af1c4412441d583ae075443e49018b56062a47cc5ab0286062a47bc6af0b8d23be329870e91d71c441214131904a20a43f0884f02612246410889091d30f3c1f548e78d821f12123c81d1096091a46cc4b105b7166c16d47eb8f42034c3ba85ad0c621faa468c68f180e0faa170c7a1074a0b8412b854d05da1eea208c411242a013412a48c78bb2177c36548c5802a009c090487390e61e3a3a3c3a50e8e1a543da48bd8d1e1c1a45cc3992129226625e875d0e6618fa44ac35507d5224648d87ae911b1f3452b487b90c6205a43bc06f029921ce3a687c090db01c444948698436084c038914c90b701c47ea45e987b217a2429c76501a513463b58143066907d62c284d083e707d40f980770a35211e1d487e490630e2c1c48b6c90231a3c151480b8c621dda404c1bb04b117a636486c70bd120163b2814f0f6d200e39e83e090031d040e082fe8ffb1a4412c41a38eea1af40d147ef8d1e41823f5d09b02511f9e04e816a8fcb1a343dc47e38ca61c1a3d6c1af0c2d1e7e11383d90d8a07642af863521551e762a28fee8ee71e9c11583828eb3194c0dd821284df0d8c137831c8eab057415b90968e5745f4388c84b1039046e03b81f6822f045c08d80288d3312c41644679a1161cd233bc37906d60dfc2e14657968204cc54b464386f20dac17d463f85721c7a31dc2fb05fa013c0e6461f949a293c2f345c98b92187c2f3462785721ccc882461f8fb62932262c7630989185e15b80288be31f6c60b45e9874a425c85182b90bcd17263ed8a4e8b8f1cd41e190868b8b1b1438644898ee612222afc28f0abe0a4a2e1d0a31ea60e0a2e0c3b9076a2ec22d8c0752281157e03a88928a7f04cc0bb425d84ba0c02170c3a505c114c60e382588a5b42341f2450f809a1042281c01f029904b6069812d0ee90b8612b82e10705134608e817289171b242f344898ede179a240c6c50e0d11f6099859b02f509761bc825c88d71d7c3b485e688d306ec10d4461844e095a229c6bf0d86179a126c5890499113e30e844e88a30e544734439884e10e216ec38f05b902fe30680be85cf1614173407b8bf601ea226c4952409112e21e847c886301748e6406380c643da217c39506910a8e1d482a284e30e64138442d80d6214a0b7c03d02dd100e1cb907687ff01a48bf412f8c1604ba055c60d01550ff60298fe087c3162c8dd4345841a0d121cdc05310d90dee1ec86c903ca42aa1a4c575246d0d062ba909f246d0c560f09156860f1d7c3b49234860716941ea87c685d715ec25285be817f10242c480be85cf04743a184f28307194c0c142e58d8a1dd216dc50f02f50b5e1e88872859310fc2b6854285471cf43da42718aee05aa12fc37306ce08f6348825a84531d3419041f18d321ee20ecc3d90d8a1f120dec59f0f8e1f0c1d986a7116205f20dbc76123f1068e1ed85ad0eea1f1c36091f8830702e41d581bb06b2427410d83790112022c17c8117045105961ed8ca482c70ed414b821f07ca0d94098c30704e904be025825303a1049e230846b0ac1043e0fe914081db181c17740c1806617bc46c40b580ba30d2055c0511ea102a603790e080f70b640dc403988ca1a6a005c07301b90016002800b00f602a4002c00500da114a002c005015600e41f980f1016900e601a80050072360473a810d090a3a3201cc0ab013e01c4044806f01e215542ad80050a2e0dd41bf828d083e00e46e7850117d102d605a8e75083e39c205ac419082e3a32055c09f01122aa201bc0bd0d3500160058037000a03bc01b800b00f7346c0058005090a01ea01bc09f006e03c405a837500e20dfc036828d0aaa157c037801b003a00d42a6837b0ab6186c0558d7d1ada35a421086f90906230486d8d8f0cba18c436a80eb1a6e060c6bc8609231644142f340ab806e03c405a837500e20dfc036828d00de015c0ad80ab006a106c2108e711c2a373c304911b03f6069464684e71aa220f46688da8816b0dd4038837f00da0a340ad8e371ae21084055c08905b500de01b800b1a4603c401b800b1a463a4404f806d089502a600580ef000901ee0708cfc807318ec71b4037806a17fc005836d0aaa0dd41bd8037007218bc41d8655188e1e1410382050efe0bec6878d2f1a12) (q (ReplayFast.packedGroup 6 0x237410481ff041a0ddc1be92191cbe387c03580e70e9a230404383331ba6210c44e8dcf09f6052c0c08d85090a03c474940e7841a07fc10488dd243206a475f8e2501ce18c442a8e2a81cf3adc24684831b0a039c7494e2b8f4e1e942f38e5f07020dbc1bb83eb07c601fc4e74855841a082446e92191c4a397c42a860b23a23aca712c20d1d7e07fc70f87a70f4609841348eb71c4318c436a4e1d8f4e1e940d483ed0c22179a70cc5131e7e3b1a70ac6450dae1b42708ce63021a3962704cea9021a3a3a44fce051ade227c6c54e058da632342468e269c0339ec6ffc41d1a4937ee2f785ed1d0d222631480631112029a6fcc23b222537de11d8f269be718346c04df186ae43326f7c5ef0836458a6f6c62b0c660852264c4c90bf21cb26f2c61d0c8137762c08def09ed05de1dc8387055a0f940bb8880922b16841e287350d7220ac48a432986f20ca26ebc4a90d221c2a4c2c0cd130917a63d185e8973f0ea42be9012907f0f3c3e34773874a425c3b986ce900f018c5cf8807107d37560358269230244941504dd180ba02026e7c6292279370e20c903c91f723ec0dc4db988323bca6dbc4191dc936d620e8fe89b63155c2a484ee99cf168c6734daf8af23d3c2774da996622b2c0528a7c9b4b2cec5a48529164936762c084ee9b1f02f412c4d8d879e0e741f54d899e261eac78b48af915e16ca6c3c39d1aba0faa6c1c3a30f6936062bc8533211d35f645c8d79a3ae05ea6bac68d17cd308e5f380d30d02308a6b8c3a30fc933e61ec87c491ef1a048a348ad819a22c2430c0cd11ed21461c8816880eb01d4456475986b21d6229fc3ad19f101ee1df853e807700ec03d437f86fe0014333836d04b5058e4288162861701ac18547f18ade21821e0c3c10fe114261e38508861b01ac1864341872a0d026b6cb0d0a522c4262bc3c118ad31060ae8c409a171dac28a4d099a123d847bc82691ecd34266858d09200535ae51e8a290a46289a51ec5270a5228f25e3c5930b2a163c5e3450f88de143a6b4c41b1de5359e20e90408c271d04309425d84ba102a309c1c70c2535966a88d619df6106c7884d2f9a5e13da6aec37106ce0bea080c101024135360d48d4c9ab3162c3dd41f5874e07d215bc4bb056d355625d81509aa70ae4849462384d2188a6a8c429083a41526a6c1ad04ad352e214841b1df5351e2b385651955350e89384769a7f199c0024d3d847608e479c4d398c02181417d46238c4614aa69bcb110a462c4a664cb3d0a462d125c3c56b0ace15945c3425d80a609723d6c5cf1991045e1d387ad05fa0bec0d481169a6716242394d278352349a697c81505fd34ae05b8028856f0adc7a34b8b8ad215ac2b38b8a971b15a42b585651719349e0d582109a47418c2148f069a371824204450f8c12143a476c03311d9344e2818b928edf0f543b789229a1f42fc0bd425d874a0134028825c996315a42b38cb08c2f428c30b83829a1709ac13390109a1309cc81a4d059e5e09047ec4b91876a0c725c7c2971541140e5c88297171d005e00b85029a032f2c67ed1d708f905de1e1815702ed1cfe398873e93530f6c4d44be78b062f9a123c0a50cde091c2174349814a19bc1a4423582aa044c11a8bca993b0fa47db432b82b60cac0c5484d87c23ff4830445f8c0e1a7a0e4c3fd2106072423b426d8b06117c3db4177a116218c27c817704da0c6a13bc6ad0b42055c15683c10f360a6463e821f1242209442687c1193a09da5fac2ad18f9195e32b8b048a170d4c0f0850b05ad133e30581d086570cac1c142bb803e0aec2674bf197ea2fc419f8bfa90030d6440049ad87b605643d183af13591c6e1ed8853052a0532195c32b0e3522161da888499f31a5467bc7390f6933d616982d11f3126a60ad87a3214626a238dc1030e360b025acc2ad063f0efc18f42c582aa055c5ac42438b0613ba0b6c155058a090c0b64cf382e6489c12a4cf18d4e27461e089d099df1dac0a44ced874630d61e48c3499d30ab45ca4cd1874625f2652c38705bd327618c817a98cb0aec6324c8b8eba1d9c7f84c8184c60c6a63fc82518fb087c1c787e098f70e4c3d74c6f8b96182c4834c698bae467a632c353062931663b585350f21204e1d688128a5b0cfc29645f18be22fea628c3530665221619f8884972b0e445ca8bca9893026422347eb87b61e8c0ad90a30fd642da614c76318511fae34187ea88c716042b0846309ed311e04e8254988b0ab409a4c43879e30425e6c391179642c45e6471d8e3a12fc1604923857a0cca190c3c112460c82112c795044a1e5a4fcc3d70bb6178436589f898831e9415f838293a316644e84c3f8cce1c843d74c3d87ea136a61dc819179507c61d681f0987306a40d582129447288c5284c3586a20faa4bec58312f930ae39087b4972b044c5ca4c298a6a4642612c68d0f65308e0db8c078b0e301a1b1c21306c60862610c21d03a60a3260bc3cb18230d6c1f54c0f87461eda603c693180b1ce43d94c038b0e1ee43db86810d263ec25f7c3c9069e0faa5f4c36906692f9e39d87b291f30314388c3d311f1090e16882c71eb6090a162c38f05890d2683c871106912f965f282d6921f0f243b2890e97cb0de418a4bdfa35a1e5a11ac817103613e442f8234858b205c40e84f910960b121b1c04523590b161b182c50485) (ReplayFast.packedGroup 6 0xbb43a584ed09ca367c2258e3c82c3387430e805d24020c1446e88e522ee076c72486311ca2461c6e381611ae612148fe8e39236e35220edc4311ae623948bb805d010200b40708d48810b0174048918103b6113c0428e9888df18443d387a105da06ec7638d6308de1a8a227c091016a098400083438f4645dc4728e1483b70244646805d2302076c472917723ea0d0c05a826101ee0e041b787a30da21bfc8db825b06b20e6a1a1cd8b01c6357a0edc05d23023874029809101ee082c18681db0c622dac761430d8dda113a0edce1d016a09843d18e150c6d04560198dd0812303dc1058e1f007a34941c0836f06b202446e981151bfe39ec029839b08463a4c0dfd1b716d6096a08ac359041600f469281151cf600cc46081bf1d7e1e0c752411580ba390470e839b046623041868ebe812303dc1a98359041600f469280911a4a39ec0198e1f1c823804314834303b6361408a806283b718a4019805d0f4601cc6e887f90fee2444369911703b6373c13084fb2342438475f8db3111e05bc75287891d750d0e70f805d1c822d7475b40919c3e01747208e1d073608cc048830d8c623adc07cc6e701f1024670f8e1d00a601741c0836f0c6e02446ab825b16d63a4c21191f5090a1fdc6c28161a22e373c27d851c8123387430a805307da06a412980ef00ba1e8c7498423090a36140398091005203f46d9802f01021fdc369870f22ea076a086c6dd01f103de01e82190c9606a430280f7021a00f43d387a51c3a179c0b0841d0f421e8c3298a2b145a1f345174161861a3a2c71a836f06ee1dfc1f5807f02c10c361868e1281ef03dc086803d03523494302864b1c3a1e9c3d285e7068634d4274877f00fd13a6688836f06ee0fac0b043439a1a0c361bb837d0e9a0c4419987a314161e8450386530f9a280a086c10d1caa387407b864b1cbd043601e8219007a345420e8e0f07020ddc3d181a90c0a38c408686490c560a3c7338269041331b43558c6a821b38c470787a707021e941bb85e7021a0a3c733826913a5043632987a3118d03de01e86390431039e69a841d1d15021e686841d1c2501fe03f8d21083a39da03fc419084e346201ec1ff041200f403f810d010e039c1be837706621e942a987a30ab2186c28b87690eee18c407b84250842386c71e8ead1c120d0c37185eb230903de2128e5a81cf03dc70e912701ee139c8c5842101ce0dbc1be82fd0c62186c1bb83eb061a237436984e91c62383c7338e25230113a61a18e0b1b362424714434380d617cc6e391811bb10c3687584fd0c7903de30d841b1b9a384c72a8e35197a1b4c46e877b1bf643aa043c10d00fe00f410481ff0aa6156430d851f010e03dc42a830d083637347098e55197a0c3c28685bd10820d0c29d889b1b4e1d5c27487131d0d0c3620d8e8a81ef154c2ac851f224e462c26084e701ee39bc7168ddf1b7a459c76a40f786de0df417e861b06ee0cc436f8e0f1b96368c73580f706191b7e30d86df1b82366c71483130a1a0b5463a46df86221b7c6ed8d950bda0b5438988ff112d1b7e65e88411136143418887a10686327c63a87570e4636ea27ec6df1c91043603f803d041207fc39684fd113a449c28884e7021913f61bb837d09fa0ccc0548087021a227607888558842106c739410d8c3601141c0836f06fa1844893840d2316130417e81d1017a096c333810d08423a840738e11113a385c6d68e9d06221c4c90082d511fd021e30d8769084a108470d8e3d1cb63abc704806b010e17ac376918489fb13f439647698836109473b472d884a10840788e8e89fb186c3d287a30836108427e8e1d0eee38d470983050ef6225c07390f089fb1da431885cb008a0e041b7837d01521dec17e81d10466039c27e8e351c72043484c825a89fb186c37b863d11c244ac15483e31c1e399c71280f881cf17ac2f68dfb1d3a0434763407f841a03c474980e5090a361201ec03d041a039c36981ff1c3e390488b87a300d618a421688971b9e46040318261060a01fc27d91a11d6d00f607391170da608240ff837706fa13f401e83310e5a35bc6e58d7710aa377a6bbc7a300d610b46e7918104c213ec8d08dd89adf18743d387a300ce43cc8c381db2302399c73782611c411cb60ff837d06ee082401e833101ce13f488b87a50f46370430d806907fe105471684fb0eee18c4396403d8c3607fc10480e709fa1b4c715803d191a01fc88b86d3230248041828c8d0aba1e942a9854b0f4615646b787770c62039486d4d6f89f6105203fc20900fe03946bb407f81ce1b4c04380e51b2100f671581ff0412039c27e911706ee0df420a84fb0e5a01fc199803c80ff1e9c1c083770f4618c403f86d48e5b38146b7403d83fe02a46cd82091c1e039c27e921911be451448891171c5a46c470d814b0e5a384c2f7803d080213040ca853a8e5b449c8c584c11c5217b438982d50e5935be0728d6e9c5707fc072806b00ca35ba712c06b1c1d22760358e1689fb1b4c7058e3109fa394442ac311112d13f636991170f4610b444b8dcf04c20c1427d91a11c9212340728d7281cf08240ff820d035223740738e411c1638c430e8f3f1c9a215472884fd0ef638f227ec61d1e7e39343d384fd1c6a19148d188c31c8a18c40868e490dc238e242ac61d1e7e393432085ef1c6a462c8ef8e3c81cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c0e58bd5002a00ac11980390bce20ec30a862b01d2021c03e805d80ba021203eccfb1a22201c67f406d800215742a5806c80af00042ae854b00fa015c036c475099611ca02bc06d005e00040278605039a02f402c807d00da00bc000804f17a6046430281cd04660e042ae81a90072195441d85d90c56021c074809b0052015c0428d2d01f23442042c41d1d0603e471a407d80da00bc00082e3244e3874438862d0f2100e6000855d0a9600e41fe84750e0611ea036c02f00b200042a5855900da2e6c482807e80db0dbc2a5837d0ab21d0c279878b05f900e61c0836f047900be01c80591c023494211802f1d25019621084291a3900e602c84210852106c01c8d1880b30164078808510aa01c4036801d0f4e1e940d480650c0a179c323807c810b03c402c800107fa20541c0806d00e20dbc48b807d86ee0e0414687a30da201f46bf80838906362a03ec7a30da212342428e9880d31c0c32a40659cf6105c749405980020114046403d84d22fb201ccd1d005f000405a83fc800f2c9c58e86731581000602c8007040207f4000860f0f2d000601e800100b2080400381fd007206a468a8d110f4e1e941b7837707d60f8c50690f50bcd001e01c8059040200f40008d250c3634440178d190bde1d4c0d487a50f4e001c01e805900020804692803900fa34740348d0700ca020c2f3802700ee03a40a68cff03c212341298d2c810718cc696848d0105019630d84fb082a0194041c0e919fd0206288809080d3001c01c8059040200f40008d250c3634440fe8d150f4e1e941b783770f4606a403483ff082a34d427d86350eee179c1f581e107c6094c51089cf0d7234b2003c059040200f40008d25005e34642f780390c3634440fe8d150f4a0dbc1bb87a10f46172c305860f038607046948d311c321bb446f891102de340c040841509f6001c68383ff1a6a1ddc1f581e107c628ec12987071981001e488816f1a06451404880fd1a6a049438984c10e520fec2008669000e47b2040c61b00d2433c68384c1229d01f602c803d0002120c69686330f4e1e8c24286d5051233fa017c059007a00043d387a507da184489b8d2d005e120c68e402f80b207f41b7837d005d00e602c8201007a000469281fd06de0df420d8421084a346468e8d21005f00e4893400180b207f4100803d06de0df4000802f084e108c70091271d4a3a4c01cc4e509ce0bf408a402fa242000402c8201005e387431a8ebf0f4e1e941f68611226e3adc0f481e50c2a0c9c24683ff09f636142208dd2805f016410080011c8207f472f805f1cf600cc03e87fb225600bc75b848d1b0a120c0748e92805f1e9c3d186330daa1334365400180b21e9c3d2861b085200041f68611226e198c3d387a12346191436b802f010243ec74c80391d8502063d387a11c8a00e471c402f8df21b847244001818210a430d9121064e13ec0408e870c1e016471a84290c36017c0428dcd01223a2c4478e770002353c07b88e522ee020c0178da705ee062207bc7a70f42144c3228e7f0dae076a000c4290f4a1e8c016800118a645dc73f88e50c8a43ec36b8e83118e0bba048c7a50f4618d41978776810b14041ff8e770ef63a2a040c429236501660428091007a343402c80c11c25016670e803d010a343407b8e0b012210a402c8e1b0102385c37c84831c4e18c47168f55111d020604280f70122382c01e8d0d00b2386c2148e1d010200b40178d451b36119c0558e290bda232c46e9117111e38b431880e9113d020604280f70122382c01e8d0d00b2386c214805f1c3a10e40408e2d22ee18c447290fb1c4d016630881611c2e426432d8d4500b2388a0b0c7891c5217b421487ff21c5021604880f7007a02141ac81bf1a32058421081151a390586042803d0122058446e86d31a2201ac8c08d2d085a098412986311a6a461c6838c8d19fe225c1829117101a373a0dfc085007a03dc688809102c223743698c8d19fe01ac8c08d2d085a098412986311a6a461c6838073222e237c48885ef083646c41858d2101fa1e2468181bf1a61094e3d387a30da906fe20d816e82c3021401e81611a32184468880910c3a1e9c3d081bf2346191469486d70df21a6c2328d1c837f021401e81611a3203dc68880910c3a06fc31e85eb0bda34a4698865b0f12347421b8d20837f1be43768d1d0cb634a20b0cdef0121021604880f7010a20f4369891111ba06fc129878902c1094e04881bf1bf6024404286d311ba10a48b141db84a627620dfc0910852021436988dd108645dc07b81bf03b6454472641db81ee0244042884322ee1b4c46e8429037e01748fa830d012203dc8b186450bda1be423781151d3906fe46b81da82c31e943d082ed0c1e1d2c26081bf02c238d20dfc5ef086a46ba0b0ce77087a235a042c0910852021208ac39b016b014c1c0836f037d021604880f7010a0d0c08a8161016a235a0b0c03302c104560488085086223948bb8115016b01740488085068623948bb88dd222e4604646861d24020c1405a82611af6112c8c38dcd00e6373c27d90e1010200bc6d3444b9d061e9c3d18e211d1510c66fd8de48687187402e8e350bde37d432041618bde1e943d082ed0c1e1d2c2608401215e3792042c09101ee082c04281611c3a02d413091511c9a076c3be83430c6d076e30887a50f42) (ReplayFast.packedGroup 6 0x176405a818900d200e40b88ce501f201fc00e8015039e07340fc82a3074a10741f6900920b209a44d1899d13121f746f88992816b0fb401e81190ca602d20dfc171007a0fb46da418982e200f41f6841d204502d60ed80b502c325b43e9896282a327d44bc811310a102d62ec80f70bbe0ba44a380b502c2009c00e830503260544129895b026624d20b0c3ed037e076c01e8ce501ee03e403f89630fbe1f640e58161143a02d417681e505ee16b40c4909a85ef009c00e8151130204cc12942ed8bbe17642e880150eca13ac0a784ad0d9e26bc0f881e103a20842174c76509d61b3c074850a837f076c1ad81bf039628643eb8a5e83971f7c0e541e593ee1f7c50141bf87da00f408c835b0f0e1e040ed80d303ca0f840df425382e200f41f6841d1f81079607c81a083b703e44af4171884e00f208cc4271aa1026e134806b0a5500f60f287a9007a1b5c07b85d1002a0fb408c8efb01361c0c380865305463c4c7788f15039e17d432c8ee9007e08ec33a88f10fda37e208cc1e503b60fb401e80f701f2174400a83f102e2094c381865302320a8c0e787870ef236dc6dc85150a8a42dc84483ad08323bfc776823b179d094e1f6823d8832109477e411981f207940ed8171007a03dc1f683f10e06194c15187b31b06151428a81190f0236e45f885291331076e39d81da83cb03e40f2823d14ae02d42098a44847b03e40f28a5307da00f407b823d0832109477e87030e023bfc78087ab0f7e3c0c3bc8f04847b03e40f28a53007a03dc04d87030e02362478a87790f7e3c620f2c1e5047a094c144c7cf134d094e12983cf016a0a24171c52712b50a2601e80f701361c0c3808d890ef21f12129c7cf0fba288405a8413142108f64d181e5807a08f42938653037e1e540f2896884870e7c86641e58ca61f743e781e5043607f44b6423d807a194c04d416f86aa363207bc0f702dd07f62e8801501ce310c1ce81d083cb28843b18a10837f0d6c4b487dd1295026e1f68d60807b03e41f6803d037e352c7888779013608f40f281fd14b61f7450c83cf052a104c52341fd882607f20f2c41303c908f62ef85d90ba2178c0e1861f111a294a0e1c1c30fa61f3c52d41c394be1f64531409b837e05bc07c83ed0ba217646a58f110caa00f43c38ef50e761cf404d84ad0ba2009c00a81f103a23ba40928edf05a227bc3e987df13ea070c4f1409b807a17440df83ed1a963c4439e873b0f0e3bd404d80f9004e005451f89eb07ea28c40f881d11dd20b440928ede83fb1f4c3ec8a63016a29220f2c5df0bb217442f183f10c3e291452985150f9a16a452b41db87da0fc412141cb8fa6288201ec413007906262c384ac807b03e41f685d90ba206fc6a58f110caa00f45228a4703121f7c3ec8a111492070e1d18c428313292c52385df0bb2062201ec5d9037e3c5c04d80f90bbe0fc40e18f190a2a16a43658f15149e1c4c31285f9007a1f4c49586a9183d070e07c81bf02de12b42e885d90bbe178c3b181c30c3e295c0c4c6cb0311070e0e58a5f0fae1f3c0b081c314b5072e3ef87d30fb2058453181c38746161c3db41bf8832026e1f6809b1dd905c651e8a450a4a28fa04dc1bf07da3bec2128efd01f2026c3bc8f0509fe05c45228a3d148e33443ec8a4882e30fb478285df0bb20fc428a85a90d963c04373803c81370fb477d80f9013614a44af409b92ae06fc2e885d907da3bec2128efd0caa03dc2ef8027002a0fc4668809b09ea13bc34d81711dfe03bc08f8ed7101208fc49e41bf87da3bb42e885d91df603dc07c85df0bc606fc30f8a150fb60a7452989c103e212b20dfc3ed1df6149c0b087df12c5058650c8a110fa6288405ac5a9016903e61f6807f02c203dc20c84271a2e03e20b0c3ed00fe05840b780f987de0fc407c41898d563c520b7c3ed02de3bec20b8f0682df108c1f6841d209105861f68ce51a3d04661f88d0a822b15ec90840f98b7616dc2b040f7884e0fb420c841f1df1039e1cf8c4281830e746f840b587e20a9a04dc5811701025e2dc80918f46169484d40878b4a0baa042cf37000608e481540838cba197c149407d8b96175434f40758bf600fc47d84c880db098413582691ede01d4804405d80e24772015c4850105000601580010f421e8c6058c0d0f9e1f441744059983630045fd87cf17fd015e0279164807b1efc52f402f8d5e1ae4669402b8002016401786050056205403f877f01ce017401c8057007a34b403e8d2900da1e14698407d8f4e1e84381869a80db1efc036403d80b200ac40a802f00fe017402b80010c0a00e43bf80e70f4e1e8420e8e830f7e00f4743807d0d3639fc036c6db00d901f636b870300da39fa01ec05900562054017807f00ba000430280390efe039c1b783770f120fac01e406d8f421e8c3d5864719d5017602e8423083a39ca02ecd1d082e346202bc0590056205403f802f000218143c5878503521e943d385e70efe039c1b783770f4200e403483eb007a344468a8a3b07c6287201ec7a3083a3a0c71a8e550f7e0f8c60040398c56025a015c02f0002181402c8057224e01fc3bf85530ab201b42de853b0a3e0e041bb802b009e46d40e680390466195441d862b010e0a3c02e8d2d1a221b9c01e402b805e016402b912700fe01b41b7878b000218143c284490f4e1e941be81a905fa)) (q (ReplayFast.packedGroup 6 0x83601e895f014e16d42dc8035003a005401187a11e3e426c0618054812f00d401e895f0b4a12ac053809706ea00143e386670efe1c3a01ec035004e0b8c01a803d041a164c24d87d7129611c41d1819919a2231426484ad06ae0a82264c521014d12b62d988cf1032255c4988bcb128511c6218819908e1126e01e843c87430d5c39e8d8686db162c39d8289824a05ca106c035004e25b20dfd045083640f20a8c3ed093e40b420d9020821f0e7410640b5934e1f3c4d1403d806a12a401e80350232268c01a8027051200f60878035004e046401e80b50bbe17641f783ed0ca60d6c0df803103fa148407584750ac6160436a8591219a16cc1ce88cf12d220643e78151148506fe51687cf145d043e01a8027023200f405a85df0bb20fbc1f681bf0b1211d408786d485c725a43e7896c821f0e8460b80eb03fa265a01ec03d14c61f74510403d8fae00f205ac035004e02d43e78499145d02d62488119093228b201ac8c708c200d424888c7016a15ec08a8d3f012102d601a8963093600d44b18497144900d6171810f118e029c00a83ef07da008c26480b506da00d406184a70e9d0db62be84ed06da42da171c0a7118e043c2ef85d10d3a11ec1f882e30b4a257a23dc5df0ba212b434f40358f4616942dc85df0ba21a741f783ed213611ec01a807f80fe296c4e4866f147113de0cf895e821f231c230810f118e029c2de85b9012238dc378800489db15f4048410f918e118446380a70bbe176436785bd044e0f6427680e1051a169400e809706da001471b8667033e095c3e38a19021e0f8c72b44ed8b4a1e8c00e80550b72426a0b3c109013a059a1a4c395069113a61d183ea899b19bc22844cb87e228ba264c95f07e2231a256c5870d3911864af83f187e2009c4b187df1295100640181a087e30f3c1f883eb0746009c4b487d912c50fc61ad893886ef22bc5e54347877e0c3609988d885c71e8c84d837506da1f1c3bd87b683fb0fb40e5d1f3083610a477c41bf87de0fb438086fd1a65009e0fe81cb068e009c186803105c60ddc4ba838b037d0c3601383470959009e0e5830d004e00541f683f10b061cec20041bf9ad610c45148a27144a163c24a85b3119e20640b58bcb037e20444f242e380621f7451641cb868e072c1d7830c83970b8c0e5830c85c70b8c0fe430d83fa1f744b442e3861a254c2c685450ace125423085b305c61f74516897d1ad511860138015119e228c3ee8969100625f483081250cce05cc04e844c85db0f6417641fd929607f40788461127113061ed829483fb252c0c98027003a0f3c14a8149089e24e42ec865303fa0d6c38686c5120d12b62d7853a88e315a42b38a1d06ee283a237c4650e69119e50884131419119685f85b288c30d6c32981fd0435113e1ea83510eca2fa461a444b8b0213da224c39d08830f3c21b443d892a12645124439873a10de1ab83ea886b1cd421f80cd092a22c2218c56b0ace25da216cdc5123d10563469060880322ec08f84f687ff0eb434787b487f70eb4492437d92fa04921bbc4a90233161c08c4355979622dc26a4347852a0f6c1a341db83b6359c77b4347804e00741f887450b521d8c0a3851e86870a5c193c21f019a171a186c3ef07da162425480bb08e90c2e24b903a860b02ec0fa42f78d1e4222176c6c505250ba63478460854307941b883ea853f0f3c14a42538b1202ec0b942218b1603bc107c3af02e508361a58fac83f3161c4d741e58e7a0ea417e41db885235a20e5c7a102b2162c84d41bf92ea289405289b482f303140bc41898e9a146a0c3c67308a105c641082c882330fbc1f6917281f308340e740f78aaa061c2df40b582b215fc04840a78062253a047c57d193501fe03f8a350ce6271203fc66b0cda26ea036c5a30a2d00f63e78a1c80730f2c88f403181ee00e4018841900fd00c601c8419007200c41f6841f016a081c803862900720fb420f8031016a40841039007041a01b41f6803d006203940758f6d1e6a099c0318239224a0a7a01ec0f70072106401c8031016a01fc1f6820f007a0f8c20f902080ff0fb4212841f209500f61f6841f1b8500e61f680f7007a02d432983ed006202d407b803d040e00e4804806b2092083c08c820d00da01fc04786fb1432029c3bc920920b9029e1f6905b1b0e0b4c4f7408f87da00c405a80f7007a083c08c83e300fd00e61f680f7016a00c401e820f02320834036807f082e03e4832803907c6081c805803f011e029c14c842d107a210486a90dd22a641a43bc906b06220d1a053c88902e1023e314806b0bbe176450c8189014e37544e2882f20ce039c369808f0d9906262ef85d1046608e434f869d1e6e11c41d18ced0f6e280c3bc831120d500e620b80f701f2419401880b507da00f4103900b0c5201ac107811900fe1b5c37e8221007103e607b8031016a0fb401e8207082e402c106806d00fe03e40b8c0e51ee5046681f8417208503e611d888881ef03c401840b5802a0074046803080ff40ac20b902280db0fb4471800280d308e479d403d807a412420d9062807b108420b90548073419c20b9058806317642e883ed01f203dc01e811902e202d432a803900d21b5c0c4807f037e00c44ce841d20ae41642fb823b0c4219640369113105e20cc479912b0d761f5c150407f81ee0fb401e81190ba2) (q (ReplayFast.packedGroup 6 0xb5416889371f9e17c47e841dd8bd606ac0d481dd1f560b444a041dd83520cc416a82d1126e3ebc2f881dc866317ac4a042d9802600940ac85eb023e24dc1ba8941004a006c0ad8331028e06ac0d485ef1c1a37a46e48da106320b647368e690be31de461c45ef835606a42f782d11b7e0c3c6f045ef9b320c3c6c94375928a0cc61ba815b0356006c01281af066117ae0098025035e06a417d82f90e8604822f4c1af035242444ef45e782b21e841d790a28bc716948a545df8fae1f445284331866233bc19945d992c219b44b345d186ce0cc22e3c7610eb6073c5f345c3867e2d622ddc67b0b7643242a28551216e0dac33245bb86ce0dcc85b85490cc913ae18384ea8b730cfc67445b5892e24a2132c6c50f95057e0ae815f00520994918457f8b5e12749118b308ac70a4c171828c8abb084c4c1455583fe21b22a9c7990ade21d22a6c679102d152e11788f68a5f1d843648cf88a5715b41fa845c85b71d3416d451d8ee21db408c45178a4612c42d9921309a900ae113802a8a27089c85e802b851a4284015825488bf162c83083e10916117a04bc57d0b4616fc5f3873b1b02025c0288b6a8a2319e462e44fd8b4a15f43e3848921910d56456873484a315c40898354849f093c128838289ef2cf458887d1167d13b62d286d089970c4c187900489933ef41888fb2895b1edc2a2854d0f8e428c0db449b893612b45fe87d917fd12b63ef87dd1839126e2f88c18891b1cf45b2448b875a204c29f90b70d060462244c631216e197409443038eca0c0a23dc97d17ce0da41b391050f8a1b040e744718ca61c32235c5a30a5d119e2ca8d0f0b65005600a885888c300546114117802a045a229c0150c2d09b600a826c887b005439f4139802a04e2218c0151915103e00a8c0287e3005424543ef802a17a21f6c0150b850d1600a8676834700540d14307802a12220dbc015036d0bbe00a830685c7005417740ed802a03b20c1c01503050a8600a8ff0841b00542294209802a11aa103c015245907f600a9232839f005490141c3802a48d20d3c01523ed02be00a80ae82c300547664151802a44da094c0150251046600a85e68053005401441158b521d8c3e140f9808a03e2086c047081502ce0598e6e81bf000406f8deb1c060b546cb40dfa23a0b4c16c8da2815b00040568de71a92090472240b58c5e081c43640b38002381c1688dbc816331f4441406580ca3a4c2118d24815b000405880ad1bf902c611d82391ab502b611f8d40814f08ec086402f805e082204bc4b70a6613ba048c015016234aa03fc015016602b201acd37162900ae00a860b05dd009e008916c803b035c1eb90bc802b00744af807f004e00543eb896c803b01fc01a85df0ba20fbc1f680a70b7216f42da801d21361e8401580e10e160a8423a86a2805700d4015401d814e16f400e8265012d01fe01a807f016a029c2dc85b5081e024205ac46100ff00544b687d512c5005600a894a80d70f5c4c540318b4a1f0a011c3d521910056035807f0046067c4af80270ba2005401881cf102202d2018c023073e00c40cf895f004e234405a4031932e00d4011819f12be009c018878b117a02d204dc0b904a901fe00e85d900460e7c61a807f218600d41ad86530e1a03c410c407f80460e7c61a80350bb20f2c1138c170abd008e03f819f12be008c035859107be12a42388491099216cc4678819127a10bc4a9407f833224c2035c19f12be0fc40cf816112bd00fe1d18c1080670f3c3e240238066008c515819f12be1f4c2654023804600cc0cf895f07e200fc2c381c2807f008c019806b007e00c42ef85d107de0fb4239869d0746275201fc03f03f901ae011803301d60fbc1f6847508f611da01fc19f0932257a019c023033e257c01a8d71004e1c3432980b48047067c4af843d006a17642e8809b022a008c385865480470d6c1f6807f022a41340198003007e17f404d806b040e3c2c817841d00be20d40118f3880d701fc08a83ed209a00cc00185fd006a41d4806806b023240bc8c0883d21aa43f479c80df091a3dd208cc211006700d403f811520ea18841f6904d013608041a2902f201a3c2c134841d0066236a08ac09b0bbe174434f8653033e257c04d85df0ba21a7c3518199022a00c42908431002a07343c28cd10f16361c2c884ac822b194c4cb409b8bbe174404d81150d3d026e03f803507da41d4826906d083604540d3902e80ff119c1068667006a01fc37686d880ff126c23380350cce01fc38282e303fa08340cf895f07be174400a83ed146a054408c800303a207fc3a4861b14820fd4827809b200d126e23380350cce1c1410685d1002a073400181190db2267a03fc467022a01fa233c667006a1c2c333807f1b061e14053420d8cce00d4382803520de0fb4825820d20590b8e4da8a250cde28aa106c07f0cce174400a86dd146a28ac4e283f504762904001874903a1046611d86ed1389033e1208239205d008e07080150046033c0794115806a1c32067c199018500ae0158e99091a35fa04bc035019d00f605e8474806b00f44af819b041a00d404b803d12be129408a81190af6199c002809112d225b43e8894a812f025c106c03d09ed025e04b803d12be029c29b8466812f025c106896d0fa225a2150c0a70b72038400e805521360dbc1c0800104a9) (ReplayFast.packedGroup 6 0x3f6a055cc391a4e194c04f80e501e203ac024893b0ba6004c0559207015a40bc2428f68815b2f9c0af40ab9872194c69381af035211dc05581530bb20a8c07b83e1049a068442984d101ea0b4c0cb40aba0723f6c813902f206610ac07d409f81ca03c407580490bc2174c0d58013035a06a43c287790156027c2f5873d0e860bd41b3869d240e0a3423b819d015a24ec2ec8f951fb6409c817903308563fca056c1a92032277480a9017085626ca04fc01b00aa01242f085db035606bc0d481770342034c4fc819d0d9a027c3d080ad06ce1ec419980b3049a27740a38ace849b0c4c4a241478f7e407a059c0250026047c0d4901d086e0a92056c5e10bb627e436680250026047c0d681af03520e0c1e980b313be272c5008a090d5a10da04fc5e113f201240ce85d30d3a0ec404f801b00aa06b40d781a913ba02b4189838307a62512055c0e501e203ac02481ab035a006c01281af033606340558367051a0ccc0ce814706322512055c3e9048202ac04f4241802600941b640ab809217842e985e50e961a742c2824d02e602ac12043e9809217842e981af03520be439e919b0d3a093404f82418482284c50d83e78fb2285a120c5d9048229643ee8a4c84830a74813902f20661f7c3ed842b199d06760ce89ab139a0a744ed419d833a26c414d89c2833b0a5c14c8a16809309041ab819d00920d9c1e485b686330f9c18c84c91f6d0c6618c84cb1ffd0f9e80f84cb1f790676024824107920f3c50482c306ce0d5c2f48a050f9e27fc0ce85ea84830f9c02483cf134a05dc1f383e904810f9e1208049079e05dc1f385d114aa1f6452e45d182ee17842ed85d30bca1f3c3e6861e87cf0d6c188424180920f34499824100920f3c1e48a0906ce0f9c2dbc199016515767ae8f6b06323d12120c04904820f2c49f42418aba20643cd815700920f241d985b70482271c5fa89f0848333440cc879b02ae01241d9893b04822fd44f34241848225022dbca0513be33444fd8bcb033225ca2aec8250e6910de7ee8f9705a240721b7c6b9019a05fa09ac13517ed09061568157071e1e6c10f84f9102e2f2c497404980920dbc1ad824102ee1e843d189a1134a0fa63e7899a86df01241b783ea848301241b78436813f271c4df87d91385012600981ad003606bc01080490746179c1c1800500aa199c3dc80c28093090402481ad003606bc1f4809e848301242db82410aba270c4e3839d02ee1f644df455d8aba194c2e8455d835606a42ae45d98bb229643378a368bb319cc3368a328ba3004c00d808c8b6f06b400d81af013f027c1c142418ba224dc0afcc390ca617620a9c153048208fc7ef41539e5208ec79840498b6e004c0d6801b035e0e0c1f5805502be02740a9815902b6004c00d835b06a20d5c4bd896f1342260c0248991131a0e543cc8271043e0f0c62245d1800a174485145ef81ae0a3211ccfe5203608e479945d1926e0e741f489671872194c0bb895d0fb225822dbc1ab035224dc1f4821089b306ac00d8025035e05244c3814c832f27840cb89f287bb286c50b87cd143d07763a8831e82fb1f443ed8a5c82ef066c0cf81dd033e05f44aa8967129215e429c81770b4a16fc25587db12c105de0bb894886eb12ac2df43318af214e42df41dd82fa25044b3892f12921c9c2dc87d1128a0c0c4b5417d8ba606ac009801b004a06bc2be80f70a4214e429b8125240e05f44a6894112b212c40cd85bd032a24bc0a489330226094468081dd0e42251404687b706a617420eec1dd083a108c7ce41dd9db6105c76e417d81ee14e44aa40f7833625040098025023e0cc41ba892f12aa05f42be801b01ee15c4089819f1796252440b881b0772422c45a81dd0b7e16342d1817b0a0225620eec57d0f42178401085b703ba129c390844712a225342b083f5095e13620bec571022615f40cf8bcb1292205c40d83b9211622d41ee85bf1f421634242817c87bb0774253872112a230f44a643758afa1cec27981dd1e9d0cc60ca89328623194c61c42d98afa0bac252868d1fdd0a9619e89df01660e8c1894263887e464a0eec57d0bc2174c3d98fa90956129c34f41978faa27b2059c5eb0166250206fc7e1054902ce16c80df129202cc85187a30f4205de4b587d112cd02ce06f8949076a24bc1c88155055a02cc01280130bd6047c0d5801b032e25ac1ed83d9028e24cc49f81dd12aa25f44b3879904c22564099847d02ee20943f082631f6909862d48c2883bb06ac0898d011f1a3e044ac83190ec63e6a0cbc0df129224bc15680b3032e24fc1eb87d112ce25f44aa8b950e423dec0d041978f7a037c13083dd01be25243eb819512b9037e49780b3004a004c2f5811f03560fac1e583cf127e25ac06f896719a225540898f8d126e349c7c980e504ce3d0206fc7cf033e2572059c025002617ac08f82d9003607740a38313079a428c1ba819701be0cc449b83110be202ca0cbc7a10f46065c18943758f421e8c18980250026047c1ba819793e627c40cb87cf13d10dd60d58d9b062236f406f85f1126d0c4e4a0833f129107762f581dd12820094009811f035606a449b83131efe3df418882d31f0a17c47c14313926e06ac0d4830f06263e1c7c882d30be23e3a198c1ab035a06bc0d4833f05a225246f183cd070507762f581ab0352077418783131282)))) (q (q (ReplayFast.packedGroup 6 0x1cf433382fb0beb06c412545f38b2617c624a85eb887e1cd406686b9116117a608180770299179e31891e505450af6103878f0c9a2f44033414f8eca263c2a782bd029e1a9436086bd0252301403342bd857a309a2f2c7a1135e0a8c1d4873d0a8e1514343867b095a06b41b8871f0f861b0409443f197ce14d41f886870cf617863b3875d00cd04e6116813886970d2c4de45df80fa47922edc4a90f39176635e85ba8b571a543dd427b8d5e0f0c13d450f813a132e084801282e70eac05c817282c316ac0b0818a817f0ebc08a81cf02a619741394051875e014405f850f00250146028919b1f96132a2e9c0ef0e19143e28784ca8ba31b0408a45c9808e3f2a26bc8b309ad171e25385be8b6f110c03345838e161cbc0d3453d809a235228ec5790b7e153c39d8be71b5e22fc27945138e9a0c7a136c3d904d9136e2be85be89af135c29e84da89fb0ea439e880481bf0eec3cd821f0712037a06dc53701b50db621f836c89d7089c0d387e31705134e11382ed03b203843b0875b0352096a245c1bb10d112261e8913488d71a0403340cf9a7a033a230c6912165117e347870a887b1e043e3443781ae0a42218caeb14e6044c58f440f83fe11aa004c0090b05036600480d887e30024289424f8012093a0f6c00903d90f9e004843685d300241744311801213aa183c0090a390bbe00484888543002424542738012117a136c00909f901fe004807e81230024048401580120052106c00908c10826004826c840f002421e4139801204e20fec0090861073e004840e838700241f841a38012068a0dbc009060d06b600481b68357002417741a980120a820d3c009041905de004820882c300241034153801207f2094c009039d046600481c2815f00240d340ad801202ba055c00902c1027e00488c281370024094406780120462014c0090051016e03391bc80930da43d8871e806f12c4269402595f62af414b8ad280371ae41934009806e24dc00481ad0352009402d8255075a006c18880ac803724dc0d6800900b6012401281a904aa0eb401b81ab01360854072801b013d026e49b865304e5016e0128049006e24dc0d581a901d6038410a8653003602aa024c937001206b40d4809a806f054c0bb8937001200dc0d58758806f05dc49b8009074a00da012c937035606a4012835b00b500960d681a9241a012200dc01b004a0f9c0d04241870e0902055c5e10bb6174c2f280ab142629543ea861e815b17842ed85d30bca02b450985c914a11666052872b085d16162d1853705d50f9e38d8164815b02b43ee83e6815b286c3ef8a58813f288c04f80ad143d160e1d1840e86eb1c3432e870e81b7168c1ba40d981b60364014813918c915c632980458432011410945338ae2044c26a45138b061cec5f386870cf61edc3c683690c8e21ac08c45098ae6136621f854289970ebc6ac44c98c0217fc3d9447b802200340a6446b808a440221bc15d015e0dfa215c7d70f9e2c621f4cb9b08ed07b61e88227051a07b43d083ad07d202bc0ae8bda87d30eb43d083d1044e0dfc8778512849f171c39d847a819f033c79640018002093a11ec42704790ca61b8832887bb0a644c240fb8af203ea17ac53308d509961ec826480bb080c02e423586e60bd207cc60501f107561ca823482db0e540b641a5834a0752098c3bd0261058e44381628577057415d43d3875633ca1e0c59907810db60ab850884bb346c12e4361870e22121a2c5ff18dd09be1de826e86330eb43f5431386a2243a17ac38106890ba62d4851d0f8d0a9605e87fc81370eac04d40378bc2174c0d681a904aa00dc6a64273854a0ba450d87d904e6284a174c7db0fbe0d640bb8a50854b17842ed85d30bca296450b87dd0c3e09ce1ac8176849b148c46c4241877214b423e420f8e9a170a0d7c7210b71067619f82ad1949065e1d682e882fb0cfc1a040ab8156287c3e98a1682bf0d841a04153973e05da07ac38b0aea05a2059c4b104a10086623816a801306ac0d48009016600840cd83590f0e0854075815312ba03d4024894882a70ebc1204147852e0f92010c04901661c84004835906a6008439d89491282251449785b912a90086004804912920d640bb83b10342257404f815b004104862c38c24822f0a5c1a040fb8b4614cc2df40f784e609ac80040b380922524024800906b205dc05981a107c2257407ac7dd12cd02ce004835902ee02cc4ae87d712d502ce0d5801b004a06a438d80d302ca1e040728214815b1f3c50d40ab8fbe1f5c52e409f8fba1f5c53040218f460f6c85140138b16083a004cc390ca6349c02481ab035a06a4072809f0012067414683d71aba0f640bb81a107c20f742ef817d14c1002661c8d270ca6027c07580e501e217842e981ab035a002480b8f63090e4074009869d0d3e161c3db8367051a0bca009c1a92036277437789c2801330e46938653013e039407880490bc2174c0d58013004a06bc0d480090d3a1a7c1f085870f6e26bc1b3824d023e31443b2876b01ea33d40cb40099872349c329809f01e203ac02481ab0026006c01281a9004202ac3bf893b015a093408b82ff05460484438853508ee13642ec83191f76002428689fc815b30e43bf86530356004c01281af0352314419b836707a635741ea84d90f6a05dc62c81a1024a094c0cb85d919ea) (ReplayFast.packedGroup 6 0x64c24a85930bd62a622f8c325033217c23f1cabb158a221c56045f1864a17c42c9819319da0bdc28b84950fc617ac53247e382aa0f143cd87e3043e10bc1ca8817211613e443682ad0bd62a2a3f1c5eb1509145e39e889905460d5c42a81290ca61d9c3c742f787460ffc347881105ee0dcc5c1825b01de23ba17bc3ff05ee15142a383a307d6145c3c485148be31f8c2f84887893e0dda2f8c5930f7a17c434f4885878a1e6c5fa4871971633445c34839833229d2298c68b0a6109a6077870e81ef20e407b8f6504d23d7a436c7351511217e04580f290b319ac3378acc90ab0e8c39e82a3102210e41ab83710c75210e5948529167d21062d78da4907b2ca41fa8b3e90772b9439a8a9c907340c480782671eed1f8e0c983248c8b29dc59d83491589145e1d686448a131e6428443238b1e145a0f9c32303e51bce24a87e28dbb1bcc36e47018d161c0233cc5d50cf120d63958cba8e7f0e1c39f46ad875a1ab2275c81109d520ce11382d682c70e240b145178aca145a04bc539012d09ce0a98272905f0edc1dd83b91749208e1db83b91745201e1da8b06864b201c19284991639201e24a83248fff0ea405787b68d57127424a8cae8be7125458743258be61aac3ee8ae30d561f5c2f98ae50d561f7c2f983250b5e1ffc57046ab95aa17ce19285f30fae1f743558b530d561f74403480d809e0d643c748078b522a6c4038b328d571f7c3eb880d153a1f5c3ef8b5107e22cfc35588130a522ca2409c59508dd2036406829506ce25f43b185a9102617442f28153104606f459548238e6a06f44128a7518762bb2409c7630b5206f4598480d8b5e1ffc54c45f3864a2c3c54685f308562c6c2d488078ec606f22f9ca8d161e201c2f98b1a900f2a347a183e120c2181c403850f162d201e2d485d9060e06f21fcc0b903e90fde1fc83f710f920163f781a08fff17440a981a080eb01d42d947eb8ace15945954711852e2b2a192c3250fba1f5c3f5832509821f5c57283250fae130459a8325098206343ef87d70ffa159c1db8a81159e2d44228821f052e02941f8866706822cfc1518af9024612fc089816d0e2203a46d547fd8fbe1f5c2c8867515022d4459f88110ff72be41bb8b288ff32ae42178a6a8fef329c3e78ca885d308ac1744325831a0c94260851b88562c6a192ca71161e2b542608b1b0f361f4c35c8b17064a0fc458843258b221fdc55f842f0a36205c57d88ab064a1c423fbc81115d20ddc58647ed8fae1f743f5c4c116a5146e1de821f026a2ba415188990e7a1a1c33d81290bc2191c3c78359154d04d61ca8155055a04d2192c0c50fc5013e44c874100cd012e837841b209d00be3689031204240b420d802e80870744027804b00250106020804286470c94191851a8fc71644494464f8c9e019a366c65d0c561bf436647cb8c0e0c023ddc3bf08cd1ec629084668513146c28a916f096e0a223c8c54523491d263a48ab28c8b1d7432246ed97ae096a219d02b204210cc77746458ece1df432246e38bc2081c3c846458c8a1ed22adc227073e3b2485945598ab6156236cc6d90dba41b437190748dbb1b74376906e82bb057441c47ab91920962321c1bb0c8642723c0c5690ace2cca3b8c70d06ea1b523b6cb090f9e2c2a3b4cae50f9e2b8a3abcb290f9e2c9a3a9cab70f9e2ad23a7c7d315311c7612d860b04a915662ac871d07051d2e54c87d915351d263e98ab68e7f0e4c1c88b7e86ef15ac29483768c2710fc2b3888b0c261152396c5d10bb2019a0dec43f019a06f2395c72b0fbe1f5c3ee8cea8e571cac3e787d319811cae66187d91989184e04e90a483cb1cf430981e48e531c3438586470351184e5b48cbe84bb0974309471b8456019a12ec4090c1a0972389cf0720ce412480588ed20550a9e29a84b70b520a9a382c56b0aca2df2381cca116f22f2c63b47018c9e1c2237fc68f17cd1bee02389028b570eb439c85aa8dc332145c28113199505163308c48827b051409e80288dbf151c86246db8d2e1a1403342f986021df417c46cf87760f1462b44bf96160cfc57c42898a8e12fc14440438086004a35dc4bd0e3d0496007812500251ab634790a08d5715942b38cd68d532efc3e78bbc898b1b14262469f953a1f3c54d469ba1761f3c3e98b4e836f06dc0ec4695803200340924679835a1b0401946778c560a4233ac3ad12f917a62f4828c89d70eb434783ff0a7e1cbc27545bb8d8a16ec8a5854503b21d843ad866302523012334c53f0359198e0d68cf88cb314fc3ba865901a5196e1d783e1180e073c397865a8cbf14fc15088130cb7070c3b08cf88cb31d6c0e1437d875e200c1be46458d2a1a0c033448186f61b141ec865309021f143ad81a88c830e440b54057844e0e7c85982550c16015c5cd84f48a5b14b439a4617876e185a31cc8230e6918de329878e8c531e9487746258fb61f44670462183c20b5c07282188c3f0e7c61a456f8ade1c9c63d461d86a62f9230bc3b518b518563ec87dd196918463e78b468c1f1f4c6714601855a16d22fec6670b3117e63b080308b6b209441387e110ce3202287c59f0b690b7e390866705be143c8be448b8ca6122c3ca45f78ca62e7c0f0835304260d8c2b88ee70d0e074216ec3891142229445484f910be1fd416e83e48b6b1abc0668735219616d217dc3a30546)) (q (ReplayFast.packedGroup 6 0x15c60db8b1b16a21f6c5a941b7836e1f343ea8b18836f2c5c3e88b4e8127418434387ef0b1617641d781590f460f542b881b7012517c632680668bd72dec3ef8b888b2732b43ef8cd8838319341ac81c110d101d63b283510d4a0f3c36086c50d7a30d415e836900e915c62ec87ff0623172c3608310889b17641fd83ff0a7e19a42a2844c8ab70594074870e846342340a3c389076e051a104c615196d04961cf88e881270c4436082bb041204a43148093024a08c2237c49508dd0dfe15a83d50eca1a941a681d90d7a1b041bf45598ca60d4c386870f06ea1a1c0bb878f0e5e03b41b144f187521cf4151834d056a1a1c33d863b02ee18da26bccd10e7a0d5c42a84d38ca614ec3cb44ad974e2d5c0598bb4890320ac49389d0836f17640db8687216d116614d8b6e84cb16b413286c501ae10dc197816488a70f6c2f48164889b1cbc3e186c100cd10d60d1868b0c9a1c3c077853087eb1b1424086a50f3d0f9e830858b181e181c33c815286ff0af403ac53b00e90c961d287a30e7a0a8c29f868309590bb63d183d90eaa089c1d282ed1d9e03441f380ad1862114a160c39f09a504e61bc836b05f903661a981e10ae2036416b813917c9059e3298620823706ec321816705fd01d63ca83350666194c323811a807301d401c82c1161e1f5c8cc8b3485830b0401c8b31053e1f4c59a42c180ea13141e58039166a1f3c599803f1555015e5768bcb165500e624a803900ae0b04260831d863a1f7c3e98b1a863b2d443eb8b168597130441a42c1832600e202bc03900ea06340c984c505822a0458d85910fba015c5a942c180ea00e416081930fae164c1fa842a85830f5c06b8901028204ec0c68193098a0b045678b1b0ffa1fb2160c7d708560b0455f4145828a10d422342c1815a1ab201cc07500720b0454687d70fbe2a742628a98858300e403a829f07961a7c01f8a82807301d48cc859500ea116401c869b16a21f7c2518b1b079606646688439150206263fd8b3e807316542b38075059600e458d87dd16a60fc459f805715020f840a987210d86191c386883d1086135c110405780ea13ac56783f10596159c2178819119e0c9201cc075059616542b38199150200e456780a5085e207440c88a7119e16cc02b8cd11085015e5678b530ce6113201cc3cb03322a04113819704860e7c5a9833d06a20d6c1ab839916162be41df82ad0fe22cfc29a8001013a03840b580391372205c0e9807710c6062418e400186ae0d6c1a8839f07960dfc47e90b30ab6015c00080110e620b0222cc0750fae1f4c22c869b162e0e8c60b8ab288b31f5c2ca807509e211642158abf0be60fd61f88b1100ea159c2ac8a7107c2054c39086c30c8e1c345868d6d04420fd426bc5b30212135c467455987e2159c2178819119e35b42d94459892a01d406085670b2a1f3c0cc84590b6614842ac85eb19a217c44128819085e29dc2948a728be30e8c86683cb007e06645b1812b0be2199c2288a668be342246c1877d0dbd17ae2ca87cf00ea03042ac8567033211642d98a7f014a10bc40e88a7111610643ab455983322b3466885ea88b30f2c4678819018211642178a7f007e299a22ccacd14d22aec668845889e313c4275842a89e3089c3e785950ace0f2c0cc8243073e065c53f80c11822187c24a8af70ab217c42d985210d52205c4508bcb0c8221443098b3d013a04241f980570ab613c43be916f0dbd1aa61e3908b123a2d8c270812b018a452435381890f8117c61e58227119a233c845881909c21904062809d137200342ad45eb8fc629a225ecacb085e29f224fc4bd184d11665e58ac486531b0c4eb417983c24574199812b02f20ca20f7c1530d86191c0f78455852203a43864435845e0a3a1b2c0d101aa00a2170c3f51e7909a635487d70fba2f220cbc3a3219a0f2c11383ff032e1ab434782e11706082c13442e18d1e0b82192c8430b6501d6192829f00ea2b6403a836515ca1f4c570436580ea2b942c9832506ca145c668807503322b5c5358ad1110e2b6a1b2c0750ed10c26217849f115d01d603a8325033221c217bc79917e901d6192829f00ea0bdc59a4075864a0a7c192807503260bdc54e8cd11086204c165c49f165101d603a82f7064a0a7c59a4075864a0a7c03a869a83af10bc05281d684970e5c3398799085e029440b881d112213e442582ca80eb0c9414f807503261a7a03ac325053e0bdc0ab859507862d4c3cc8309159e087c33983971652127c21a8b0b06ca0664540842f014a205c40e8819112213e442588a7119e1c54125807508b10d9614f821f055a0d943f9842f0bd510d614f83c90ed60d4461a819906d22a0419a842f025635e2184c799078616540ba8325053e0bdc1cf861f161617c444c8357087206641b8837315020e6441d8455092a03341e2882521161a9c40c8913119a1ca421a85b3165203c40748309084e3b622f8c29f0c3e2c2c1cf879915f20ab41c984548bd706645404455878616540ab8175107610fc24a88252116228c3f088cd043a16cc594841908aa33344454435873235f41388109013a0bf461f825a878b165421a42f78bd61f4c59885eb078a1e6c19285f103263344676851705ee2b0c5488b2b15fe2bb410f8157071e0ab427c8817179620e22f8c7cf0bd62cca1d0c1bb074117ae3e983250be2) (q (ReplayFast.packedGroup 6 0x263c05f865916721d845828af323ca30ac2dc415f962a2a5c0d0858b0a1e2b7c32f80aa817f1dd4069815b0e8e0fbc2f3407d805e2cbc5a48ac90cde01f40c6817914f501f6002802f16922cbc58a8ac9053a2a5c0d0858b20c226bc03e8af304e6197428787d515be2d348cc86a51682090458240ab8faa2d32017c19f005d025e6808a98805f001401780ab16622c5c5658097173e0c0c57a8b07076a0cfc05f8a7d097a0d0440b829721162b840ca9199153211f45a140bf86062c1c5cf8af515960ebc0c8906104da2a6403e80bf15c22d0c07ac2970481025e0558acb162e2cc45a8879b07762e7c57a819b14fa12f46d48575102e2064441809715c2087c14b816d028d025e8458b9f15ea0eec3cd819515322d8c270812b018a03d455980970c3a2c1a04bcb9f15ea11f419f82ad1686075404b8b3a81eb15d41a0816d067e087458382d7156503a614b801a815703a40558abf161e2b541a4819b14e102ae07480ab15862b645cf8aed0faa2cd41818aff067e051c44088832116206407a8a7517962cac4be8be70bbe1f2207ac30315fe06448308a9100fa02fc23e8b2c815703a45cf80ab15722aec14d83b7070e057c53490d106062af419f83e51106206407a8bcb021219144be873b17ce14e427a87c90c32023a0afc19102bd02ae074819b053a02ac1a4821f10c2065453240ab8cde29ac05587f8838f2b6c5688ad31a022b720dfca6d14de29941208a7882bf143c54240e981d22c3c55f866f033605e453840e981d22e7c576819515221f5459a830323320f641458aff041e2cb2074c19b173e06543ea80e9053a2a1455d8acf060646641ec8abd158e083c14540e98faa06545cf80e9150a2aec5678303233203e655e8241158d03a60ca8b9f0cde0e2407c80e914ca0c0c0eb915902bd03e61c487d5173e15f41dc80f907ca0cf40df8303220e46641ec86c7051606b439c84c90f2e14e409181c7104a20642178a6d067e29ba0e3c38907720f9431d864319ea091a0dfc66f0faa2a040bcc575061503e64408883211620642178a81060618ea055c81d0aea02940e3402f815600bc55940f7832a2a72055c005075a15f40178b17173e16ac7d4873b15ea42dc150872116761a0c32586df179616e440d8b07116a05dc1a987950a4214dc29984b1168500be07c8005173e3ea439d802f0e422cac5878ad915da0a6c0bc8a7501ee06445488b9f15da0e1c1db80ab0a5a2bfa0bcc5b915fe0c0c07b40f982f203e45594179800a0eb42be90b70d061edc3038721032a066c13680f9162e2d4453e8a990b422e7c4be8af516762f2c2dc8817160e422c0bb83d106a605e207cc005075a09b40178b0f01ef1f5459a40ad844e078c1438c41015900be0cd802e81d32a343ea8a9c805f001418c857d075a25f485b87b70c0e102407c857d054203a42be82a1075a42dc3db8637094210cc072802f0d9a18bc07b8570805f15f41d682a10c6e25f45cf802f0b7e077c0918497037e1bdc1f18fa3009729c4588811315d100be276802f0dce012a074c5bd01e203a43688637047a192c31785050ae21abc6848419205103e60ca857d05420eb44be8b9f216e1edc30382270822173431b84a10866039407581ed04aa442c20780f905220bbc3ca81bf0a6e052c24b86f707c641cc7e3850d1625125e24b841b205910ce2198785039510ce21986e7047a18bc31587130832413a31bcb0d0faa2ca22e6c3ad0afa1edc39085bd01e203a40f685cd047a18bc33b423d847a35922e6cafd161a2c7c53985b915d515c656a87d515c914160778aa089df003406e4497a0421b9437a90290c56409218cc00503360eb42be87b70e420c6413680ab173e25f41bd84970a1e2a345328a930b722a2a24bc50f15110dee56a8a6b15a62b442dc8ada81df0a6c553402183262a5a002c02116962cbc2b98b490cd600143e68b4d01de2b24015830b814a10bc40e81c7914e0c2a077c29f16820f3c1cf81930c3e066421c83eb152e2c141628af3067a166c23e82ad105a0c7c28285088057066453d4021833e00162b8910d000a008430a8021162e2c3c31b819b14e20e640ab830315f619ac2b9879923322c4c21f84970b3e11f441288a3122621d479e897f095e12c41f98721162215e429c84ee80431f6c0108195153100865988021159619cc56583030056466457085990dbd00ae5838b4308fa209440c819b097900861818b07166215cc1c68799033629f40108ae10e6a055c1da882521162064440816b02d20274084802b07ca2acc3948af5055a2f2c2da8b3b025604cc1308b4280572acc19f872915e900860cd8a7d06062c1c2d283d9044e466488386c70f8e2d0c0d6874d08fa170c4128af510320e940e38020800b44343108b190ae244345a78b33000a17345668859053a0c0c0ba8b090a1e2b8c8cc8b45029604cc7dd4005963215c48868b4f06062c242d287a300560a6c37883e3000a2b8c55a83d92332441c1bd87c7168a1d342e1831f15ee0aac3b9402b96662d3c38a817506062c242d283d92332441c3e38b4502961d6c24b813304823ee457b80e901de0e940154729874a06ec84e88090f560de43e547158a1e2b8a36fc19b14f9190e573847d15e118ee537847d233229e231bc50f15a918a63b180308c43065454d4615832a2a32309c1951521) (ReplayFast.packedGroup 6 0x2244574908b123a1c8455384e10ca60d641358872814719cc2cc87d103362a02035cad50fa22b92017cabf0fa22b3a012c1950f3200945878ac315b22a4439a830315fe055c107402583360c0c0128ab90ff22a1c5358ad30ce6205c052908b112211f43908add0c5214dc14a87630ba21af41b8878d0d7617c2012c19b004a0c0c0cd85a5005e2a145348abd00d62b1c29b876301b6151c28a406b82ae0e341db87a90f3212ac2cd847d026635f4084806b153e194c47783750d4620041f18601157501ae255824115762a7c32988ef10020dd4351402f8ce616644968a6514de1cd43cc8157016219cc14b821f071a0edc412882b1092244c3f081630492091420182b30196031c05185fb0fd220dc0dc4025957e00bc546401b80420654010800500362c645668ae3166612ac0cd8a7f0b32199c4778ab4803703e40cd801b161e2b0c56c8a9101d22cd200dcb9f00362a345428a9d14ca2a1c544882f043e0a5c09a401b8afa036c5cf84ab00361fe456e8817211611f456985591541006e5cf801b15f22ba40748aba8037046c2be80db173e12ac00d86530ab21c3c333806b052e00945678ac70ea2170a035c1bf0b3201ac1208abc8037006c14b8a9e80372a7c1e1821f003605b43cd8ab68037006c54040f9973e15f425583030336023c12780db0a4203e45878ac315b22a445768aff01ea2cb207cc0f9151a2a145328a8715162a241da829702f103e607c81c714d503e60c180f914e22c4457d81919a022c4a0c1c2cf15d503e607c8297004a29a45628d01158d03e61e181bf01f205e62ba8387043e05b4217834100fa150440d833f05a60b4445a84d5160104d63cd816c82372afc017c02f14e101ae5898ac70b322b72010c005165e01ac0108135032e2d2c2b9811b03262a5c0cc8a7b05822d3430f8b05073e433419e83c70b3e0e640c182ad179a2ce429a86a90002205c3f3413580d6064c597806b00422b7c09a8b4d152e168421f86b902f1060e54b85a1160a0ab41c981570f322d0432b847d0ea235f4412831f1032244c3f082d50c8231ec10e8ccc826b039c558411b81822bca06fc3f708ad00860358b2f00422b245a586730ae6066453d80a5085e2074453843f01be116a010c02100d600ae1d18190804301ac0108ac915be087c0358b2f000a055c1e1802b15e60e741ab8199021e10e44748a7b160a0dc45a680a5085e0e543cd85a1102e2074845891d09f2212c5b184e105f60c5c5a587c10ce609ac0eb402b82ae0f0c10f802b03062d2a015c3c3043e334408d8b39160a06ec5a6879b026a00aa0ddccd116720a7c1f38b411a0229ea0c1c24b0055046e1d18bef156101f605288eb085d01ae0028b1500fa01ac27583f5132a2d2a035c11b160a01f458a8b2f000a2b240dd82e5169a01ac5798247030501ae1728b4d03060ab419f82e5169a1e6c1c483b5031a29ec0aa842f0682205c0ea891d09f22ce410e83f100d633c45a041bb95922c545978a9703762d343e88b4b03da2bcc123c803054622ec53d866716720294217881d114e10fc2958b2283db046c58282ad162a0cfc5648a9703762d343cd8157076a01f45978005048e07b453d4247960a0ab419f879b152e0ed42178341102e07548458b3916c60fc432b41ed82a641841f091d30c8e1b0c333872116721c3416e856d09220b8459141bb82ae046c582807d162a2cbc00286c507b213142dd914b0f8a2d045a5854f0a8a16343a6847d0f3215cc21f85c3104a2bcc40c891310ea10bc20184b114f61c8459c811d05ce1e0c697411b80fa001408d80d91561046e002807d208e2d3458a811b09d6060e3e88b4a8237001403e9047169a2c543e88b4b15922a5c03e8b2f000a411c5a681ef14f610bc40b908b16c6138409580c50c3a2ac203ecb15165e001456f807d1696046c4ca84c11682104c591411b962a15cc56f8a9703da091c564826115e6265456f8735104a20645588653030606ec1ac8a7b120e122c08d85d10e8614ea130c995160a0ab419f824715922a5c0ab838d0ae61e641db826d14f61cd45e6908b167222041f285b50256098432b426d87562c14156833f152e055c1db80b9087e167c39a882521161f8443a8881043a12bc1f2825b0e3a16d433f812b0cae06b42d4851e848f2c1454b81570f321cd4107c0cd1056058a058c3b7067e0ab4058814683db2a5c58a8adf132a1a944c786a70b1a10fc0bcc35501bf124c591407d962a2cbc00280df00fa2c1410783b7052e05e45a6879b03da0a5c10f8389076e0cfc156816d028e29ec441906107c2212442e82de82f326b42f28a7b02fa2bca03ecb15029e2d3403e88110fde1bfc5798a7b167205545e58817104222ac3cd8b23087e1ae42ce82c9092612c424788f9168101f60a78b4d0f360edc2788ac915e6087c14b807d02db15d4052816d0681037e0028b15165e2a5c0bc8b0501be083e56488110fde1bfc1ff8af314f6078e0d78b3881bf055c0f18b4d01be07b65798803054617f453d40df852e0cfc15680de83c717945798735067e08c20bcc005152e2c54402814f169a03a4564407d831a29ea017c54d085d0016002802f165e01f41d1817915be064660b8ab082f3064c5a4850f152d057e2ba866f061501f60178b15165e2d24002807d02be063453d80ab075a25f42d680d30eea))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c1068b3882f305e405541af819a1abc03d907f22c105e6002819102f106961ee8bea83230f646038191039e0da40d281c30a96019a0d2c72f220906462ea86c90cc5060e00280ab031a2a5c564865b02f30f7456f41778a8a062a021c3af0b1641f4021417586f20ae42b1409b8bb207648a58545013505c635c83c082db08c439a411b90fe21ec5fb410b87b2197c2a291030f8e1b1c33440f787321e64156810b0e460b5439287e10636088c0d240df99fa10ba06dca65026629ba064cb4515362b8c1b78b088147028c3888b1681470a6c14c8abe80d71b140ec87610abd015e2ec866901a500be0aa8bf7096205c2010cb090ea22d12002c005033e0082012c21f0495006e10f83c3049500160108005003600940178aa70956015c0cd8a71032a2a342f18b1b1e3e2c64329847106ea069c0518ae9006e2bec035833d121a14e429b8191162101ae15680f9179a2c4c07d8b10806f0f440f0835302ee248a017c5e31e3e00bc0358b32805f00bc3e880368163434c5524037805e178c01b8ab6815b15e42794037832a178c54e819b15020e3425580571e3e194c01b847106ea2c2c36181a701462be425f82ad179a13dc29c820701f61e342898b46805f3c7c0178ab48093120423e402f9e3e066c53f81951536178c5a984ab00ae194c23883750092069c58480a315ee0cfc01740a3844e0e9484e80ad0eb100be07c8b450a6e178406d40258042001400d8025161e184c78f8b33005e01aa02bc64d0d161c3a017c3031e3e2ccc0cd8a750aee0554255838d15b21cd4412881902d22aac238802f01be2cb41538056805f2bfc099882512263c7c599838d0f322b641db88ef08e2199c06f87af15da0b5416680c8804b0084002801b005e18540128b1b15aa168421f86b906aa124c58640258c2a3c7c58c819b14e20e642558ad5004a02c40518174816323bc0588470806f194c47783750cce1a2c01b40238d4e008a017c021000a006c017811b01ed05463e88ae282373c7c3e88ab481ef00bc0cd84ab023603dc0ba868b03462a0a08dc02f033612ac0a88ab70236055c01281750d1619fc0d4816d035a2b4c018828b0b3e1bf41b8827d02f21ccc44c863f15ba12bc23e882d0a1105e61ae8bdd06f505d6012870b0e1e1af432681ad00ce0a2c1b8836706e609f412b86ed038a1ccc31f81010a8e0bf43c58c9a82db009408d838d0147199c345867f035206b4051828a82a30c0c55b411b9e3e2ad2017c19b095600bc08d87d11e3e188208dc7d111de19fc34584710ca63c7c53f80491612037c57b833f01f22d1429b81fd01b703ec3c681af167901263298f1f06a605dc3ca878f0a4214dc29c8721168a2cf4258825115ee1d643998150805f12ac477867f0d16199c238865303363c7c0178049071a00dc06f80db01ee19fc3458025034606b40d48a8b1512456414582ad06e22f3413e8a9281b72a040d18a6480932d4c0d18a9a805f12ac477867f0d16199c2388653005e0e34024803701be036c5728ad315a200940d682ad067e06a41458bcd06e209f456d40db871a02c425f80da81bf194c1ac875910b611a206dc3b9071a1e640ab81751e3e02c45858af9055a2f3427b80fb10762d1c09980c98b6a0902058c67f0d16199c3d185a5004a06b48b881a901470dc42b9879902ae10fc2cf8735104a244c43a87af095e1c8438f40378ae60c0c1a981770f1e1e5439085210a6e14e43d78b47167e20f401b4049895623bc33f868b033629ac54085a5035a06f42498a72805f3c7c5a985a51e3e2b8c255843f0b3e2c9c2498355037a1a9c20987010e162d1433f830680370084002801b0bc601245878b35005e01240ca8a91095615f40cd8a7501b62cb405181351655028e5cf8aed1a022bfc2fb8aaa8093065425585e300922afc546815701462c642b98673033629c421780a5103a208444888a70161028e2f18b1b032a2a342d081570f3612ac2be819b14e2036c2178b13104204d434c8b108093178c0248acf01461f4456640a38092066c53484ab0afa2e7c06d8abb158e028c09a8ac48147178c5678195150a16840ab879b096205c45e540619a36211438740498336028c02487d107761e6c0ca8a7f12ca2a6c0aa8575085e02942d08817103a2084845891d114e2d8c270812b00c2046c2a385450af22cf4164843f019212c425a84b3168a14dc28c874d0f821ad4358848701bd046e0ca8a9b0b4229fc2ba81550f36036c5a2843f0a0e150a024c19b01460654255857d01b601245328a95085e205c541891d0bee11c46788a8a80930eec3cd84ab0b42046c21788171042422c48e804902ae04d45578699155904d629c851c809315f427080c50aea16840ab879b095611c447783290d4e04a43e0872f0e9a1edc02484af09b1046e5cf8195026a0f8c08d81be826b29e45cf8a6d01f229bc08dc5f714cd03e615681dc8147065425585e315022a740aa8575085e029440e8821114e246c0518b530ce6100c058c721087e167c22e850907e6130c27b85391b5d028e2f18a81085e205c8458195153a15f406d8b4708fa2c2c2fb8ab6805f1f4459940258d8217e200dc021000a006c012802f161e01ae3e88b34805f0014010801b032a00940358025005e0e5c339821f01462a3458d8157078616840cd8a71085e02940eb824b102e) (ReplayFast.packedGroup 6 0x15c2d78a8d07860c7c58c842b16360a1c15882b3104a04741fc81a0823b21243a18799151a0f0c0ab85af157e087c1cb87e1055606841cb83a7060a07d408e8b0f013a0c0433985f4863f211c408880309e22c3c55f8a7116da0aca158cb110962159427d85af006a2a340ab858f0bca0a1c58c8afb05661e6409982b085672a3423e8afa84af095c13bc27705650c665468a990fb62a6a12bc0570b5e1002122c13301b62bfc55e8349160d071e0e3824504ae0c642d781bc86331124170c6111689095e1358057038e0914170825686172d0c3ec8b4485c30c64170831908920c2a18cca950632143c5a1431983e22cb212bc26b038e091412b8b43158e0d240cc8a7886171f64307425780ae09ac0e38245152a095c17087d907ba313a170c39d19be1f3c2208ce084af07e45964245838e0b840cc826b06160a7c01c8257007235c418c88430eae1f3c1224319971a1d5c18bc5950e6a126423242578b0212dc1ab87430a6a3d3412b8d870f2e194c1fe430b80720a7c183c1f90d350bee1ee8b4e85c3071c02b803903f20a7c34f424b8e161c34104c6470231071e135820905c22c4c0e382fb14f2092c1d4873d10221ed42fe8ac685f7200c12541c78412071c1708b1305f61f7466d42fb8bca1f5c66e42e18072071e0e381f904d32c4c125c7dd1689071e134820904d60b843ee88470496211c0e382fa85c3211c170851a838f0e9448b80bd0a62071a17dc1150d4e0ba61a18acc85c322642e8811502321af4033864d09521c3a134c20900ae211c1348bb70fba2f12134c84704d222643b185d1022a1af4033864d101a2e4c3ee8b9c809f22643b185d1022a1af402780670c9a1e32138c6d50c561c3a104c26b00ae08245a1803903f209c458b42098fbe0b841048bb703f2143c2c942e180721f643ef81f916310b7e24e849917810b7624e8bba85b7148c16742d3877e0b3e09984668563119c412847f10e90abe33388ee85431af4027426b95a2015c2d782a1073a0d5c543826b15c206f457187cf11d22b92135c7d90fa62b8c57289af19a20a7c27e854515b609ac56e8ad3107e12c41df813305b50a861508ad4853b12a415742878e8a0dfa05fcb67053a2dca02bc193017e015c574425b99261f3c64842138fa62dda022c213008a133a0e0caf90f9e2bda05fc25b00ae064c0e080bf163210d415841c183260a1c58c87d9162e068c42980d303822a9a164c0f116a90ae625e8b3085672c64158c7d9162d0a6e3958587053509fe29185271941096e02b825b0326063453842638a4629da12dc05702aa15ac12d88bb032626bc15185870cce00e4587831d06be2c4c58d8b11102212c43cd8abf014a1254131425b8326146a0d8c1d304fd02c63e98b3a80fb148c59f405780ae096c568405784b60ac415987df0fba2bdc5768af510a60634536838b01a60edc02b8abb052e087c1a0807d03460cf405881b10c9a21a2159c2b104b60acc3ef81b315e90ace158825b0fbe1f741308c908563096c3eb8af8855f02f43488d4305490a863eb8ae505421f7c57042a18bca1f74571429b935e1caa135cadb0a462b7212dc25b04d602fc13582878bca0ea439e87b50eea26a42ef426b84d609de3ef82718fba2d3a136c29708b109ae06987dd10a6068c0e08ab484c312a40d1864d0d121c3a12dc24b07be1f5c120831c84af0e9434884a9122e375c387822b0c8e1b52125c7d704931f745a942478ebe2f42122c529167909062f28803102207e41518ae5159e2a042fe8b34846f12a434888ee820712a405e869107d20a9206acf9505a20b547ed91ad207103460f083d106a61d943b7850b22ba122462881c301a203540818651008a00a2118c157077e1e6423e882510321f8411b82708447214c41a40c78b421e6c1e1821f071e10bc40b908b123a13e45b184e105560ac4157812b066a1d343e086b70d6609ac063421d87863b2a107c4a906a6194c47781ab0f1d072625481c883fb47942e590ac83db11dc87684050b6d078e1b48f8a83bb01cc872800a83af3c242128d2283ab003c27740e381fa44e205fc811017d02be3a382270d1e1ab41ff83fb0e6e15240d386650e0e1c2c057862f01c60a420e3c37305d107163188066837f11ec35041a5875a1e841ed85ad01a619a4341822b0656038412d402b805607c4002402b805606941d487e5000906f628b84d682e30e3c10f81708367161c34687b30e5e1f941b38c070bb206b44738066819720941638c7c818f087c1c781d700fa138433881b30196031c43e41a5805606946b88004834b2bcc58a81bd034a00ac0028a7b160a161c3468d7503c61eca094c67b0d0e04a42f0849e837b00ac20a800481371b1404d81d90c5a18d422a41bb8b0e1a342548c070b061eca0d2c1a5156106be14b8bea834b00ac2ac84a90009060e1cd8476805700ac5a440ab877e06ba015c02b032602aa015c02b159105e61ab83c9056a0692015ca97030602ac015817883730f2c2744179837205e45798b0504ee2b7a0d2c3a3007e12320bcc179034906e667680aa834b0f7463940ab81562c520c1c1f9000905e65648005015605e454b83cf032200fc0d2417997720f740c88c6281572d2456480ab000a06440028587135e060c418817914f6001414e8adf15e62a5c1db8853160a0cfc1f288831032)) (q (ReplayFast.packedGroup 6 0x24c58d8ad5161e159c2f9836c82a7024c0c683488127026c8e9809b082a020c2c78093016207bc0e681f70442054c577819d15d908861c583bb15a60b6c56d4153812610541f0872104e60584084822102a6191c360870c84e7163c57f819d160107de27d838b0b5e00d457d85f305a507be04d8415135a0f843908a93152212540a986470d82174c2658322833b148c0ac4161833a2e5c23e409b8136066413b409b81360f9a07ac2e915c5026e04d818d0952162405d808309f616bc0b082b10fba026c04180b1020606340cc831f16122b8c57b80f515990586352898f0eca0c440b085510f3a14ec23a82f302323f2c3ca878d0e320034013835303ee088a0ecc76111cd05662b3846e81370664041818d063e0dfc0ac87dd15c6026c5934159833206340418ad506fe0c7c0cc8b0d0137149c18b408383de07640c8809b20c20f8430383af07b21e8c0ac88030a5e042c397827307da213467c86a505e2004c070808281370ebc04d41d9833209dc16781ef031a06640ec874d0fba411c584831f0b8602bc57b42cf833209dc0f7818d03320b9c8238cb10be60c7c0e68afb161a04cc293846683df066418e83e7082a0ac43eb818d033213ec1a48b35077207bc8e98567092a2c2c16582ce87cf066412442b183320a362098b0c8393055c5358a69056229ba0b0c6a5131e1d9418886bd0f3a081c7ac8118820712a434888ef0205007606b83d70952007411380bd054a072441986c302c20a3217cc47d05f10f1e0578af5160e29f46808b3a8777125456c43ad892a29d21d5c0b100ae2a221d4c3ad10221a3c22f83ff0a7e23bc3878c691706191c38d43a78d9e319c1de8c9884e312a434882711bad072634882a5039202f485c412d849e04b21d2c03916590e861e89118826b35d409a439584ee4432143c303050d072608181c8806f173c01b438f8afe00121c5c7eb00090c462ea831087131d7424f437f8f0200121bdc5cb0cf10d7e1358c5481630b0c05840af858602ba0e3c2c3038d0d5e29a86e2819f033c001406980d2341411f8df680d33fec034903286771a9c1a1432584d62f2c63042ed97561f4c5d742e789521b140ec875b04950ac61e18735055a31fa05bc6c50b8a02dc2ff866284db206421787d719ad088e1ea833a81ab035480d41f99f921404835412d8eea04b432e8be682e305540b840bf84da02fa06fc3b5176502de362870a815f02c405b80c101be0bb4057824881bf0c7413b83d9064902de05b82c3016216bc11181f90072037c8a5854f018216ec1438781063e073413482b106ae1f745998b09092a11f40998467104a148440c82e706690d5e15881f90072088c16180b10182037c2dd82690b5e0a1c05b831f039a1e048a5854f16322c3c55f8afb0ce604cc24a845108ce29c429082e6856307e401c8223058602c406080df0b7609a42d78287016e0c7c0e681d90e9a0ac43ee8cc9167a0c34584431f95361f7454640df844607e401c80b7058602c40608249100613c41a48355063e1f5c59a8acf1616037c5404355968e1f5c5894349953a1f5c546433596662b342178a7e85f32bfc537842f157908d611a9146859701f45a342a39526148c54a41f9844607e416180b1018209241ec86c50c4e12a41254223844609dc122c19904890a6e1e383bf1615091616180b1016e03047a14223858602c41d4873d044607e43da83e10cce08f45988acb08a229f211ec7df161e2afc2668a7084470ea46f841cd87720efc57d41c3952229942178a8482eb08f455440b7858602c405b80c102ea0b94275824882eb0b0c05880b701820f5c18e832504ed02de16180b1016e22ec0c9817505ca09220bbc7f70fba1f5c66a4175832602dc45d8276816f0b0c05883d701ae064c05b803903860b9412483a910061cf427887b705461514343818b02ea07341ac81768387064c06b818d00720f5c13b831d07520a8c42981650eea034c31381c3048a182c23d8cbf05f102de16180b10b5e088c25480b705360b2c1ac84d285970b0c058822303f2064c17282c98b5e016214dc7410e66069c12540b78952035c44c811d049602dc36180f302320b22111c18d03f2064c06b83d70b5e088c14d82cb02ca1dd431381c308f632fc400849a849310ac1248b1a865716046ce8db108e612e408c41e58ad6159c53a4177900607940bb89ae82c31554079411d81ae0f5c480814102760584048811c86030a44146862b046907d607880eb03ea3faa0e6c47b197e073418041f5816e03c40fa43078a46149c58f42b5845e0a4a155c50d1f89095e5338aab085e2a7a122c379056a114a116c3790bd107d60238474823b08b448540b1838e09ac02b811d04ae043c05840c9967a1f3c59f40b18b5e02c40de82ab07860d5c1ce819908720dc406481798a4e1d5a064c76d0266163c0bc874305fa042406487cf1afa2a02064c4fb01922d4a0bcc76d08fa422c46681f50b1e16cc412813302ae05e43e78b3f096211fc2a9417989f62d4c59e802111b102c634d81790d3633441228523016201f2122c69b05560c1c1228748860b2c1c3e98b0a848b200c43883c3074209142bf8466855716bc34f8a9d037a1d3a12bc449023909062e785cb0eed05e630f817883eb15a42b58a7e823b071c12b811d0fba1f5c1208413164d047612b81c704d6) (q (ReplayFast.packedGroup 6 0x1ae2b5858f093a01e42d9402f800209da003c39f0952245c05e869104be08ac3ce870f07d610f4138400180fa091403e80130b1e00046b8819319a233b44388007032e11341ff80a50e421244183802f0b6623348458189075602cc549402f95022994537836f14d5001e009807d000235c44388ced19a2064c2c78007014206e419e80b9019600bc577806b0a4602da017c0db16162af457f802f1601036e68080f9167d032e27d8a910546125405b40b99502299453780f914d90286009807d0002064c6768d7110e233440508491060e02de2c780db0b650286009807d0002064c676800719a2056453380a104d60eac5738af915de0ef40998751049902865418aa50037340455640079ae20e8c2dd8c43150605dc0c4400180fa004c003801b0c3e064c0818b8b0172024c0e0876d0d3e0e441df81331a0211f40648825103205ac04e8001014212440bc84668003064c34f861f0eda0efc1218001092a1ec2050c0b903820e443b6869f08fa209440c816b01422144088882710ce244c09983bf02aa1d4c32988ef0e1a199c353804916a62b9407b87ae8037001c009858f003612a405c809301961d5c2938116803701f400d8007016e30d41a8836b02ce1d4a065cacf0f9e2b3205bc07d000e070400d81930d3e004c04980f10eda0a6c23e81331a020ab441380c910ce1d4c1ad8653182e23bc38683690d1201140d381d3045209f200dc07d02c20d441e480b7000e004c049869f0382006c0658653041e23bc1ba870d0e420d8c0d58633057a1e5406485210165032e0038752818f0f0c3cc815502f6032c6be401b82aa02e400d87cf15c625940638acc803705545a98acf00362b920b0c00700fa1d4c0acc35b0ca623bc38680450c660582078c0b901261db434f847d104a206419a842f0f9e2b3a05bc19300f9001e05b856b000e040c03e85af09f601d416080e7032605cc2c78a830312422c46685b307760564555406b892a2bb2003c0b70ad616bc27d807d00ea0f3c009858f01e2064c173806b0922036c2d98527163a2b04003845081e302dc2b585af09f601f403a837b0026163c0ba835b0ca6241c0c9816111de124425480f10432036c86185b3001a14845ef4175816e16bc27d807d00ea064c2b5815502ea2a0c0c48825033a0efc5508a9f156a0bdc551409b8232026a0cec49915f905d62c78a830312422c4668174831311f439a8ad282ef209440c825682eb16cc0b9c5271551036e46688cf2116206417c81c2816f16bc27d807d00ea004c06d80b701ce299a06dc3cf03260b9c0358b8b092229cc5378a6501b6149c3dd40b78b5e13ec03e80750026064c53f8799023501ae82385c5016e08bc329806a82c3241c022834503a20034861411b94da072453240b9966a1f3c599409b8e161c3c35e85f0812729fc3e78a8080fb02bc05c87d70136024c009807d1aea1bfc5f38667166a2a042288ace80fb02e43eb809b0126004c2c78a8100fa12440c4407d80fa2a042b5811b0b0e1a340dd87b30e42058459f80b304d6015c18b8bae82c3332c0598c84823701f4052858f0236126424a8cc6823715ac2d988cf10324214370811b1912045c619411b86ee09b462640b98026026c05c8d7514e22c3c37f8abf17ce199c22841178ad60c2205cc09b0172161c34687b30952004c0dd88ef16c21c84382827f17f212c41288c7704d6015c18b84ac8173004c382858f04fe17cc2d988cf1032104c381402f8f3600ba052c4eb0751026e049841302ed024e04980131e91024e009828d0126163c2f285bb089a06cc127814f0756026c0528a8b22b22a145488a87076a045a052c5e5049e048c0a781b3089a16ec27d80d303461d34343864d0ab604ac00b847b0186029405c8ad915b6046c55c40a595fe2af458080a5005e044c69d40b986c221fc14b886518762b1204dc3ab070e07942c78a6b14ee0eb45378a7514ca148c19f82ad01a61dd43a686a7017216ca049c09b051a004c3ee8093016229fc2b580410e7e163c599831f15c6034c3ba88530e9a1a9c5848495067e0ab405c85b302a7149c59340b9876e233446988ab10c61fd43798b9104ce0f9204dc261063d024e172831e8083015c020408382321e7203cc8cd119e422c40c8735064a2dc2020cba70fba2eb2009c19901260c7404d83af0026094c08480830162024c1f0872109f601e43ef80b902a60104583415382c22bd205cc9ad153101e68e983af04a604240f889ad07c21c8403c807f15a901064d683af04a6474c34a915520c21a041f08607035a1cbc0f8858b0f420f5435282bb05e60b8c1be90e9066e01041a981df02e901fe39a8829109e028c58b827b157d01e65da82dd0645004e04d89ad010602c4049906107c2181c39083af0b1613ec8e9872f02a61f7c57a8a990026213417782e3017205cc084869502c245545838223066e0de41a983d2802726b454c80b115ea208c1f0872109f61a940a58b07067e0ab4099816108fa170c08488270e9a004c43387c50f860384075831b06e2153c0e9810700f201fa0a9c0930d56026c4d6809307c21c842c580830b1e13ec2d791d31a8e00d42d988cd21160acc352884d02e604241918cb3176a32ac2878c608127066404d84150106163c27d809302a606743eb8ae5166a474c1658158833b026c0418153082a) (ReplayFast.packedGroup 6 0x6f459b8b2d15e2066453c88871641009600d800105c1006e0098001053e0f3c012801b00260a7c000830a8037004c00d83cf053e00042d784a905ce10e403a810302b22aba00dc013079e0a7c000801b004a0c2a00dc013079e0a7c0008b2d0036009601f8aae8037004c14f85af079e10e403a800116062bc40cc8a79168a064c54a801b15ba0fd40c38ac680370efc3cc82ad072205540128735078a2b1c41288270d4e04943f0886700660cf43a6826e8027004c18e80410fbe00bc00d80130002466408a84c1038e1a9c021826b17560f1464381f10149010e00d802f052a0d9c4be81150d4e13043a2919900821f7c009804b03e2161c3db872100862a640288bcb0b72144440b4051814231c2021c013003601043ef802f0982012c08a829506ce073c31586330f72161c0f8897d0d4e00048cc81c70ec616a43a28079160e02ec0218253067e0a2434a90c103be147c028855703ea085c0ed8c08809700e4017404180260c74020802f000246640e38ae880830104009831c80830b0c017801b0026466408a8745098216a43b1829506ce25f401c81f1039e1ee4319862b00821c14538804b10a2205c8458a8d0e6a2b52020c5870176010c12982890d2a43040ef851f0aae07d410b8be300fe2e4a017c001002600bc3ef8b42805f0004589401b84ee004e0178013037600e400d403589320dda009c013049100be01787d7003600e4254801304921a344778ab6805f006c0178001038e00e408184a90b5e00d402087e5024215640d083690ed6050c26881e30f1207ca020c01b005e00040e38039020612a4009804100260b2201ac02f0002071c00d8039020612a400980350083194c1a988ef0e1a01143198770806b16bc009801b0072105402c402f95aa00040e38ae9005e004c1d38001038e006c01c8103095209241f887e50d1a0e144778b1b0f362fcc38282ad14e205540258851102e13e410f8abe805f004c00d8039082a092200dc00106aa004e0008013233216ec13440138002071c00d844d0366053c0098b130c2e0e945818ac715ba00bc19f8af0805f0a5c0a38341110229e484589ad0e6a2a5200dc001038e00bc020801b0072045408186a715d21f7407a402f8002071c017803909821d1408a82950952040c35383b3054e00d43ee80f5063d00d65468157157e2c643cc8ad50e6a20944898c7d055a325c5f982af0add00be0008268803731e43ee8c8e8027174414a837106ce0e240948cf70e590006017801b006a0f2c21c80570fa62be402b801b006a064c1e5802f0002004c03e87d315021a6c1d18ced07d60cf418280db1539015e00d8035079610e40008af50026000401a8193005e015c03eccd10d35015e53e805719da1a6a02bcb3b15323404182403580020c74017c02f00360f6421c807d006a000400980570322042c5368aed02be2aea03ec035000202bc57a40358036000400980350ad600bc0c9809700fa33440c8810b19da032c0518d011656057c562407d8002006c04b80b101a201f2058c02f0326000401a80970fb21d2c584856b077e04cc24e815308cd025e2098b24805f006c0008013005e09dc0c8810b047900be01a856b00360004009858f005e06440858b31071e2b2c15c84511032199c4678be70b66148c59d40358036004c01a87df0fb229c40c98a7f19a206440858ced170e0eb413180b6806b00040098a7c8037006c0588001006a2bd43e98af880d7084c5ba4035806a01ac6768013006a006c03580970fa62a046688001060a2cfc0c98d011539025e01a806b19da00d40358cd10026000400d8a7d006a0c1459d8193012d02ae12d87d90fa63252035c0010d36006e00d803519da006c01a88530c3e000403587d90e962b3417d8ae280d7000401a801b0c3e1a9435388530e962b84565821f07861cd406688290626213c0d8401b8162006c573801b006a02c4000801300d63344536856b04d60ef40588af507562bbc0998523093a119a035c01b0162000402bcaf50fb22bda00dc035079e00040098057003601ac62e87d918be00fc5f0406b80d633445358a871a022b6a035cae10fb22b8a00dc057006a0f3c000801300d6334401f801b16be028e2b5858f160e2c042918bcb0166206439088cf181e16cc2c384a315fd006e533801b150501ae27d8057029600d400080130146039c621806b070a0ef415680ab0fb229fc0aa8a9b159a04cc23e8299043e10b2055c2ad070a163c53e8acb169e2a641188133018e3272051cab300fb1f6455a406b960e1f645844057832600d602b87df0fa62c6c009802f00ae1f7c538800100fa00d435286a715aa01ac0f88b0f0a1e2a32035cabf01460c9c546403589f616bc56a80ab0cea00d40358a8c81572bec55f80a301562a3203ec013005e015c058800109f6069406987610eea1f7c05885af047a04b48f28587006a048c02587b30ef61de47d386eb1f49015e0178001002602e453e831d00ae214c35286a715c201f40f88a9901460c9c565407d95320f14598405780fa19d47a18057100e08345708b0701462b2c0be8b3080fb01f41e38a9880fb15ac2c7805701a61dd43b08b3b0a462f2c03e88190e42233c2d991e50f66161c1c740b980022c5a052c343185d02861a18c4a80fb148c05940798fbe2dcc5ad83c50bd607c405f832716dd)))) (q (q (ReplayFast.packedGroup 6 0xf5c06b81950256028400b8901028204ec00284a90122047442f807a802f065409580a1002e01962548004802f035c00b81650326065402cc02b012602dc3e880a280a3048c083401d825a008a00bc059015201dc0a6810508f601440c2818d032a04ac05080d707ae056c00e90bd05260e04117801700ca02043298709024e240a040c02300ee224c19c85cb0c8e03cc09c840c80cb008c10384e50c8e0ca419c812c802f08bc0118077029a041407e847b002e0194103864706520ce405c40658896030c07980b50e19007601180a900ee053408280fd032a04ac05080d700a206140ad86bf0d860a0c4db82070ca6019407581ff04060bfc00e8ddd000900760ca812b01420b9403b814d020a03f423d83d701ae08b400b801d0f2604dc120840c803b0614271801d01021e3a00ec18d0326065409580a10056035c1eb815b070615841d8801d02c10196079812d00ca02e427180950ac102a623d83d7032a04ac05080d7045a005c0288185031a056c21b85ef0d7e1b0c1c082270046081c054833901e6030c09c864d060212e413e846d0efe0caa09cc12d0172139c26e846281531b0c35f8207044e194c0b38219015204e4022870e82cf0d640df86530d861afc10386c508f608b401588ef099e085443b810502ce202c3c181370f59059e13e810b82320012028c1950a76014206cc11b240d01660ca812b00b20282028c19502560284028805981b209940c9802b00b101460ca812b0142008c0c680d708f632fc085806f011a0ca40b382e511de08947e58359019201420b3c1950256194c050410b804604b40ca812b0142064c01582e5021501fe05c802280af0d647db402380462c340cf807e8047059c011805702e62b5c0028a8f03e20f74560416782ce008e0bc8b2900fe008c29c817482f714dc0ba402382f62c940b9807f0b4a00cc56b8b27000a1e6414e81951582008c547417380fe05ec2f18173032200120bec4a7026505ee59481798faa2c9401987d1164d05de255847080671ea409784ab006605e4385405182fa0142089c195005500ce019802a8193025c0578113019104d60a5802700de0d4c046403382f615f40bb81350b7e00cc002417b82f61bf43c28ee682fb108420b8f9e82f705dc38781798d1a00120bbc4ab005505d6002857b094e326a0b9cb2502cf1f6c59340238e6a20ac066815702c60d0c0118afc82c3111c33082b482bf10346f9840a822f1b6408b86f50dde40da0acc8d50c1a027c26f84430819054e3ed80a080fb0e341cb807c825f00ac049409b8c4e026a096c12d084604ba0a3c19f00f60d3c0f0814706960f2c1f5824306d20dac0c9831505ae039410c82110c0a07443b58026828f0d440a3414f804e02320a3c3d107d6067c1b4833303c201ea01cc03913b9050e324864e827f1a4c23541338b4614dc26d412f825e1084788412f883e04b60eb84271a4500d6253803481b72c645748727162102e605c8421039502e60e5841708463bf2035c0db00d60f0c05c412b80561b5c0c983948253024c3e680a28167032c14c80d080af065401580570fb6064c05941258b9604fa090c0cb019a034a08dc6030c121c3a08bc6dd0db21ba437c907a822302f423b91271b1d042e329805881f3173c04d40f7817a1a442548476800300040d7402b800200aa078c0010cad037e00082c481b700042e040d380022a5a068c0011591032e0008ade8193000459c40c780022f0a05fc001176102ee0008ba8817300045dc40b780022c52059c001194502c60008c2c815f000457940ab80022d02052c0011609028e0008b4c814300045a44097800229ea049c001169501fe0008b2280fb000461b407b80022ac203cc00117b101ae0008c6280af0004667400580020012028cf9d08363e8a025c57b0b8d010e65b87cd196901063d287a700cd00fe1ec828a807b0d9c7f14039847208ec11f8f22806b15ec01e40338d1a04843c8853d0f3900be0008bfa804b00045cc401b82ae0e4c3cc82ad123e01ea009c11900ce1934384400f817a1182004c3b901bd0006009801b00020094019835b0072064c0cc80af006a02ac03583a319a200240f8856b182e1ee4017864b04d601140f5803f0436133c097800f0b22037407984910b662334845873505d900fe0008013006600e401280af003600d4055800907461ee401f83b30ece3344017819900d615ac2c3819303ea155c2a8851f0256010424c849d1905010623382ec806b004c01980af0332064c000803906b6009400d80350746334400481f119da305c3dc802f0c9601140f580430436133c097800f0b22037402080f30ad612442d988cf10322f2c5498adb062e2c7a021c001002600cc01c8035001207c405783a30f7200fc1d9876700360094668802f182e33b42c38199032607d42ab85510b22147c09580410ad6010c16f817b104a206442884990861010e2b581550b66119c4678305150e2a144428a9c808302bc540879b023500d6012801b0d3500ce012801b0e9100be42087d310850096000801b002600e46b880af0382004c00080391ae2066425480250ca60dd4477868906b602bc08180450e1a18cc1ab801b0b22024c3ab8035019100960098001007235c400d87528003006c0008025168e1f4c5a140258036004c00085af004a35c40c98cd1178e) (ReplayFast.packedGroup 6 0x1a036c06d000d02b60568006816f05dc00340318062001a057cc9b000d02ae2f18006810f021c00340a985ea001a052c2d9000d023e047800681470bac00340a18b46001a04ec539000d026e29b8006812f15e400340938b4a001a048c5a7000d022e2df8006805315ec0034009801200a4003819f000e0014253811b000e1b5c04587d5026601d2045c1b70001022607d80068107067c003407b816602447874059832a001a02bc00705d6129404140458336001a01fcfbf011a3f1a01bc5bd000f022403d800707be00da003c007006f00a402c4007800e0d6401b812f00ae199c3298065007e066406b816f073a030421c809701aa0d14386837506e215dc35380450e421ebc0698639019501163c782fd0bc2042445c88191242209401f80f101462d8c05f89d1018d001e09780570cce194c05b835b0332025c1cc8577008a1e3c3ca87210f5e24643f988b9019214d4003404580ca194c38680570c62042c3ae8006806f022c01b80b706a6015c3298065028e187c022870d06ea07a4076878f0eca1b5201bc65300ca175c01b80290ee1022e049808b007e0e740d04093986a02da045c199016d020608280b51de101f6082902a802719343238209034e08d4009407781d607b202bc06511dd01461ba80ce807f064c05b803f008700a43e8811a807f044c04940398072412405c8ef8807302a403e8f06806b30543e88c1280570ec40ae4017a08a023481e400f833e001e0448035014a001c06880ab002e032c007836f01a60f340c78439012e05c40574017806a02941e58439015e0ab4055800f0ea2001c068802b01260e5c2cb8199002e037c06980f100721a9c0bf83c1064203146104039800a12a4386865300f500d60158093000e00d4044810f000a0664254819301a60f0c04b857702aa034410f80af072e1e640028735104a206448987e102d605a404e82c7059a1ebc03d8667069e00e201ac147019500ae0028d71011100a63de8000800f022400380048013010c0008009036e02840be80048013067c0504001823603e40078005094e00a401f874d000a178c0c885a5060615ec0008c9b06621484015819f00122c4c57d8a8d068e2c42004c7db001100ae5838a9916860d1c59d400996122a6c0048b45061a2cf2014c02900020c0c0a5802b006a015c0cf81cd00a2020458140518e6a20a442780cd0116014410f8275171e2a9a01ac303033e000403b80350117015c02880750e6a20ac0668157052e05b40b1830f1b8901de57d8abd15a60d0c1ee86a702ee2c1a01ac19f000200d403ac28d162500d6181819f039a000401a805781022b7201ac0cd0e6a20a44278035052e01460408ac6806b09e413a86a70d5e087c0bb8aca805700040408a9480531694002819b094e0cc40cf80010606052c0f8829d017a04443428697035a00c4145837106ce0dcc12a9127006a155c22291e505e618cc03f80e500520c640158043011615740778ad50fb62b8a014d09d00a200a2015c0cd1541003e07c811b0136034407380cb043e034c00080ab0056024c02b83cf087202bc090800f014a01d40444057816e015c05780cb0056024c10f80d3000202ac090800f014a0cec352405781960a5c0158093072e1e6410f80d30002055c03b80a1050e052c05280f102420874098805700f5039e00282e70111026e08d800503e2024c04d836706e60f3c05b891702a5026e00281f1013601ec0738394813703dc15281d9095208dc04d8b9a81f3046c0ca800507b604ac05081a303b212a407c411b82362c6c0918b53023a1f6c5a8411d814600142c2811c8247001405184a7026604760408b468237067c051411583f213fc155403d807a42aa056cd811aaa02b204ac0950435041605880b91ddd040e78d80b520e103f6786809120dd010e0408b42804b03f402187d5004903f667186251971037608d90a6819f1e5c3ca80cf0e19035e1cf843906e6245c00240d587320e5c53440cf8e2e0712061c04702bd02ee059808d20a101a606780b100d1008e29280228173109c01140b58846008a059c421004502c620f802281531074011408d8836008a03ec419004501e620b8022803710ec011400f877e006a003c00f000d00de2ee803680d7180c88d404f973e00aa017c099028900963128cde803300645d0400182f6466401280010112040c0024025853e02dc06880cb09820454353834301a500062d4829f113205ec046833d06b20d3405485d122960a9c260804f025e045414a878b0d7a0d9c1b98067004a01f4017806b0001009648b81a904b9000600083e51102422c0128735019500060008078815305ec0444095a24e01fa046c29506ce0dc408a817b11321d8c046878f01121744150408d8c5634e403386bd0111022e57d87db1611022603b80a0807308cc0c180388053022c044802880df01bc0a7401980220064046401f803e006406e40918852008a03bc6d700560e54015809300ee0f3c03d8091073a2252048c6d7025601dc03d802b053e0d6c0738091028e1a94189844f03fa079c013915501a204ac04a866d0166035204ac0bb01620f741af4091815e04ac03b807b053e052c0788c43070a039c1ad8199012e034c05580d1014a15dc2cf866d077e0ab423e8d7d046220947db891305aa31ea040c413004501de0158128802f)) (q (ReplayFast.packedGroup 6 0xa005c00d016600240068037000e002c3c5809d00261e0c00b80330f123c6c000c00701360274000400b806e001c3c1809d0f16004c00b80330f12026c00d81030003003c000801506b20d4c00580da801b001c3c5803700121c3c01b80070f160274004801300021e0c00b87bf01fa026c007912700663f2c0068011002a085406980191bda21bc048818a802717243874011806e001c3c5809b01a2004a003c037000e00240198653156a010c00480070ca6007a005c7d10041001e04d808300ea004400583e3000d007601f8079003900460048033004600dc04e808301b2011c00880150001008e0008083001200cc017401d819a00fa00bc07b20e602d478e4013813a004c04d8059004e0364004401380fe016404d806e8017002c00b400780ca001c03c80ce801701e4005401180ca0252005c0b32081001e03280cb205900160328039000a011c0088007102a031420686fb012e03ac387808b0126037400940078072019400280eb000e1e743048011001201440088065000e0014004870d0d4e03ac05280930236020c02c800b002a00661a980190fa22a6c0168b4480332a34589804915f5004e0088065022e09640348aca80230014008862b00723e240098065005202bc863806b215201da009c02900ca1bf404580eb0f3900460048065007200147c48029015e0164008806b010602dc0198045049600646a9874d0026046c00e87d1122a2a3200ec9151535004e01c800500ca3e24023807101ca0a440198083005202bc08d815115a9004601c800500d63e2403280110a9e04dc00980090e6208243854013802200e40028f8900261bf407585da802718ac01c80051f1200440498551005201948638ff4802300e400280071f11002e00280a10072002c0328089000a00e402380450022038c0364011896e0402005c0070181001601c8065000a03cc026800b23920072005c065000a03cc01c804d004a02f406181fb00b202bc5f38011004600ac005800911de1c2c35380130a06046c3e880f48027019401c800501e607ec38586a717ce030c05780590026091c08d87d1153600b60248b088057019400e40259eae0072011c0090072019400280f303f623bc00fc083154d004602580831626012c032800501e600e40fd8be7018602bc041802511de00d2005c065010201f2002c03900ca0074301802d01c20164041800b000a004490381d500120294055811b003e008c59e87d11621007e58987d116890046002803d00be0164015801f008a00e40028011080e025c01884b91aa6047c39884f28063019401c8059005a002c00280110106038400e81050062014c01e804100aa00ac30180670c5e013c10880091a262a8454f8aa7010e03a408d404f8072180c03382090c5e1a74027897d0c96078c1ae4055807a015400240418072101c1cd8d530082015633e80088083019400e8ff90286002201ec065000a038404b80d48057020c02c804501c200b4032801d001600e400280310022014c203860306ca0adc02b919b01fe21ac015880f0082029c01e839a8083004402c80e100ca00740058039000a00c4029840706ca015c07f8041233621ac0308055014a0022030c00500bf1a44004405580ca001400e82090249010603280e1003a00e402c800b000a101c1b280310022014c02b80ff233621ac02a402b8c5e0a04142804103da1b6c09f802a80af12ec032801d020e0dc41bc82bf051e18bc02ac1ed02320022029c0970072180c039814b22aa05240ee84bb09e6014c31781e10caa091c02b40538f0e0e82008c09701c2019400e803900b2002c00280310c5a0044039814b22aa05240ee83d1065e12ec14784f3045e027a008c065003a016400280e10106004400f8009014a02ac08d802f8ca6005655a87d1154d004601c8065005a002c002840706ca00740708031020a020c004870b0d2202e40588ee30a022c4c5638653171d002e01c8065003a180c07080590142014c04b80a9017e12dc3168073008201542b0809900160054008840722de0cb4197802e802b028404b84b70ac20264039813d02b20054056405380ca00740508039000e2112025c065011100b60028065003a00b4070803100ca3c1c2418f148063019401886fd0f3a028a018c62b005200e43018065011e02bc23c84430d9500b60048065016a038400e805f005a194c03280390062035c40a403180ca02d48158f3720ca08fc12c8a9e805b1b5c0328f37005a40ac01c804b0dfa419c029808512e2402c03082050b62207c8358031022a1efc60a406180ca000c815803920860f8c154885721aa463c0da906923360182029c0650dfa419c36b902b0072205402986911ff20804105900b20860f8c311408f80ca18ac32e88f500ce024c047800710f1035e01480d58f3a022a053c065020a02c400180b91e1a3bac0538f0a8187025c014922080e301c48e5403981860194075803881870194061800481a7085410d8353098d03461a9847a80cb019400440bb817601e4059905e819f40840599024819b02cc7e140cb811a408205dc0bb20e10326839808d20a5031e0469006818b2114086801c818700a423a8551011500e601c80b10072030c03c8efa818702d401c406180063e8416890428097028404480a300c1001e02580068183030c00340bf99ce) (q (ReplayFast.packedGroup 2 0x4003878b001600dc03f800301ca12147b84001800e1e2c005803700121e2405d80330f0600040644003806e001c005878b00fe02cc065808d0c361e2405d85ed00121b5c31e88df11ba4354369800d018e017420780031f390036003878b006e1e0c064807f0136016c031801d1eda060409a40038076) (ReplayFast.packedGroup 0 0x2800100f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36022 : (runProg 6 (evenMask 217) (s36022,get4 s36022 0) p36022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h35 h39 h64 h72 h76 h80 h88 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s36022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7570 u88 88),(R u1 Z3 1)⟩,⟨Z1019,Z4498,Z1019,Z1019⟩,⟨(R Z1736 u33 33),(R Z5372 u20 20),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2550 113),Z6390,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3614,Z7846,(R (R Z164 u8 8) u20 20)⟩,⟨Z1186,(R (R Z4920 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u39 (R u35 Z1982 35) 39),(R Z5608 u100 100),(R u39 (R u35 Z1982 35) 39),(R u39 (R u35 Z1982 35) 39)⟩,⟨Z2768,Z6554,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z3852,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R (R Z4995 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u35 Z2198 35),Z5962,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2872,Z6844,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z755 80),Z4212,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),(R Z5148 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6142,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3087 124),Z7177,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R Z7644 u88 88),(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),Z4552,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u35 Z1824 35),Z5418,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6430,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z256,Z3671,Z256,Z256⟩,⟨(R Z1223 u20 20),(R (R (R Z4938 u12 12) u20 20) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2042,(R Z5710 u100 100),Z2042,Z2042⟩,⟨Z2784,Z6624,Z2784,Z2784⟩⟩,⟨⟨(R Z507 u76 76),Z3882,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1386,(R (R (R Z5015 u12 12) u76 76) u100 100),Z1386,Z1386⟩,⟨Z2242,Z6004,Z2242,Z2242⟩,⟨Z2946,Z6887,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4306 u20 20),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1529 93),Z5216,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z6190,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7265,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z7691,(R u65 Z62 65)⟩,⟨Z1114,Z4660,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5474,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6472 u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z292,Z3733,Z292,Z292⟩,⟨Z1304,(R (R (R Z4956 u12 12) u76 76) u100 100),Z1304,Z1304⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨Z2818,Z6674,Z2818,Z2818⟩⟩,⟨⟨Z556,(R (R Z4070 u12 12) u76 76),Z556,Z556⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5042 u12 12) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2307 45),Z6048,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z2987 124),Z7042,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z924,Z4352,Z924,Z924⟩,⟨(R u29 Z1566 29),(R Z5273 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6244,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z7355,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,Z7761,(R u1 Z99 1)⟩,⟨Z1148,Z4730,Z1148,Z1148⟩,⟨Z1956,Z5535,Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z6514,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3795,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1335,(R (R Z4975 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2171,Z5859,Z2171,Z2171⟩,⟨Z2846,Z6766,Z2846,Z2846⟩⟩,⟨⟨Z671,(R (R Z4106 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1474 29),(R Z5077 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3030 124),Z7100,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z967,Z4426,Z967,Z967⟩,⟨(R u64 Z1621 64),(R Z5328 u20 20),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2517 113),Z6350,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7512,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z7590,(R u1 Z12 1)⟩,⟨Z1029,Z4510,Z1029,Z1029⟩,⟨(R Z1759 u100 100),(R (R Z5378 u20 20) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2554 113),(R Z6402 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3619,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1193,(R (R Z4924 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u39 (R u35 Z1990 35) 39),Z5624,(R u39 (R u35 Z1990 35) 39),(R u39 (R u35 Z1990 35) 39)⟩,⟨Z2772,Z6562,Z2772,Z2772⟩⟩,⟨⟨Z459,Z3857,Z459,Z459⟩,⟨Z1363,(R (R Z5000 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2205,Z5974,Z2205,Z2205⟩,⟨(R Z2889 u88 88),Z6857,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z768,(R Z4260 u20 20),Z768,Z768⟩,⟨(R u29 Z1502 29),Z5161,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6154,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3094 124),Z7205,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R Z7648 u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z4568 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u35 Z1828 35),Z5434,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6440,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3679,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R (R Z4942 u12 12) u20 20) u76 76) u100 100),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u72 Z2072 72),(R Z5716 u100 100),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u39 Z2790 39),Z6636,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R Z511 u76 76),Z3886,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1400,(R (R (R Z5020 u12 12) u76 76) u100 100),Z1400,Z1400⟩,⟨Z2253,Z6012,Z2253,Z2253⟩,⟨(R Z2967 u60 60),Z6956,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4313,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z5242,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z6202,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3158,Z7285,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,Z7741,(R u65 Z66 65)⟩,⟨Z1119,Z4688,Z1119,Z1119⟩,⟨Z1924,Z5480,Z1924,Z1924⟩,⟨Z2661,(R Z6480 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u39 Z315 39),Z3741,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1315,(R (R Z4961 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2150,(R Z5770 u100 100),Z2150,Z2150⟩,⟨Z2831,Z6681,Z2831,Z2831⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4078 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5047 u12 12) u76 76),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R Z6056 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,(R Z7083 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z930,Z4364,Z930,Z930⟩,⟨(R u93 Z1580 93),Z5312,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6250,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨(R Z3261 u128 128),Z7375,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3581,Z7800,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1155,(R (R Z4906 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1966,(R Z5545 u100 100),Z1966,Z1966⟩,⟨Z2742,Z6522,Z2742,Z2742⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3809,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1344,(R (R Z4980 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2178,Z5868,Z2178,Z2178⟩,⟨Z2850,Z6799,Z2850,Z2850⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4116 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5092 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6106,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3034 124),(R Z7113 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z971,Z4450,Z971,Z971⟩,⟨(R u80 Z1644 80),(R Z5334 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2522,Z6358,Z2522,Z2522⟩,⟨Z3325,Z7524,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7614,(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),Z4532,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1763,(R Z5386 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6410,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R Z4928 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z5648,Z2030,Z2030⟩,⟨Z2776,Z6606,Z2776,Z2776⟩⟩,⟨⟨Z476,Z3873,Z476,Z476⟩,⟨Z1369,(R (R Z5005 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2225,(R Z5984 u88 88),Z2225,Z2225⟩,⟨Z2893,Z6863,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z807 80),(R Z4266 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1506 29),(R Z5194 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6164,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7225,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R Z7663 u88 88),(R u1 Z38 1)⟩,⟨Z1091,Z4604,Z1091,Z1091⟩,⟨Z1832,Z5441,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z6452 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3688,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1261 29),(R (R (R Z4947 u12 12) u20 20) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),Z5723,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2801 39),Z6654,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z528,(R (R Z4052 u12 12) u76 76),Z528,Z528⟩,⟨Z1407,(R (R Z5025 u12 12) u76 76),Z1407,Z1407⟩,⟨(R (R Z2268 u12 12) u60 60),Z6020,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z2975 124),(R Z6979 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z883,Z4326,Z883,Z883⟩,⟨Z1552,Z5253,Z1552,Z1552⟩,⟨(R u64 Z2452 64),Z6210,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3202,Z7318,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z7745,(R u65 Z70 65)⟩,⟨Z1139,Z4702,Z1139,Z1139⟩,⟨Z1940,Z5504,Z1940,Z1940⟩,⟨(R u124 Z2669 124),(R Z6488 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z329 72),Z3763,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1321,(R (R Z4966 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2156,(R Z5782 u100 100),Z2156,Z2156⟩,⟨(R Z2837 u103 103),Z6690,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z564,(R (R Z4086 u12 12) u76 76),Z564,Z564⟩,⟨(R u124 Z1446 124),(R (R Z5053 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z6070,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,Z7088,Z3018,Z3018⟩⟩,⟨⟨Z934,(R Z4381 u100 100),Z934,Z934⟩,⟨(R u93 Z1590 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3268 64),Z7499,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7805,(R u65 Z117 65)⟩,⟨Z1165,(R (R Z4910 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1970,Z5568,Z1970,Z1970⟩,⟨Z2753,Z6538,Z2753,Z2753⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3817,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1350,(R (R Z4985 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2184,Z5899,Z2184,Z2184⟩,⟨(R u64 Z2855 64),(R Z6822 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 Z710 80),Z4136,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1489 93),Z5104,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R Z6122 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3042,Z7131,Z3042,Z3042⟩⟩,⟨⟨Z981,Z4462,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5347 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6370,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3335,Z7540,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7636 u88 88),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),Z4540,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1820 35),(R Z5410 u20 20),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u49 Z2577 49),Z6422,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,(R (R Z4933 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u39 Z2035 39),Z5662,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2780,Z6616,Z2780,Z2780⟩⟩,⟨⟨Z495,Z3878,Z495,Z495⟩,⟨Z1380,(R (R Z5010 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2238,Z5992,Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6867,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4288 u20 20),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1510 29),(R Z5203 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),Z6182,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7235 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R Z7679 u88 88),(R u1 Z42 1)⟩,⟨Z1107,Z4616,Z1107,Z1107⟩,⟨Z1836,Z5460,Z1836,Z1836⟩,⟨Z2628,(R Z6464 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z287 72),Z3719,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1287 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5742,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2807 39),Z6662,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z550,(R (R (R Z4060 u12 12) u20 20) u76 76),Z550,Z550⟩,⟨Z1411,(R (R Z5037 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u124 Z2280 124),Z6034,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2983 124),Z7011,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4334,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),Z5263,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2474 80),Z6222,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3208 u128 128),(R Z7335 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7750,(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),Z4714,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1947,(R Z5522 u100 100),Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z6504,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1327,(R (R Z4970 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2161,Z5803,Z2161,Z2161⟩,⟨Z2841,Z6737,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4098 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1454 124),Z5068,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3025,Z7092,Z3025,Z3025⟩⟩,⟨⟨(R Z957 u20 20),Z4404,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1594 93),(R Z5322 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z6280,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3278 64),(R Z7505 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3595,Z7825,(R Z139 u99 99)⟩,⟨Z1171,(R (R Z4915 u12 12) u76 76),Z1171,Z1171⟩,⟨Z1974,Z5602,Z1974,Z1974⟩,⟨Z2760,Z6546,Z2760,Z2760⟩⟩,⟨⟨(R u1 Z415 1),Z3843,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1354,(R (R Z4990 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2188,Z5954,Z2188,Z2188⟩,⟨Z2859,Z6840,Z2859,Z2859⟩⟩,⟨⟨(R Z746 u16 16),Z4188,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5138 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6130,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3080 124),Z7154,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z986,(R Z4476 u100 100),Z986,Z986⟩,⟨Z1730,(R Z5366 u20 20),Z1730,Z1730⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,Z7544,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7571 u88 88),(R u1 Z4 1)⟩,⟨Z1023,Z4500,Z1023,Z1023⟩,⟨(R Z1737 u33 33),(R (R Z5373 u20 20) u100 100),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2551 113),Z6392,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3615,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1187,(R (R (R Z4921 u12 12) u20 20) u76 76),Z1187,Z1187⟩,⟨(R u39 (R u35 Z1983 35) 39),(R Z5613 u100 100),(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,⟨Z2769,Z6556,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R (R Z4996 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2199,Z5964,Z2199,Z2199⟩,⟨Z2878,Z6845,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z756 80),(R Z4254 u20 20),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1499 93),(R Z5150 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6146,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3088 124),Z7185,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7645 u88 88),(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),(R Z4553 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u35 Z1825 35),Z5422,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 Z2588 49),Z6432,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z266,Z3672,Z266,Z266⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z4939 u12 12) u20 20) u76 76),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2044,(R Z5712 u100 100),Z2044,Z2044⟩,⟨Z2785,Z6630,Z2785,Z2785⟩⟩,⟨⟨(R Z508 u76 76),Z3883,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1394,(R (R (R Z5016 u12 12) u76 76) u100 100),Z1394,Z1394⟩,⟨Z2243,Z6006,Z2243,Z2243⟩,⟨Z2953,Z6948,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4308 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z5231,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z6192,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7266,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z7705,(R u65 Z63 65)⟩,⟨Z1116,Z4672,Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z5476,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6474 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z298,Z3735,Z298,Z298⟩,⟨Z1307,(R (R Z4957 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2144,Z5749,Z2144,Z2144⟩,⟨Z2820,Z6676,Z2820,Z2820⟩⟩,⟨⟨Z557,(R (R Z4072 u12 12) u76 76),Z557,Z557⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R Z5043 u12 12) u76 76),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 Z2312 45),Z6050,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2988 124),Z7054,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z925,Z4354,Z925,Z925⟩,⟨(R u29 Z1567 29),Z5298,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),(R Z6246 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3258 u128 128),Z7356,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7797,(R u1 Z100 1)⟩,⟨Z1149,Z4732,Z1149,Z1149⟩,⟨Z1957,Z5537,Z1957,Z1957⟩,⟨(R u113 Z2720 113),Z6516,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3797,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1336,(R (R Z4977 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2173,Z5862,Z2173,Z2173⟩,⟨Z2847,Z6771,Z2847,Z2847⟩⟩,⟨⟨Z688,(R (R Z4108 u12 12) u76 76),Z688,Z688⟩,⟨(R u29 Z1477 29),(R (R Z5078 u20 20) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨(R u124 Z3031 124),(R Z7107 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z968,Z4428,Z968,Z968⟩,⟨(R u64 Z1624 64),(R Z5329 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2518 113),Z6352,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,Z7514,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3385,Z7605,(R (R u1 Z18 1) u33 33)⟩,⟨Z1030,Z4512,Z1030,Z1030⟩,⟨(R Z1760 u100 100),(R (R Z5380 u20 20) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2555 113),(R Z6404 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3620,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1194,(R (R Z4925 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u39 (R u35 Z1995 35) 39),Z5637,(R u39 (R u35 Z1995 35) 39),(R u39 (R u35 Z1995 35) 39)⟩,⟨Z2773,Z6564,Z2773,Z2773⟩⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨Z1364,(R (R Z5001 u12 12) u76 76),Z1364,Z1364⟩,⟨(R u35 Z2206 35),Z5978,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6858,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z776,(R Z4261 u20 20),Z776,Z776⟩,⟨(R u29 Z1503 29),Z5163,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z6156,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3098 124),Z7207,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R Z7660 u88 88),Z35⟩,⟨(R u93 Z1077 93),(R Z4576 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,Z5436,Z1829,Z1829⟩,⟨(R u113 Z2602 113),Z6442,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3680,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1254,Z1254⟩,⟨(R u72 Z2076 72),Z5718,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u39 Z2795 39),Z6638,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,⟨Z1402,(R (R Z5022 u12 12) u76 76),Z1402,Z1402⟩,⟨(R (R Z2265 u12 12) u60 60),Z6014,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z2968 u60 60),(R Z6971 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5243,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6203,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3169 64),Z7307,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,Z7742,(R u65 Z67 65)⟩,⟨Z1120,Z4692,Z1120,Z1120⟩,⟨Z1931,Z5490,Z1931,Z1931⟩,⟨(R u124 Z2663 124),(R Z6482 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z317,Z3756,Z317,Z317⟩,⟨Z1316,(R (R Z4962 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2151,(R Z5773 u100 100),Z2151,Z2151⟩,⟨(R Z2834 u103 103),Z6682,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4080 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1440,(R (R Z5049 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6058,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2997,Z7084,Z2997,Z2997⟩⟩,⟨⟨Z931,Z4374,Z931,Z931⟩,⟨(R u93 Z1581 93),(R Z5313 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6252,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z7390,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3582,Z7801,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1158,(R (R Z4907 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1967,(R Z5547 u100 100),Z1967,Z1967⟩,⟨Z2748,Z6524,Z2748,Z2748⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3811,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1347,(R (R (R Z4981 u12 12) u76 76) u100 100),Z1347,Z1347⟩,⟨Z2179,Z5871,Z2179,Z2179⟩,⟨(R u64 Z2851 64),Z6810,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4118 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),Z5093,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6114,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3035 124),(R Z7116 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z972,Z4452,Z972,Z972⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5335 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2523 49),Z6360,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,Z7525,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z7625,(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),Z4534,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 (R u35 Z1770 35) 39),(R Z5406 u20 20),(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨Z2574,Z6412,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R (R Z4930 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2031 39),Z5649,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2777,Z6608,Z2777,Z2777⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1370,(R (R Z5006 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2234,Z5986,Z2234,Z2234⟩,⟨(R u49 Z2895 49),Z6864,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4272 u20 20),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1507 29),(R Z5197 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z6170,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3102 124),(R Z7227 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R Z7668 u88 88),(R u1 Z39 1)⟩,⟨Z1095,Z4606,Z1095,Z1095⟩,⟨Z1833,Z5442,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z6454 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3708,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1266 29),(R (R (R Z4948 u12 12) u20 20) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2089 45),Z5734,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2802,Z6656,Z2802,Z2802⟩⟩,⟨⟨Z531,(R (R Z4054 u12 12) u76 76),Z531,Z531⟩,⟨Z1408,(R (R Z5027 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2269,Z6022,Z2269,Z2269⟩,⟨(R u124 Z2976 124),Z6987,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z900,(R Z4330 u100 100),Z900,Z900⟩,⟨Z1553,Z5256,Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z6212,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3205 u128 128),(R Z7320 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,Z7746,(R u65 Z71 65)⟩,⟨Z1140,Z4704,Z1140,Z1140⟩,⟨Z1943,Z5505,Z1943,Z1943⟩,⟨(R u124 Z2672 124),Z6494,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u72 Z331 72),Z3764,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1322,(R (R Z4967 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2157,(R Z5785 u100 100),Z2157,Z2157⟩,⟨(R Z2838 u103 103),Z6694,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z618,(R (R Z4088 u12 12) u76 76),Z618,Z618⟩,⟨(R u124 Z1448 124),(R (R Z5056 u12 12) u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2320 109),Z6074,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3020 u60 60),Z7089,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z936,(R Z4384 u100 100),Z936,Z936⟩,⟨(R u93 Z1591 93),(R Z5318 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3272 64),(R Z7501 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,Z7806,(R u65 Z125 65)⟩,⟨Z1167,(R (R (R Z4911 u12 12) u76 76) u100 100),Z1167,Z1167⟩,⟨Z1971,Z5580,Z1971,Z1971⟩,⟨Z2754,Z6540,Z2754,Z2754⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3818,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1351,(R (R Z4986 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2185,Z5931,Z2185,Z2185⟩,⟨Z2856,Z6829,Z2856,Z2856⟩⟩,⟨⟨Z722,Z4142,Z722,Z722⟩,⟨(R u93 Z1490 93),Z5111,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6124 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,Z7145,Z3043,Z3043⟩⟩,⟨⟨Z983,Z4466,Z983,Z983⟩,⟨Z1712,(R Z5352 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6371,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R Z7638 u88 88),(R u65 Z26 65)⟩,⟨(R Z1041 u88 88),Z4546,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u35 Z1821 35),(R Z5411 u20 20),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6424,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z244,Z3647,Z244,Z244⟩,⟨Z1210,(R (R Z4935 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u39 Z2036 39),(R Z5667 u100 100),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2781,Z6618,Z2781,Z2781⟩⟩,⟨⟨Z502,Z3879,Z502,Z502⟩,⟨Z1381,(R (R Z5011 u12 12) u76 76),Z1381,Z1381⟩,⟨(R Z2239 u99 99),Z5998,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2934 113),Z6871,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4294 u20 20),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1526,(R Z5204 u20 20),Z1526,Z1526⟩,⟨(R u45 Z2395 45),Z6184,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7246,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R Z7680 u88 88),(R u1 Z43 1)⟩,⟨Z1108,Z4618,Z1108,Z1108⟩,⟨Z1837,(R Z5464 u100 100),Z1837,Z1837⟩,⟨(R Z2649 u60 60),(R Z6466 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u72 Z288 72),Z3725,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1292 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z5743,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2809,Z6664,Z2809,Z2809⟩⟩,⟨⟨Z551,(R (R Z4062 u12 12) u76 76),Z551,Z551⟩,⟨Z1412,(R (R Z5038 u12 12) u76 76),Z1412,Z1412⟩,⟨(R (R Z2290 u76 76) u100 100),Z6035,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 Z2984 124),Z7017,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z920,Z4336,Z920,Z920⟩,⟨(R u29 Z1557 29),Z5264,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2476 80),Z6224,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3209,(R Z7338 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,Z7751,(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),Z4716,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1948,Z5526,Z1948,Z1948⟩,⟨Z2705,Z6508,Z2705,Z2705⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨Z1328,(R (R Z4972 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2162,Z5805,Z2162,Z2162⟩,⟨(R u64 Z2842 64),Z6754,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4100 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1457 124),Z5069,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2324 109),Z6084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3026 124),Z7093,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4406,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1595 93),(R Z5323 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),Z6284,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3279 64),(R Z7507 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z7833,Z141⟩,⟨Z1172,(R (R Z4916 u12 12) u76 76),Z1172,Z1172⟩,⟨Z1975,Z5604,Z1975,Z1975⟩,⟨Z2762,Z6548,Z2762,Z2762⟩⟩,⟨⟨Z429,Z3847,Z429,Z429⟩,⟨Z1355,(R (R Z4991 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,⟨(R u64 Z2860 64),Z6841,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4190 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),Z5139,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6132,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3081 124),Z7165,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z988,Z4486,Z988,Z988⟩,⟨(R Z1733 u33 33),(R Z5368 u20 20),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2531 49),Z6382,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3353,Z7547,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R Z7576 u88 88),(R u1 Z5 1)⟩,⟨Z1024,Z4506,Z1024,Z1024⟩,⟨Z1755,(R (R Z5375 u20 20) u100 100),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6394,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3616,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1191,(R (R Z4922 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u39 (R u35 Z1984 35) 39),(R Z5616 u100 100),(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,⟨Z2770,Z6558,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),Z3855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R (R Z4997 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u35 Z2203 35),Z5966,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R Z2887 u128 128),Z6846,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4256 u20 20),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1500,(R Z5156 u100 100),Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6148,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3092 124),Z7186,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R Z7646 u88 88),(R u65 Z31 65)⟩,⟨(R u29 Z1062 29),(R Z4556 u100 100),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨(R u35 Z1826 35),Z5425,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6434,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z267,Z3674,Z267,Z267⟩,⟨(R Z1225 u8 8),(R (R (R Z4940 u12 12) u20 20) u76 76),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2070,(R Z5713 u100 100),Z2070,Z2070⟩,⟨Z2786,Z6632,Z2786,Z2786⟩⟩,⟨⟨(R Z509 u76 76),Z3884,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1395,(R (R (R Z5017 u12 12) u76 76) u100 100),Z1395,Z1395⟩,⟨Z2244,Z6008,Z2244,Z2244⟩,⟨Z2964,Z6951,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4310 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5234,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6194,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7272,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,Z7706,(R u65 Z64 65)⟩,⟨Z1117,Z4676,Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5477,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6476 u88 88),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨Z1309,(R (R Z4959 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨Z2822,Z6678,Z2822,Z2822⟩⟩,⟨⟨Z558,(R (R Z4074 u12 12) u76 76),Z558,Z558⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5045 u12 12) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6052,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,(R Z7056 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z926,Z4356,Z926,Z926⟩,⟨(R u29 Z1568 29),Z5301,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),(R Z6247 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3259 u128 128),Z7370,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3574,Z7798,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1153,(R (R Z4904 u12 12) u76 76),Z1153,Z1153⟩,⟨Z1962,Z5538,Z1962,Z1962⟩,⟨Z2731,Z6518,Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3799,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1341,(R (R Z4978 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2176,Z5864,Z2176,Z2176⟩,⟨(R u64 Z2848 64),Z6796,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z689,(R (R Z4113 u12 12) u76 76),Z689,Z689⟩,⟨(R u29 Z1483 29),(R Z5079 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6094,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3032 124),(R Z7110 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z969,(R Z4432 u100 100),Z969,Z969⟩,⟨(R Z1627 u16 16),(R (R Z5330 u20 20) u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2519 113),(R Z6354 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,Z7517,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3405,Z7607,(R u65 Z19 65)⟩,⟨Z1031,(R Z4516 u100 100),Z1031,Z1031⟩,⟨(R Z1761 u100 100),(R (R Z5381 u20 20) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2556 113),Z6406,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3632,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1195 u88 88),(R (R Z4926 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 (R u35 Z1996 35) 39),Z5638,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,⟨Z2774,Z6602,Z2774,Z2774⟩⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,⟨Z1367,(R (R (R Z5002 u12 12) u76 76) u100 100),Z1367,Z1367⟩,⟨(R u35 Z2209 35),Z5980,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6859,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4262 u20 20),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1504 29),Z5176,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z6158,Z2382,Z2382⟩,⟨(R (R u124 Z3099 124) u128 128),Z7216,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R Z7661 u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z4584 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z5438,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6444,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3682,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1255 29),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5719,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2796,Z6640,Z2796,Z2796⟩⟩,⟨⟨Z524,(R (R Z4049 u12 12) u76 76),Z524,Z524⟩,⟨Z1405,(R (R Z5023 u12 12) u76 76),Z1405,Z1405⟩,⟨(R (R Z2266 u12 12) u60 60),Z6016,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2970 u60 60),(R Z6974 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4316,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5245,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z6204,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3171 64),Z7312,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,Z7743,(R u65 Z68 65)⟩,⟨Z1121,Z4694,Z1121,Z1121⟩,⟨Z1936,Z5493,Z1936,Z1936⟩,⟨(R u124 Z2665 124),(R Z6484 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u39 Z320 39),Z3758,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1317,(R (R Z4964 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2152,(R Z5774 u100 100),Z2152,Z2152⟩,⟨Z2835,Z6683,Z2835,Z2835⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4082 u12 12) u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u124 Z1443 124),(R (R Z5050 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨Z932,Z4378,Z932,Z932⟩,⟨(R u93 Z1582 93),(R Z5314 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6256,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3266 64),Z7493,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,Z7803,(R u65 Z115 65)⟩,⟨Z1160,(R (R Z4908 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1968,(R Z5550 u100 100),Z1968,Z1968⟩,⟨Z2749,Z6526,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z392 72),Z3813,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1348,(R (R Z4982 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2182,Z5875,Z2182,Z2182⟩,⟨Z2853,(R Z6819 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z696,(R (R Z4120 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1487 93),Z5097,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6118,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3037,Z7129,Z3037,Z3037⟩⟩,⟨⟨Z979,Z4454,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5336 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7528,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R Z7633 u88 88),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),Z4536,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5407 u20 20),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨Z2575,Z6418,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R (R Z4931 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2032 39),Z5652,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2778,Z6610,Z2778,Z2778⟩⟩,⟨⟨(R Z483 u12 12),Z3875,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1374,(R (R Z5007 u12 12) u76 76),Z1374,Z1374⟩,⟨(R Z2236 u99 99),Z5988,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u49 Z2902 49),Z6865,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4274 u20 20) u100 100),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5198 u20 20) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6172,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7233 u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R Z7669 u88 88),(R u1 Z40 1)⟩,⟨Z1096,Z4608,Z1096,Z1096⟩,⟨Z1834,(R Z5454 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z6456 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3710,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1281 93),(R (R (R Z4950 u12 12) u20 20) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2090 45),Z5739,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u39 Z2804 39),Z6658,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4056 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1409,(R (R Z5028 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u124 Z2271 124),Z6024,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2978,Z6993,Z2978,Z2978⟩⟩,⟨⟨(R Z904 u20 20),(R Z4332 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),Z5261,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2468 80),Z6214,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3206 u128 128),Z7321,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3545,Z7748,Z87⟩,⟨(R Z1142 u88 88),Z4706,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1945,Z5516,Z1945,Z1945⟩,⟨(R Z2677 u100 100),Z6496,(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u72 Z332 72),Z3765,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1323,(R (R Z4968 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2159,(R Z5788 u100 100),Z2159,Z2159⟩,⟨(R Z2839 u103 103),Z6704,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4094 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,(R Z5057 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3021 u60 60),Z7090,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z953,Z4386,Z953,Z953⟩,⟨(R u93 Z1592 93),(R Z5320 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6274,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3273 64),(R Z7502 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,Z7808,(R u65 Z126 65)⟩,⟨Z1169,(R (R Z4912 u12 12) u76 76),Z1169,Z1169⟩,⟨Z1972,Z5592,Z1972,Z1972⟩,⟨Z2756,Z6542,Z2756,Z2756⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1352,(R (R Z4987 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2186,Z5935,Z2186,Z2186⟩,⟨(R u64 Z2857 64),Z6832,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z724,(R Z4152 u100 100),Z724,Z724⟩,⟨(R u93 Z1491 93),Z5123,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6126,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3044,Z7147,Z3044,Z3044⟩⟩,⟨⟨Z984,Z4468,Z984,Z984⟩,⟨Z1723,(R Z5358 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6372,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,Z7542,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R Z7639 u88 88),(R u65 Z27 65)⟩,⟨Z1042,Z4548,Z1042,Z1042⟩,⟨(R u35 Z1822 35),(R Z5413 u20 20),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z1216,(R (R Z4936 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u39 Z2038 39),Z5694,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2782,Z6620,Z2782,Z2782⟩⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,⟨Z1382,(R (R (R Z5012 u12 12) u76 76) u100 100),Z1382,Z1382⟩,⟨(R Z2240 u99 99),Z6000,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2939 113),Z6872,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4296 u20 20),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1527 93),(R Z5206 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6186 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7249,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z7689,(R u1 Z44 1)⟩,⟨Z1109,Z4652,Z1109,Z1109⟩,⟨Z1838,(R Z5466 u100 100),Z1838,Z1838⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6468 u88 88),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z289 72),Z3729,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1293 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z5745,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,Z6666,Z2815,Z2815⟩⟩,⟨⟨Z554,(R (R Z4064 u12 12) u76 76),Z554,Z554⟩,⟨Z1413,(R (R Z5040 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z6038,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2985 124),Z7029,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z921,Z4346,Z921,Z921⟩,⟨(R u29 Z1564 29),Z5266,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2479 80),Z6228,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3211,(R Z7341 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z7752,(R u1 Z91 1)⟩,⟨Z1146,Z4718,Z1146,Z1146⟩,⟨Z1949,Z5528,Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z6510,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3793,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1329,(R (R Z4973 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2164,Z5806,Z2164,Z2164⟩,⟨Z2844,Z6756,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4102 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1460 u76 76),(R Z5074 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3028 124),(R Z7095 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4416,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1604,(R Z5325 u20 20),Z1604,Z1604⟩,⟨(R u113 Z2515 113),Z6286,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3280 64),(R Z7508 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3601,Z7835,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1173,(R (R Z4917 u12 12) u76 76),Z1173,Z1173⟩,⟨Z1976,Z5606,Z1976,Z1976⟩,⟨Z2763,Z6550,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z4992 u12 12) u76 76) u100 100),Z1356,Z1356⟩,⟨(R u35 Z2191 35),Z5958,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2867,Z6842,Z2867,Z2867⟩⟩,⟨⟨(R Z748 u16 16),Z4194,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1495 93),Z5141,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6138,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3082 124),Z7174,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z1017,Z4490,Z1017,Z1017⟩,⟨(R Z1734 u33 33),(R Z5369 u20 20),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2532 49),Z6384,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3355,Z7559,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,Z7589,(R u1 Z6 1)⟩,⟨Z1025,Z4508,Z1025,Z1025⟩,⟨Z1756,(R (R Z5377 u20 20) u100 100),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6396,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3618,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1192,(R (R Z4923 u12 12) u76 76),Z1192,Z1192⟩,⟨(R u39 Z1987 39),Z5621,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2771,Z6560,Z2771,Z2771⟩⟩,⟨⟨Z455,Z3856,Z455,Z455⟩,⟨Z1362,(R (R Z4998 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u35 Z2204 35),Z5968,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6856,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z767,(R Z4258 u20 20),Z767,Z767⟩,⟨(R u29 Z1501 29),Z5158,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6150,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3093 124),Z7202,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R Z7647 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R Z4564 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 Z1827 35),Z5427,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u49 Z2590 49),Z6436,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3675,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R Z4941 u12 12) u20 20) u76 76),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u72 Z2071 72),(R Z5715 u100 100),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2787,Z6634,Z2787,Z2787⟩⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,⟨Z1396,(R (R (R Z5019 u12 12) u76 76) u100 100),Z1396,Z1396⟩,⟨Z2247,Z6010,Z2247,Z2247⟩,⟨Z2965,Z6952,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4312 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),Z5236,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6196,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7273,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,Z7725,(R u65 Z65 65)⟩,⟨Z1118,Z4680,Z1118,Z1118⟩,⟨(R Z1920 u103 103),Z5479,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2659 124),(R Z6478 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z314,Z3739,Z314,Z314⟩,⟨Z1310,(R (R Z4960 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2146,(R Z5760 u100 100),Z2146,Z2146⟩,⟨Z2828,Z6680,Z2828,Z2828⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4076 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5046 u12 12) u76 76),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z6054 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z7082,Z2990,Z2990⟩⟩,⟨⟨Z927,Z4362,Z927,Z927⟩,⟨(R u29 Z1569 29),Z5302,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2495 49),(R Z6248 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3260 u128 128),Z7371,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7799,(R u1 Z102 1)⟩,⟨Z1154,(R (R (R Z4905 u12 12) u20 20) u76 76),Z1154,Z1154⟩,⟨Z1963,Z5541,Z1963,Z1963⟩,⟨Z2734,Z6520,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z386 72),Z3800,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1342,(R (R Z4979 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2177,Z5865,Z2177,Z2177⟩,⟨(R u64 Z2849 64),Z6798,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4114 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),Z5088,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3033 124),(R Z7111 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z970,Z4442,Z970,Z970⟩,⟨(R u80 Z1638 80),(R Z5333 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2521 113),(R Z6356 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,Z7523,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7608,(R u65 Z20 65)⟩,⟨Z1035,Z4520,Z1035,Z1035⟩,⟨(R Z1762 u100 100),(R Z5383 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2557 113),Z6408,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z4927 u12 12) u76 76) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2001 39),Z5641,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2775,Z6604,Z2775,Z2775⟩⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,⟨Z1368,(R (R Z5003 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2212,(R Z5982 u88 88),Z2212,Z2212⟩,⟨(R (R Z2892 u88 88) u128 128),Z6861,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4265 u20 20),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1505 29),(R Z5193 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6162,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7224,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R Z7662 u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R Z4588 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5439,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z6450 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3684,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1260 29),(R (R (R Z4946 u12 12) u20 20) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,Z5721,Z2083,Z2083⟩,⟨(R u39 Z2797 39),Z6648,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z525,(R (R Z4050 u12 12) u76 76),Z525,Z525⟩,⟨Z1406,(R (R Z5024 u12 12) u76 76),Z1406,Z1406⟩,⟨(R (R Z2267 u12 12) u60 60),Z6018,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z2973 124),(R Z6975 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5246,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z6206,Z2435,Z2435⟩,⟨Z3183,Z7317,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,Z7744,(R u65 Z69 65)⟩,⟨Z1128,Z4696,Z1128,Z1128⟩,⟨Z1937,Z5497,Z1937,Z1937⟩,⟨Z2667,(R Z6486 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z321 u8 8),Z3759,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1319,(R (R Z4965 u12 12) u76 76),Z1319,Z1319⟩,⟨Z2155,(R Z5781 u100 100),Z2155,Z2155⟩,⟨(R Z2836 u103 103),Z6684,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4084 u12 12) u76 76) u100 100),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1444,(R (R Z5052 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u109 Z2318 109),Z6064,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3015,Z7087,Z3015,Z3015⟩⟩,⟨⟨Z933,Z4380,Z933,Z933⟩,⟨(R u93 Z1583 93),(R Z5316 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6262,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3267 64),Z7498,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3586,Z7804,(R u65 Z116 65)⟩,⟨Z1161,(R (R Z4909 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1969,Z5566,Z1969,Z1969⟩,⟨Z2750,Z6528,Z2750,Z2750⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3816,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1349,(R (R Z4984 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2183,Z5879,Z2183,Z2183⟩,⟨(R u64 Z2854 64),(R Z6821 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4126 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1488 93),Z5098,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6120,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3038,Z7130,Z3038,Z3038⟩⟩,⟨⟨Z980,Z4456,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5339 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6369,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3333,Z7539,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7635 u88 88),(R u65 Z24 65)⟩,⟨Z1039,Z4538,Z1039,Z1039⟩,⟨(R u35 Z1819 35),(R Z5408 u20 20),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u49 Z2576 49),Z6420,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,(R (R Z4932 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u39 Z2033 39),Z5656,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2779,Z6614,Z2779,Z2779⟩⟩,⟨⟨Z491,Z3876,Z491,Z491⟩,⟨Z1376,(R (R Z5008 u12 12) u76 76),Z1376,Z1376⟩,⟨(R Z2237 u99 99),Z5990,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2921 113),Z6866,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4276 u20 20) u100 100),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1509 29),(R Z5199 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6180,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7234 u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7673 u88 88),(R u1 Z41 1)⟩,⟨Z1098,Z4614,Z1098,Z1098⟩,⟨Z1835,Z5459,Z1835,Z1835⟩,⟨(R Z2626 u99 99),(R Z6462 u88 88),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u72 Z286 72),Z3715,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1286 93),(R (R (R Z4951 u12 12) u20 20) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z5741,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2805,Z6660,Z2805,Z2805⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4058 u12 12) u20 20) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1410,(R (R Z5036 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u124 Z2274 124),Z6030,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2979,Z7009,Z2979,Z2979⟩⟩,⟨⟨(R Z906 u20 20),Z4333,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),Z5262,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),Z6218,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3207 u128 128),(R Z7332 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7749,Z88⟩,⟨(R Z1143 u88 88),Z4708,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1946,Z5521,Z1946,Z1946⟩,⟨Z2681,Z6502,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z334 72),Z3767,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1326,(R (R (R Z4969 u12 12) u76 76) u100 100),Z1326,Z1326⟩,⟨Z2160,Z5801,Z2160,Z2160⟩,⟨Z2840,Z6721,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4096 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1452 124),Z5062,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z6080,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3023 u60 60),Z7091,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z954,Z4388,Z954,Z954⟩,⟨(R u93 Z1593 93),(R Z5321 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6278,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3274 64),(R Z7504 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,Z7810,(R u65 Z128 65)⟩,⟨Z1170,(R (R Z4914 u12 12) u76 76),Z1170,Z1170⟩,⟨Z1973,(R Z5598 u100 100),Z1973,Z1973⟩,⟨Z2757,Z6544,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,(R (R Z4989 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2187,Z5939,Z2187,Z2187⟩,⟨(R u64 Z2858 64),Z6833,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4156,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),Z5126,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6128,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3051,Z7148,Z3051,Z3051⟩⟩,⟨⟨Z985,Z4472,Z985,Z985⟩,⟨Z1729,(R (R Z5363 u20 20) u100 100),Z1729,Z1729⟩,⟨(R u49 Z2529 49),Z6374,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3351,Z7543,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7641 u88 88),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z4550,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1823 35),(R Z5417 u20 20),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 Z2586 49),Z6428,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z255,Z3651,Z255,Z255⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4937 u12 12) u20 20) u76 76),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2041,Z5696,Z2041,Z2041⟩,⟨Z2783,Z6622,Z2783,Z2783⟩⟩,⟨⟨(R Z506 u76 76),Z3881,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1383,(R (R (R Z5014 u12 12) u76 76) u100 100),Z1383,Z1383⟩,⟨(R Z2241 u99 99),Z6002,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2942,Z6876,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4300 u20 20),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1528 93),Z5213,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6188 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7251,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z7690,(R u1 Z45 1)⟩,⟨Z1111,Z4656,Z1111,Z1111⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5467 u100 100),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2651 u20 20),(R Z6470 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z291,Z3732,Z291,Z291⟩,⟨(R u93 Z1299 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z5746,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,Z6668,Z2817,Z2817⟩⟩,⟨⟨Z555,(R (R Z4066 u12 12) u76 76),Z555,Z555⟩,⟨Z1414,(R (R Z5041 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6046,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2986 124),Z7039,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z923,Z4350,Z923,Z923⟩,⟨(R u29 Z1565 29),Z5267,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u128 128),Z6238,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u64 Z3216 64),Z7354,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3566,Z7756,(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1147 u88 88),Z4720,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1950,Z5530,Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z6512,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3794,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1330,(R (R Z4974 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2170,Z5858,Z2170,Z2170⟩,⟨(R u64 Z2845 64),Z6757,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4104 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),(R Z5076 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6088,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3029 124),Z7099,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z962,Z4422,Z962,Z962⟩,⟨Z1606,(R Z5327 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6288,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3284 64),(R Z7509 u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3613,Z7844,(R (R Z163 u8 8) u12 12)⟩,⟨Z1174,(R (R Z4919 u12 12) u76 76),Z1174,Z1174⟩,⟨(R u39 (R u35 Z1978 35) 39),Z5607,(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,⟨Z2764,Z6552,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R (R Z4993 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u35 Z2197 35),Z5960,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2869,Z6843,Z2869,Z2869⟩⟩,⟨⟨Z750,Z4196,Z750,Z750⟩,⟨(R u93 Z1496 93),Z5146,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6140,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3086 124),Z7175,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z1018,Z4494,Z1018,Z1018⟩,⟨(R Z1735 u33 33),(R Z5371 u20 20),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2549 113),Z6386,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z7567 u88 88),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36022 ok36022)
