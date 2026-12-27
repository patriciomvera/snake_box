import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s17339 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080382004) (lf 90117) (lf 90117)) (lf 1026919682631049378) (lf 16309215443) (lf 3309943)) (node (node (lf 10268778631) (lf 747682760227078164) (lf 10268778631) (lf 10268778631)) (lf 4362477615) (lf 6241820701) (lf 14362632278)) (node (node (lf 79724190736521) (lf 91268592222216) (lf 79724190736521) (lf 79724190736521)) (lf 1007677) (lf 1675403390463148084) (lf 7896161310237346398232)) (node (node (lf 118208171532435) (lf 13959610448) (lf 118208171532435) (lf 118208171532435)) (lf 14564253893) (lf 3457321) (lf 86868935311390))) (node (node (node (lf 7158066364012550996100) (lf 954875278705459276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3825606693) (lf 9002984002601856041108) (lf 963877532842246168)) (node (node (lf 81000833945388945089052676) (lf 13154607172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1450156) (lf 942181) (lf 5829873768000938803216)) (node (node (lf 14161207443) (lf 9396207628) (lf 14161207443) (lf 14161207443)) (lf 4362575901) (lf 16443580601) (lf 6641602571436743295004)) (node (lf 10330428896601853558792) (lf 15638077577) (lf 3547567) (lf 94565516558380))) (node (node (node (lf 10000375941) (lf 698140414741495816) (lf 10000375941) (lf 10000375941)) (lf 26941055082509) (lf 48934106603545) (lf 918841537910636588)) (node (node (lf 112711552966797) (lf 1044925283906158628) (lf 112711552966797) (lf 112711552966797)) (lf 101716973740197) (lf 15638241445) (lf 98965710602256)) (node (node (lf 99516339626131) (lf 114360215797796) (lf 99516339626131) (lf 99516339626131)) (lf 565315) (lf 3547567) (lf 7896125283639350624284)) (node (lf 1286299) (lf 100344827939109294114947140) (lf 3178833) (lf 954857686519414828))) (node (node (node (lf 9597689991) (lf 738675560435449868) (lf 9597689991) (lf 9597689991)) (lf 130304812916909) (lf 1777817) (lf 10939662400)) (node (node (lf 711647915559436422) (lf 1044931880975925296) (lf 711647915559436422) (lf 711647915559436422)) (lf 12349489318) (lf 1941613) (lf 774702706307989528)) (node (node (lf 7822230218758660702340) (lf 118759067680816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 13758931077) (lf 3277079) (lf 86865713938462)) (node (lf 87421510402190) (lf 1630351) (lf 3440993) (lf 14362001454)))) (node (node (node (node (lf 1138821) (lf 112157702848576) (lf 1138821) (lf 1138821)) (lf 10847144907794593103878) (lf 64327403610181) (lf 3219847)) (node (node (lf 684626317392527492) (lf 738675561106538518) (lf 684626317392527492) (lf 684626317392527492)) (lf 62126769446959) (lf 14832738461) (lf 786499)) (node (node (lf 114910844559501) (lf 127552476479496) (lf 114910844559501) (lf 114910844559501)) (lf 1007679) (lf 16443662517) (lf 10201333784)) (node (node (lf 7895918115861830975622) (lf 15570223208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 14027382921) (lf 3359023) (lf 918821191845249054))) (node (node (node (lf 2483101701) (lf 112157703012428) (lf 2483101701) (lf 2483101701)) (lf 7046897701) (lf 48934106587159) (lf 13087473688)) (node (node (lf 112709673787531) (lf 13959913552) (lf 112709673787531) (lf 112709673787531)) (lf 11879678096) (lf 1876131) (lf 711647910256951312)) (node (node (lf 46731190509587) (lf 96766955749396) (lf 46731190509587) (lf 46731190509587)) (lf 12685058221) (lf 15638143161) (lf 954848888547033116)) (node (lf 101715094462613) (lf 1044949476048404616) (lf 3260741) (lf 7822230229749414133804))) (node (node (node (lf 13221798021) (lf 792718755695558664) (lf 13221798021) (lf 13221798021)) (lf 90671650296583557193433100) (lf 1549287205854937112) (lf 11543273516)) (node (node (lf 7527046286980976582788) (lf 828753601303609382) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 134702591025317) (lf 16443547845) (lf 954842293356625936)) (node (node (lf 99516339658901) (lf 134151425392676) (lf 99516339658901) (lf 99516339658901)) (lf 1614019) (lf 3326217) (lf 963856089681149980)) (node (lf 1286173) (lf 112713566560397) (lf 3359063) (lf 94565516967980))) (node (node (node (lf 10134610055) (lf 936833944040112140) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488486540) (lf 104576584825608356753915930) (lf 954875284275494988)) (node (node (lf 44531361898509) (lf 936856485035114564) (lf 44531361898509) (lf 44531361898509)) (lf 1515577) (lf 130307497500845) (lf 963853888912736280)) (node (node (lf 47830836387863) (lf 108863999754296) (lf 47830836387863) (lf 47830836387863)) (lf 125908377247941) (lf 3375389) (lf 86867861422110)) (node (lf 352291) (lf 53331750395921) (lf 3539297) (lf 918833285130879028)))) (node (node (node (node (lf 1138823) (lf 116555749425216) (lf 1138823) (lf 1138823)) (lf 2617548809) (lf 102762974726248130400632900) (lf 954870333050617872)) (node (node (lf 11476770955) (lf 1044920335768289302) (lf 11476770955) (lf 11476770955)) (lf 7583703085) (lf 53332690018385) (lf 5829855753602429288464)) (node (node (lf 7674638247921714299016) (lf 90169349013516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1548459) (lf 1684411689229664342) (lf 6641539521041959993372)) (node (node (lf 48929945346069) (lf 8560181053094384680996) (lf 48929945346069) (lf 48929945346069)) (lf 14564335813) (lf 3391803) (lf 954849989938020382))) (node (node (node (lf 4630618117) (lf 14227865684) (lf 4630618117) (lf 4630618117)) (lf 7046832137) (lf 65426780905495) (lf 963877533244899358)) (node (node (lf 95117487743109) (lf 15838961772) (lf 95117487743109) (lf 95117487743109)) (lf 16308936883) (lf 7852597349) (lf 6641602564839673528336)) (node (node (lf 29139004465157) (lf 101165136543766) (lf 29139004465157) (lf 29139004465157)) (lf 4362592287) (lf 3219847) (lf 7822230220953321111580)) (node (lf 828746454143238280) (lf 1679563) (lf 3211591) (lf 918828887084367916))) (node (node (node (lf 2617319431) (lf 936833943771676680) (lf 2617319431) (lf 2617319431)) (lf 90673421238059478307602444) (lf 14564384981) (lf 548910)) (node (node (lf 9961448974183116652550) (lf 1044926383417786406) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 6936804533563976614036) (lf 7047274567) (lf 9664593936)) (node (node (lf 117110136316053) (lf 114360350015526) (lf 117110136316053) (lf 117110136316053)) (lf 1613893) (lf 3162383) (lf 774706000413687838)) (node (lf 846763051944411276) (lf 8707854109071898132676) (lf 3342681) (lf 112155286831150))) (node (node (node (lf 13355901063) (lf 1098963530625744908) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899674150) (lf 1728715) (lf 13690830915)) (node (node (lf 26939175837705) (lf 1044943975603830854) (lf 26939175837705) (lf 26939175837705)) (lf 4362543129) (lf 15906472108) (lf 98966247473176)) (node (node (lf 118207768879251) (lf 12348997688) (lf 118207768879251) (lf 118207768879251)) (lf 1468220762288046086) (lf 3490077) (lf 7527082316872943042590)) (node (lf 1400995) (lf 1712333) (lf 3244397) (lf 7822338320538517733428)))) (node (node (node (node (lf 1204363) (lf 14362001472) (lf 1204363) (lf 1204363)) (lf 7046832167) (lf 119311307415701) (lf 13087408144)) (node (node (lf 24740957921293) (lf 11141341222) (lf 24740957921293) (lf 24740957921293)) (lf 4362477585) (lf 1585320401457315920) (lf 684626312492679184)) (node (node (lf 1204243) (lf 107761535320076) (lf 1204243) (lf 1204243)) (lf 1400987) (lf 2007273) (lf 7895918118056491204636)) (node (node (lf 31337759285257) (lf 828759096378720304) (lf 31337759285257) (lf 31337759285257)) (lf 14564237449) (lf 3440961) (lf 10603986974))) (node (node (node (lf 9463472261) (lf 917600) (lf 9463472261) (lf 9463472261)) (lf 3154485291) (lf 118761685926038) (lf 94568939110444)) (node (node (lf 112711552868493) (lf 828752501791981604) (lf 112711552868493) (lf 112711552868493)) (lf 29140480991253) (lf 7852564549) (lf 94567664025616)) (node (node (lf 83418980840614172431630340) (lf 96768029491236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1441187619047702584) (lf 3318163) (lf 954848888547180572)) (node (lf 972878684850667656) (lf 59928820162629) (lf 3342663) (lf 94565516705836))) (node (node (node (lf 4764852231) (lf 1098963530357309448) (lf 4764852231) (lf 4764852231)) (lf 103915728511141) (lf 14564384921) (lf 12080144436)) (node (node (lf 9731956871) (lf 882802294390292528) (lf 9731956871) (lf 9731956871)) (lf 9002857884217955877012) (lf 6912794663) (lf 86871619387416)) (node (node (lf 117110136283269) (lf 101166881374256) (lf 117110136283269) (lf 117110136283269)) (lf 11953940565910645915652) (lf 3457297) (lf 7822194193255813709854)) (node (lf 8117414155484147122316) (lf 8707854107422429315212) (lf 3539291) (lf 13690830894))) (node (node (node (lf 1677860873) (lf 828747553117241358) (lf 1677860873) (lf 1677860873)) (lf 1450033) (lf 1810525) (lf 14228414548)) (node (node (lf 10035244958226898321416) (lf 1062977065811017832) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12416622745) (lf 1657386792527724592) (lf 83570400428056)) (node (node (lf 10268893319) (lf 13288521798) (lf 10268893319) (lf 10268893319)) (lf 1761479) (lf 3440927) (lf 98966650126366)) (node (lf 99517413499013) (lf 1728595) (lf 3277173) (lf 112162266251316))))) (node (node (node (node (node (lf 155659) (lf 12080513076) (lf 155659) (lf 155659)) (lf 1026915284114751620) (lf 14430134419) (lf 3342711)) (node (node (lf 9731907717) (lf 792718756500865044) (lf 9731907717) (lf 9731907717)) (lf 3288719377) (lf 6241755165) (lf 14362001475)) (node (node (lf 97316511015049) (lf 96766150443016) (lf 97316511015049) (lf 97316511015049)) (lf 516147) (lf 13724904574675183108148) (lf 116558433779736)) (node (node (lf 10671546503) (lf 129756868477016) (lf 10671546503) (lf 10671546503)) (lf 15637995717) (lf 3391789) (lf 10603724830))) (node (node (node (lf 1089541) (lf 116561923440716) (lf 1089541) (lf 1089541)) (lf 3288637449) (lf 9003002017000365523092) (lf 107212585173016)) (node (node (lf 81000834017446539126980612) (lf 13154345028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11879678096) (lf 827427) (lf 85771570872336)) (node (node (lf 7748434236364146507923) (lf 90169483231246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074925) (lf 1908953) (lf 7527046286976412385308)) (node (lf 10330573028832560988180) (lf 15638143113) (lf 3178821) (lf 11543101484))) (node (node (node (lf 11074117765) (lf 10402988040) (lf 11074117765) (lf 11074117765)) (lf 59926672416805) (lf 53332287348761) (lf 954857684640038947)) (node (node (lf 6346382602072256233604) (lf 1062939682415673380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 99517816152213) (lf 16443613413) (lf 79172353916944)) (node (node (lf 117108525670547) (lf 118758262374436) (lf 117108525670547) (lf 117108525670547)) (lf 581699) (lf 3178761) (lf 112160655638556)) (node (lf 1302683) (lf 100344237589254090412032012) (lf 3211601) (lf 116559775957036))) (node (node (node (lf 10134560903) (lf 747682759690207244) (lf 10134560903) (lf 10134560903)) (lf 130304007577741) (lf 778333) (lf 548928)) (node (node (lf 1187857) (lf 1062946279485440048) (lf 1187857) (lf 1187857)) (lf 12349489302) (lf 62129722466349) (lf 94568200896536)) (node (node (lf 7822230220957683957892) (lf 127555160834096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 15369674949) (lf 3326231) (lf 918821190502826014)) (node (lf 10671571094) (lf 114362766901390) (lf 3473761) (lf 7516979246)))) (node (node (node (node (lf 1204357) (lf 13690830912) (lf 1204357) (lf 1204357)) (lf 11208507526) (lf 48933972254741) (lf 3416479)) (node (node (lf 1006739467) (lf 747682760361295894) (lf 1006739467) (lf 1006739467)) (lf 62125695688721) (lf 6510338135) (lf 1597536)) (node (node (lf 114910844559497) (lf 129751499767816) (lf 114910844559497) (lf 114910844559497)) (lf 417835) (lf 16443547861) (lf 10201464856)) (node (node (lf 1253401) (lf 15838658668) (lf 1253401) (lf 1253401)) (lf 15638143175) (lf 3457327) (lf 918821192918990878))) (node (node (node (lf 4630585349) (lf 13690994764) (lf 4630585349) (lf 4630585349)) (lf 7046733833) (lf 65426915254343) (lf 10940022812)) (node (node (lf 95118293049483) (lf 14496784472) (lf 95118293049483) (lf 95118293049483)) (lf 1466419) (lf 1990819) (lf 7822131135164449013776)) (node (node (lf 29139004497941) (lf 101165002326036) (lf 29139004497941) (lf 29139004497941)) (lf 12685058205) (lf 134155989614776) (lf 85769423536156)) (node (lf 101715094462601) (lf 1044953874094915720) (lf 3293509) (lf 7896017206044386557996))) (node (node (node (lf 1105927) (lf 828747552714588168) (lf 1105927) (lf 1105927)) (lf 90673421238059478307651620) (lf 1549291054346977304) (lf 13087637548)) (node (node (lf 1171471) (lf 882796796832153638) (lf 1171471) (lf 1171471)) (lf 134702591025301) (lf 16443547813) (lf 116557896908816)) (node (node (lf 117108525703317) (lf 11006820388) (lf 117108525703317) (lf 117108525703317)) (lf 1630403) (lf 3178765) (lf 117658213859356)) (node (lf 10478020865789331144716) (lf 130306155323533) (lf 3424599) (lf 11543511084))) (node (node (node (lf 11208351879) (lf 972862741059141644) (lf 11208351879) (lf 11208351879)) (lf 8707709974640019669132) (lf 1810643) (lf 963882483530252364)) (node (node (lf 26939175854089) (lf 1044942876092203076) (lf 26939175854089) (lf 26939175854089)) (lf 4362543157) (lf 15906668748) (lf 83570400280600)) (node (node (lf 10256777027746147745798) (lf 114361557975096) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 117111747289221) (lf 3391773) (lf 86868935163934)) (node (lf 417827) (lf 62127843418129) (lf 3211625) (lf 98962489475124)))) (node (node (node (node (lf 1204359) (lf 14227767360) (lf 1204359) (lf 1204359)) (lf 7046750245) (lf 102762089264516544363790356) (lf 963877532305375248)) (node (node (lf 7453250302387237781643) (lf 11006148635) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416605713) (lf 12986944728738600517712) (lf 6346364587667236257808)) (node (node (lf 936845489248256140) (lf 91268860657676) (lf 936845489248256140) (lf 936845489248256140)) (lf 1548443) (lf 205616661282918) (lf 711654507326717980)) (node (node (lf 31337759301641) (lf 8707655927592038826022) (lf 31337759301641) (lf 31337759301641)) (lf 15638077637) (lf 3350935) (lf 116558836432926))) (node (node (node (lf 2483200005) (lf 14227996756) (lf 2483200005) (lf 2483200005)) (lf 7046897673) (lf 103366625961301253300994070) (lf 10940039198)) (node (node (lf 112709673787525) (lf 1269878) (lf 112709673787525) (lf 112709673787525)) (lf 1466515) (lf 7047258181) (lf 774698305040252944)) (node (node (lf 46731190509573) (lf 108861718052886) (lf 46731190509573) (lf 46731190509573)) (lf 4228243487) (lf 3227907) (lf 810733701276532764)) (node (lf 972861642219094152) (lf 13758980235) (lf 3227975) (lf 954857684640202796))) (node (node (node (lf 4764803079) (lf 972862740790706184) (lf 4764803079) (lf 4764803079)) (lf 97318390292645) (lf 119311441764505) (lf 1597486)) (node (node (lf 87420906365067) (lf 1062940781927301158) (lf 87420906365067) (lf 87420906365067)) (lf 9002857885867424759972) (lf 7047274535) (lf 7895909108658213191704)) (node (node (lf 99516339626117) (lf 127554489745446) (lf 99516339626117) (lf 99516339626117)) (lf 11953940565911115702338) (lf 3211535) (lf 6641602572536254922782)) (node (lf 990878240020267148) (lf 8117504253868195217548) (lf 3359067) (lf 6442975278))) (node (node (node (lf 13356032135) (lf 10403037198) (lf 13356032135) (lf 13356032135)) (lf 11142049619144025096206) (lf 1728667) (lf 13691805772)) (node (node (lf 44531361882121) (lf 1044949473161969744) (lf 44531361882121) (lf 44531361882121)) (lf 12416622745) (lf 62129722695761) (lf 954846689523925016)) (node (node (lf 87421443301511) (lf 114362363281476) (lf 87421443301511) (lf 87421443301511)) (lf 1468229558381068294) (lf 3522845) (lf 7822230222052832739358)) (node (lf 1466531) (lf 14027432081) (lf 3285391) (lf 7896125296833490157620)))) (node (node (node (node (lf 1597579) (lf 7516979264) (lf 1597579) (lf 1597579)) (lf 3825524745) (lf 9003002018649834406084) (lf 918841536568459288)) (node (node (lf 42333143965709) (lf 11812429872) (lf 42333143965709) (lf 42333143965709)) (lf 7583834161) (lf 1585320401323098192) (lf 7895891089861657165840)) (node (node (lf 1543675923) (lf 114358605185036) (lf 1543675923) (lf 1543675923)) (lf 103366039781530) (lf 2007257) (lf 711654510547943452)) (node (node (lf 48929945329673) (lf 8707908134668730171440) (lf 48929945329673) (lf 48929945329673)) (lf 15637979273) (lf 3473729) (lf 10604118046))) (node (node (node (lf 10000343173) (lf 698134917183275016) (lf 10000343173) (lf 10000343173)) (lf 11611234443) (lf 118761685827734) (lf 107213926809644)) (node (node (lf 95118293049477) (lf 882795697320525860) (lf 95118293049477) (lf 95118293049477)) (lf 64325255864341) (lf 6778560549) (lf 79169132544016)) (node (node (lf 86321931657363) (lf 101166076067876) (lf 86321931657363) (lf 86321931657363)) (lf 1441187619047702576) (lf 3449251) (lf 85768349941788)) (node (lf 972878684850651272) (lf 44535388872717) (lf 3391821) (lf 11543248940))) (node (node (node (lf 2617434119) (lf 85221278924808) (lf 2617434119) (lf 2617434119)) (lf 97318390243469) (lf 1777877) (lf 13087703092)) (node (node (lf 10671497359) (lf 891809493645049904) (lf 10671497359) (lf 10671497359)) (lf 9002857885867424645268) (lf 1908841) (lf 6641602569237720039448)) (node (node (lf 6641530511650192507012) (lf 107763951239216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97926681115943859833552900) (lf 3195157) (lf 7895981169550786134046)) (node (lf 1302559) (lf 8707854109071898083468) (lf 3318163) (lf 963886874261880878))) (node (node (node (lf 9739988966106397196292) (lf 1044920335231418382) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416622125) (lf 6510321749) (lf 14227767363)) (node (node (lf 10035389090457605750796) (lf 127553751662696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 516157) (lf 7986913395) (lf 10201071640)) (node (node (lf 118207768879239) (lf 118761215164496) (lf 118207768879239) (lf 118207768879239)) (lf 1630343) (lf 3473695) (lf 918821190502973470)) (node (lf 125906229502117) (lf 14430150867) (lf 3309941) (lf 116560312827956))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954875276826345536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1026919682161262724) (lf 8929188018558074372242) (lf 3449251)) (node (node (lf 10268778629) (lf 1044920335634071572) (lf 10268778629) (lf 10268778629)) (lf 7583703087) (lf 14832804045) (lf 14362894422)) (node (node (lf 97316510998665) (lf 101164197019656) (lf 97316510998665) (lf 97316510998665)) (lf 516139) (lf 1675403389523623988) (lf 963853890657894424)) (node (node (lf 14429708439) (lf 14496481368) (lf 14429708439) (lf 14429708439)) (lf 13356277897) (lf 3457325) (lf 7822338308443889827870))) (node (node (node (lf 872488965) (lf 963882476886474828) (lf 872488965) (lf 872488965)) (lf 7046832165) (lf 9003002018649834291348) (lf 10939990040)) (node (node (lf 86321394720907) (lf 13288824902) (lf 86321394720907) (lf 86321394720907)) (lf 11879678096) (lf 1990885) (lf 6346391609265000529936)) (node (node (lf 1220629) (lf 9530425358) (lf 1220629) (lf 1220629)) (lf 4094074909) (lf 1908921) (lf 774704905331245084)) (node (lf 10330573028832560971784) (lf 1044953874766020804) (lf 3195205) (lf 810742495222071340))) (node (node (node (lf 11074183301) (lf 738675560167014408) (lf 11074183301) (lf 11074183301)) (lf 59926672416781) (lf 53332287332377) (lf 94568939651116)) (node (node (lf 7527046280383705464964) (lf 90170356318244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 103916265447589) (lf 15906676933) (lf 9664200720)) (node (node (lf 117110136283283) (lf 127554355527716) (lf 117110136283283) (lf 117110136283283)) (lf 614467) (lf 3211529) (lf 954848890426392604)) (node (lf 1269907) (lf 100344827939109294114947084) (lf 3391829) (lf 963864885774172204))) (node (node (node (lf 11208302727) (lf 792718755963994124) (lf 11208302727) (lf 11208302727)) (lf 130303739076749) (lf 1007709) (lf 1597504)) (node (node (lf 9346855575561) (lf 882806692436803640) (lf 9346855575561) (lf 9346855575561)) (lf 12349390998) (lf 13429734148749316948012) (lf 83567179055128)) (node (node (lf 7822230220957885309060) (lf 134152230699056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 14295801989) (lf 3424537) (lf 954849988058660894)) (node (lf 10671571086) (lf 1712209) (lf 3490145) (lf 786478)))) (node (node (node (node (lf 1335429) (lf 963886874261880896) (lf 1335429) (lf 1335429)) (lf 3288653861) (lf 64327403610133) (lf 3383707)) (node (node (lf 5033287691) (lf 792718756635082774) (lf 5033287691) (lf 5033287691)) (lf 4362477613) (lf 6510338079) (lf 917571)) (node (node (lf 792713258540826760) (lf 9127772168) (lf 792713258540826760) (lf 792713258540826760)) (lf 94905178124558540946620442) (lf 16443547829) (lf 6346391615862070296604)) (node (node (lf 13745439023113) (lf 16375529588) (lf 13745439023113) (lf 13745439023113)) (lf 14564253833) (lf 3391797) (lf 112160789856286))) (node (node (node (lf 1409392645) (lf 13691125836) (lf 1409392645) (lf 1409392645)) (lf 3825606665) (lf 48934106488855) (lf 10469531676)) (node (node (lf 112710479093899) (lf 14496522328) (lf 112710479093899) (lf 112710479093899)) (lf 1482931) (lf 133056209371298) (lf 86871082516496)) (node (node (lf 46731190542357) (lf 9933078548) (lf 46731190542357) (lf 46731190542357)) (lf 12684992669) (lf 3162371) (lf 10469359644)) (node (lf 101715094446217) (lf 1044953874766020744) (lf 3342661) (lf 810742498443296812))) (node (node (node (lf 1006706695) (lf 882790748243132424) (lf 1006706695) (lf 1006706695)) (lf 90673421184014633310388236) (lf 1549291054346960920) (lf 13086752814)) (node (node (lf 25840603766799) (lf 891803996086911014) (lf 25840603766799) (lf 25840603766799)) (lf 103915996881045) (lf 15369543845) (lf 117657408552976)) (node (node (lf 99516071190661) (lf 96768163708966) (lf 99516071190661) (lf 99516071190661)) (lf 1663171) (lf 3195149) (lf 10469769244)) (node (lf 10478164998020038606868) (lf 130306960629957) (lf 3539287) (lf 11543642156))) (node (node (node (lf 13355835527) (lf 1044920335097200652) (lf 13355835527) (lf 13355835527)) (lf 26941189316623) (lf 1810635) (lf 112157702848547)) (node (node (lf 44531361898505) (lf 1062957274601717828) (lf 44531361898505) (lf 44531361898505)) (lf 35737953542169) (lf 15906668716) (lf 10200924184)) (node (node (lf 87421443301523) (lf 127555697705016) (lf 87421443301523) (lf 87421443301523)) (lf 8412670172895966150788) (lf 3440925) (lf 10603577374)) (node (lf 1351843) (lf 62128917192721) (lf 3228009) (lf 98963563216948)))) (node (node (node (node (lf 1335431) (lf 117654187327552) (lf 1335431) (lf 1335431)) (lf 3825606695) (lf 119311307530389) (lf 107212048302096)) (node (node (lf 1155085) (lf 11007123492) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 1585320401457348696) (lf 684626311284719632)) (node (node (lf 936845489248256136) (lf 96766418878476) (lf 936845489248256136) (lf 936845489248256136)) (lf 1466539) (lf 1684411689229664342) (lf 7526983236581629083676)) (node (node (lf 48929945346057) (lf 7969822198936891752496) (lf 48929945346057) (lf 48929945346057)) (lf 14027366537) (lf 3375425) (lf 963857189192777758))) (node (node (node (lf 4630683653) (lf 14362083414) (lf 4630683653) (lf 4630683653)) (lf 10920940896786848186376) (lf 118761685926086) (lf 10603749406)) (node (node (lf 95118293082253) (lf 747687708499165220) (lf 95118293082253) (lf 95118293082253)) (lf 1990835) (lf 7852630117) (lf 7527046280379342618640)) (node (node (lf 46732801187861) (lf 10067296278) (lf 46732801187861) (lf 46732801187861)) (lf 11806208975238779568176) (lf 3260675) (lf 810733702350274588)) (node (lf 972878684850667668) (lf 1663115) (lf 3260743) (lf 963864884029161516))) (node (node (node (lf 1543626759) (lf 1044920334828765192) (lf 1543626759) (lf 1543626759)) (lf 97318390292621) (lf 1777879) (lf 963869282075574307)) (node (node (lf 9731956875) (lf 1098969578946330662) (lf 9731956875) (lf 9731956875)) (lf 9002857885867424759956) (lf 7986798663) (lf 85772107743256)) (node (node (lf 117108525670533) (lf 129753513033766) (lf 117108525670533) (lf 117108525670533)) (lf 11953868503918561476612) (lf 3244303) (lf 774706001621647390)) (node (lf 990895282651873428) (lf 8707800064226900869260) (lf 3391835) (lf 7516717102))) (node (node (node (lf 7305658333200028598407) (lf 738675560569667598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11142112670088899674126) (lf 1663131) (lf 963886881576763476)) (node (node (lf 44533509398541) (lf 1062963871671484496) (lf 44533509398541) (lf 44533509398541)) (lf 1515701) (lf 62129454063665) (lf 963853888912883736)) (node (node (lf 10671562903) (lf 129755526299716) (lf 10671562903) (lf 10671562903)) (lf 12027736550504384708614) (lf 3359007) (lf 7896017198347805163550)) (node (lf 1351717) (lf 1712273) (lf 3457393) (lf 918833286473154612)))) (node (node (node (node (lf 1335443) (lf 786496) (lf 1335443) (lf 1335443)) (lf 7046897703) (lf 8117540287063797563540) (lf 954852741401444376)) (node (node (lf 42334217707533) (lf 11812167728) (lf 42334217707533) (lf 42334217707533)) (lf 7583703057) (lf 843877) (lf 684626315713904656)) (node (node (lf 10134659219) (lf 127552744914956) (lf 10134659219) (lf 10134659219)) (lf 4362575925) (lf 2007225) (lf 86871887822876)) (node (lf 48932092846101) (lf 15638143185) (lf 3506497) (lf 94562295332908))) (node (node (node (lf 11074084997) (lf 698136016694919176) (lf 11074084997) (lf 11074084997)) (lf 94569476931722) (lf 1777753) (lf 810742494416699427)) (node (node (lf 112710479093893) (lf 891802896575283236) (lf 112710479093893) (lf 112710479093893)) (lf 64324987297813) (lf 15906709733) (lf 79172353769488)) (node (node (lf 99516071190675) (lf 107763145932836) (lf 99516071190675) (lf 99516071190675)) (lf 1441187619047669808) (lf 3482023) (lf 10469507100)) (node (lf 237595) (lf 59928820162573) (lf 3457357) (lf 7822338316140471222316))) (node (node (node (lf 4764917767) (lf 698139315498287116) (lf 4764917767) (lf 4764917767)) (lf 130304007577765) (lf 14564368537) (lf 112161125400640)) (node (node (lf 10671480971) (lf 936845489918836784) (lf 10671480971) (lf 10671480971)) (lf 12416606375) (lf 1621357445551800420) (lf 774702703086764056)) (node (node (lf 7822122132367603810436) (lf 108863462883376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 14295867589) (lf 3277077) (lf 774706004842872862)) (node (lf 10551960982613777399830) (lf 14027382927) (lf 3375457) (lf 14227767342))) (node (node (node (lf 84122371432583) (lf 10403086356) (lf 84122371432583) (lf 84122371432583)) (lf 26941189365777) (lf 6510321741) (lf 14228676692)) (node (node (lf 10035389090457605750792) (lf 76974940848136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 499755) (lf 134156727763122) (lf 7896125281440327368728)) (node (node (lf 14429659287) (lf 127557308317776) (lf 14429659287) (lf 14429659287)) (lf 14430036103) (lf 3522847) (lf 954849988058808350)) (node (lf 125905692565637) (lf 16309199059) (lf 3252619) (lf 963869283820683316))))) (node (node (node (node (node (lf 1106053) (lf 112156629106752) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1744981) (lf 3187075)) (node (node (lf 10268844169) (lf 10403102742) (lf 10268844169) (lf 10268844169)) (lf 35737416622097) (lf 14832803997) (lf 1335392)) (node (node (lf 114908697043081) (lf 114358336749576) (lf 114908697043081) (lf 114908697043081)) (lf 516123) (lf 16443662549) (lf 117657945423896)) (node (node (lf 14429642887) (lf 129757942218856) (lf 14429642887) (lf 14429642887)) (lf 15638077639) (lf 3522861) (lf 7896125284738862252062))) (node (node (node (lf 1409359877) (lf 117661435084876) (lf 1409359877) (lf 1409359877)) (lf 3825508361) (lf 1761367) (lf 10201096216)) (node (node (lf 95117487743115) (lf 13288562758) (lf 95117487743115) (lf 95117487743115)) (lf 1450128) (lf 1876163) (lf 711647909048991760)) (node (node (lf 29139004465171) (lf 90169885884436) (lf 29139004465171) (lf 29139004465171)) (lf 4094009373) (lf 1777849) (lf 94568469331996)) (node (lf 84122774184073) (lf 972891882010476680) (lf 3227973) (lf 7527082324569524437036))) (node (node (node (lf 13221666949) (lf 747682759421771784) (lf 13221666949) (lf 13221666949)) (lf 59926403915789) (lf 1549291054346977364) (lf 107213927350316)) (node (node (lf 7527046286980976582794) (lf 792724804284579878) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 101716973625493) (lf 15906676901) (lf 112159850332176)) (node (node (lf 86321931657349) (lf 129753378816036) (lf 86321931657349) (lf 86321931657349)) (lf 680003) (lf 3260681) (lf 116558702215196)) (node (lf 1269899) (lf 130305886871749) (lf 3424597) (lf 117659287601196))) (node (node (node (lf 13355786375) (lf 882790748511567884) (lf 13355786375) (lf 13355786375)) (lf 6936768500368374268044) (lf 778315) (lf 954875276826345539)) (node (node (lf 26939175854093) (lf 1044936279022436408) (lf 26939175854093) (lf 26939175854093)) (lf 11946737814) (lf 13429734148748914294828) (lf 954846689523777560)) (node (node (lf 1237015) (lf 11812126768) (lf 1237015) (lf 1237015)) (lf 15369543813) (lf 3490073) (lf 963857187447619614)) (node (lf 319523) (lf 62128917192781) (lf 3514795) (lf 917550)))) (node (node (node (node (lf 1597573) (lf 116554675683392) (lf 1597573) (lf 1597573)) (lf 3825524773) (lf 64327135043605) (lf 918841536031588368)) (node (node (lf 9597722763) (lf 972862741730230294) (lf 9597722763) (lf 9597722763)) (lf 3288702993) (lf 6376054815) (lf 1597552)) (node (node (lf 936828446616682632) (lf 8707655911099364409352) (lf 936828446616682632) (lf 936828446616682632)) (lf 1548467) (lf 16443416757) (lf 711654506118758428)) (node (node (lf 31337759301653) (lf 8707655926492527198244) (lf 31337759301653) (lf 31337759301653)) (lf 15637995657) (lf 3359035) (lf 7896161313535881281566))) (node (node (node (lf 2483134469) (lf 117661971955796) (lf 2483134469) (lf 2483134469)) (lf 7046897713) (lf 65426915254295) (lf 13087506460)) (node (node (lf 86321394720901) (lf 15570526312) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 7315726437) (lf 774698303832293392)) (node (node (lf 46732801155093) (lf 90170020102166) (lf 46732801155093) (lf 46732801155093)) (lf 4362592303) (lf 3195139) (lf 7527082315773431414812)) (node (lf 119309428007049) (lf 1044953874766004360) (lf 3162439) (lf 98967589650476))) (node (node (node (lf 1543577607) (lf 891797947497889800) (lf 1543577607) (lf 1543577607)) (lf 90673421238059478307651596) (lf 14564384981) (lf 376867)) (node (node (lf 9961376916589078724614) (lf 972868789379727398) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 134702322458773) (lf 7986815079) (lf 9664462864)) (node (node (lf 117108257235077) (lf 101166210285606) (lf 117108257235077) (lf 117108257235077)) (lf 1728707) (lf 3244301) (lf 10469900316)) (node (lf 10478164998020038606860) (lf 121509793800333) (lf 3277145) (lf 12080021550))) (node (node (node (lf 11208417415) (lf 1062934733606715404) (lf 11208417415) (lf 11208417415)) (lf 91276186993368266130636814) (lf 1810587) (lf 112163273179212)) (node (node (lf 44533509398543) (lf 107760394879044) (lf 44533509398543) (lf 44533509398543)) (lf 3825639449) (lf 130307430383788) (lf 810731502253277208)) (node (node (lf 10268893331) (lf 129754720993336) (lf 10268893331) (lf 10268893331)) (lf 1630279) (lf 3473693) (lf 810734798640676894)) (node (lf 1368227) (lf 1513271052884082704) (lf 3309929) (lf 12080119860)))) (node (node (node (node (lf 1597575) (lf 117655261069376) (lf 1597575) (lf 1597575)) (lf 3288653833) (lf 121510599237781) (lf 9664225296)) (node (node (lf 24740957888523) (lf 11006861348) (lf 24740957888523) (lf 24740957888523)) (lf 62125695672337) (lf 1585320401457348688) (lf 6641512492847125954576)) (node (node (lf 936845489248239752) (lf 101164465455116) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466523) (lf 1684411689229664342) (lf 7822131141761518780444)) (node (node (lf 48932092846103) (lf 8707691961886615994416) (lf 48932092846103) (lf 48932092846103)) (lf 15638143173) (lf 3408193) (lf 117658348077086))) (node (node (node (lf 4630814725) (lf 14362214486) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 972895731106496662) (lf 13087522846)) (node (node (lf 112710479126669) (lf 792723704772952100) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 7315693637) (lf 774698308261478416)) (node (node (lf 83418980732527781374738436) (lf 91270471270436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11806208975238779568176) (lf 3285391) (lf 98966515908636)) (node (lf 7969822186296669536392) (lf 1679437) (lf 3293511) (lf 94564442964012))) (node (node (node (lf 2617368583) (lf 1062934733338279944) (lf 2617368583) (lf 2617368583)) (lf 130304007577771) (lf 14564384921) (lf 12080930868)) (node (node (lf 87420906365063) (lf 828759098861748272) (lf 87420906365063) (lf 87420906365063)) (lf 9002839869819446395028) (lf 7986798631) (lf 7895918115857467949080)) (node (node (lf 117110136348821) (lf 11141038118) (lf 117110136348821) (lf 117110136348821)) (lf 11953940561512599404548) (lf 3408145) (lf 7527046288075924013086)) (node (lf 990895282651873420) (lf 8707854109071898132620) (lf 3440987) (lf 524334))) (node (node (node (lf 1122313) (lf 792718756098211854) (lf 1122313) (lf 1122313)) (lf 11142112670088899641358) (lf 120960373571738) (lf 116561319690324)) (node (node (lf 44533509398537) (lf 1044953871208480856) (lf 44533509398537) (lf 44533509398537)) (lf 1515673) (lf 1657386792527921200) (lf 83569326686232)) (node (node (lf 118208171548823) (lf 13154304068) (lf 118208171548823) (lf 118208171548823)) (lf 12027736550504384708614) (lf 3408159) (lf 810734801861902366)) (node (lf 3557138469) (lf 14027432081) (lf 3482023) (lf 918833287546896436)))) (node (node (node (node (lf 1597587) (lf 917568) (lf 1597587) (lf 1597587)) (lf 7046750217) (lf 9003002018649834406036) (lf 954870333587488792)) (node (node (lf 42334217805837) (lf 12349300792) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446929) (lf 876645) (lf 83572547584016)) (node (node (lf 14161191059) (lf 129751768203276) (lf 14161191059) (lf 14161191059)) (lf 4362575917) (lf 16443580633) (lf 774704900902060060)) (node (lf 48932092846089) (lf 14564335753) (lf 3522881) (lf 918828887084220460))) (node (node (node (lf 13221568645) (lf 698139315229851656) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 53332287348821) (lf 918828892922937388)) (node (node (lf 112711552835717) (lf 972867689868099620) (lf 112711552835717) (lf 112711552835717)) (lf 93089501971846011145191444) (lf 15638241477) (lf 9664053264)) (node (node (lf 117108257235091) (lf 108862657576996) (lf 117108257235091) (lf 117108257235091)) (lf 1441187618913452080) (lf 3514795) (lf 7822338307344378200092)) (node (lf 253979) (lf 59928551661581) (lf 3539277) (lf 112161729380396))) (node (node (node (lf 4765048839) (lf 10403020812) (lf 4765048839) (lf 4765048839)) (lf 103915728511117) (lf 14564368537) (lf 10939531328)) (node (node (lf 10671480967) (lf 972874286937866288) (lf 10671480967) (lf 10671480967)) (lf 12416508055) (lf 1908965) (lf 7895981166252251250712)) (node (node (lf 7822230220957885309074) (lf 114361021104176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 15369609413) (lf 3162391) (lf 94568603549726)) (node (lf 10551960982613777399822) (lf 1712271) (lf 3408225) (lf 117655261069358))) (node (node (node (lf 9731907719) (lf 738675560972320788) (lf 9731907719) (lf 9731907719)) (lf 62125695688749) (lf 6510321693) (lf 117660831318102)) (node (node (lf 10035389090457605734408) (lf 90169080578056) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 499739) (lf 2007157) (lf 112160387203096)) (node (node (lf 10671546515) (lf 129756331606096) (lf 10671546515) (lf 10671546515)) (lf 14430036103) (lf 3326247) (lf 963857187447767070)) (node (lf 810742502000967812) (lf 14295916691) (lf 3277175) (lf 117659824472116))))))
set_option maxRecDepth 524288 in
private def p17339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153c1d289370a4e1132151c2630545153e1cc894283b7248c49b808d132211344a0854f03b6169e21e893f0c1a017c2da85d50b4d176e2b5849a8b4f14744a58a111291076e03185d90c0e24fc1a1805f0b6216cc2aa805703ce244404580cf03b606244f981190be6249a2a7c1ab035a153a258c4b109b9153e02b843d127e249c306892f00be16d416d85fc892312bc27984dc811b24dc491838d089a250c0338941092202342ec8607128a244404585ff00620eec2d3854f014608fc15044298596106a09bc5db011102360d581ad128a015c0f3818b068225042148095125e225c4498927006a282c205811b0b4616a4296855d137a023409b4429928224bc4888429124d12461c2893c889b28ac4a24429806a022c1dd8a26826f127409b844d08920c9423f81cf092210a42c885689457087449d4a278682046c205852d0b460d522ffc0310bfd279e25c83588a6714cc06849d581de24e24c8c4d309b22642299c5550a6526c617b82e48c1b24fc4a1842d125d13162628a1e8c170ecc049460987760d5a212c42506ad176e00585da8c0f248c07489108bff0eec4ea45f7805a102c1dd83548be700b429745e788e20f8a2f2c0a50041176e0f281888ac706442b14557864e155a28bc05d0a2d176601c8a2a8baf018451341cd837a07320efc1bf03bd168624489b0839f06f40e741cb837a072a1a9c34106a50d561a0835486b70d041ad41dd837e0772104c1e704110dde1a183768afb16842be45738b4215ca2c9c5e70bc9159e2f385668a93164c2a445b78bb616da2dec5f70b7916062fb85808ab317dc2ac45358c1614d2186c60b061916ee30585ba8b2318342c845d58be617fa2a6c6090a9914b6303852c88d3176423445d38bae11a22c8c5d308d114d62ea8468861b164418640058a6a0012299c533000914b629680048b4b07042d2405f80be279a091c1c5024508f60f8823c83a307040e841d38382074a0ecc1c103b108160f68204840307b4100420383da080a1b6c34906d910161a7840483ff07b40ff41e183860782518c06b139528be18a82e0945b05b40104a2b820a0222514c1250369289e0818088941700d45054a2588da0f8a105c1ef0415288e2ef84928aff164c2bf4a2185ba0c6a50fc3b107ad287629785b0934f12244d34a1b8bbe171630585c494170d042598a0a866b26b419a437586860dd21acc34106b11806268837286eb10b41ba45fd823606440b54415882a11da001c00301a117461d884768a0712e420785028aa3181c2a8458f8c1a163c186449d82360644205803502710dc61b8807a884b12741b943718a92164c2dc834306e11086210846b0849158e08d840b02d611242b185930ba1169624381d28abf1694304805f14350f3e303855e87930f3c1e484768b57014c509451789aa0d0c2fe84310b6e145c2ed86008a7314e42d54a1b8b62279a50aca1500f528662b58576942f00ac5074a158a92164c2dc89e694270d0c26a842b06e9284627d8514941f0d0425c840906b1114e2298a0d87f610e2505c40b06b117f626a843106e9158601c810113d915562fe855485b717cc2b042d785b60c3c16b4a0986f210d2503c177087128163f78a03863a0c7c3d740c58072022400880c4940328045018945044e25b2501c22b046624ea500c909120a08a447f49ff83da010c0ff49fd866212344e749fb87620f8a4fcc11d02b5269e00c80ad134d16162fb85848b0f16842c349f7847209d24fac0dd004127ce08e818893e3131427649ef811e03824f6c08f018904860e1812108ed075e0e081d693d70ff427e49e983e208ec01049e789b20dce1a1837293cb0d0c02f83748bf317cc2fc460583de12b2105c0650415171e30285c693c703841f149e1865e0cda4efc32106710d5e1a083568b5f181c2d749dd93ba277c4a9820d1289277e1128219126d277649c8963042625324edc46f08ea0f4a4ecc06100ce0f8a4ebc07307c527561a084b306ad03261d883d2818f031c00480c8939f273c24a49d3890a0d741e949d1892e273e19d85798bca179c2ce41e38386078a0b2c53b0af1057e0af800b02c914c60f6803d09960b24102452f800a14c429749cd8bc215963028564939707bc10549c9856a0c6a4e3c48507ad271615682e08b9f011c0b045378a6e173c22449c3869207b4024802093830fec23b45fb890a11da2adc6090ab514e629c85fa8127071c04949bd8be6173a2a0c57d092e15042f44575937a15d24dfc32d03a926f630685dc937705540a18020937304fc0a7802083ab121c0ea49b7890a10724dac3f112bd26ce2d3854f8bfa153a2aec5f30ab917c62fe85f08beb18242d245c98c1a17222e5c56b0bbd160e30585828a7714ec2e54571891215c229ec53d0be926c605e81d6935f07c40f9831a935b165c2b5c60b0ad5048609081e28b1b182c2c649ab869a0d3c23b49a98656052419e49a783ae074c1958160934b070c0ba81e28b3f15042cf458b8bee162a2c4c60d0b11268e08e802083cb070c0f249a187f6107a4cfc595133b18342ba45718382030419681d68a7f0cbc19081bd04f60cec04c859d039e14fc2b84557837a02640e7833f81f615ac305855683ab07040a581d4867b07040ea42fb867e0bec19e449b837a11fc19081cc893306fc246833103b9118e24d84630931) (ReplayFast.packedGroup 6 0x1af625e831708e612b429084fc8d7708b447344478816111a357c6af0d6a1acc13f86c28d6b09ec14486b68d5f1abc35e82950d751916111822d117118fe09b863f0c8a191e25e84ec8c8b18ec45746118c2610fc308463f826e0c4c18c8267098e0fc4275463b913608c4421461d93860ea2214c213116d0f5e1fa811684d310f40e2846f08e6071c46c82451106107420581910c3e18740104245838a0704237847302ba10a40ad424380a2013c46382df11190906119822b11ae1c1445b4137913622c41218313063209a423a846f026e090412283d7007e0f64041863b0c7218fc474886901ea1ad231fc3a1044a23aa31dc245077e1ad4141879e8147022c07380a287af090c09b8313063209a412083d708ea11bc31f8351077e0f6431d463f8c7221341c9822510a918ee121813706260c64134824107ae09141ef883d01ce043435a43d7848a0c4c18c826908ea11bc1eb8851077a03d4323424188ea11bc41d803f007a00ec1ec824110c20894436863b074221a428f885d10ce11bc239886b083a102c3de463b90ba2184433831308de0c5c239887105b2108c31d413790be090c31f8645026e08c41ef887a826f08c409b88eb0092218e11188c0826f03c409b46df877e0d5a322c47508de0f5c31f80f1048a01dc189831904d21914323c1170d6919161de823111e518fe111863f00ee234c122824306260c641348475038a11bc23981c71386011426083d9045a191452a8423042e232c44088d5077e103c3de4645842e232231fc22d01e20914189831904d207140e38a310c7e270c49f82f510f2239409bc3bf026d18fe189831904d211cc45c82df1112231429488bf087210bc0ca82f70dbd18ee20782bd0f5118e631c8049007e211231cc84d007a22ea123c48d147d09061208a5910dd090612082451185090e189831904d211d40e2846f038e090c47188650c7222dc12383d70c760f62123c8b7048e07140e3863f077a0efc46e88d90c770d2401081ef118e0e5410888488c730c4c18c826911e9090e189831904d218ec12181c5038e218c1228639050a191c322802091eb07140e388f490c7218c106821910c216cc43648f5840607b425380208c830cc419c463f838a071c31f8641004121a643483bd0772219a434c869077e23a2476c8570736234e469820d0446211a469c8b5042e211242bc857044a086445a485791820834468463b86260c641348243038a071c4698857004207b431d485786260c64134824311a6284c31dc20d1185090e23a81c508de071c0f780210692129c1ec824310de18ec10188c28c770d2447682410c820eec47a822511f2088c1d08856848711bc23a834907b218ec121864a8c77129c1a4863b048a19041df8203117518ee10188608c7307140e3863b0c72008252cc24310c1284e2538202888f10ac2238a1294af01cc4e54a5585920802529c09f039d294623f8990949f06140f14a4d88fe28f2525c17703c129260bb81e2948f060c0f04a4588fe28f42e58496948702f40ec4a4188e210e251fc1df04a315d424a424d84a20bf41264a3d864e02640e74a35863e09ec51a4a3b87e6032251cc459087128de0a585a4944f0cac5134a358472093a519c0b703a528ae0be82e2944f05240e84a1d898e080a508c4c70401282e11c827f049d27561da89d493470cb405a81d10276051c4a1846d00fa00844f489a30206024a4f3c0b113cd27e6175829b066d279e053802093ab035404949b382a2107a091c3ff0245268e05a81d104d2099c0a384c70409264609581cc9293055c19e4943816a075a49fc4c1040124f60d389f2925f130401e8202924f01a44d14923881e279a449c0270b4d0b36022889283ff011416681ff065a27e2167c04509960b3c1024911899a01241b6489785920812449c4c10e0b0b1c102460d89760d5a304c4bb0c11181e15682e28bff01bc4e542c584b20b140ff45fd84a60c6a2fbc5c70ba517ce05c83d48b8705c409145b38982080a2d3c40b06b115560d380888a9f13341024537899a080a28ac25b040511360c8844b859610b4223c5370b69105e08d808b005a105a212c0630356022220bc343143a0b2a20ac03d03fd0f6e0a4832b09120cf21eac3d508da0f6a1bac41708290b2e02e837484db13ec50785150baa16a20b0c031077605820edc4950a6a177a0b0c3ef0b8617042fa85af0849046615682d081a30ad44f5409188ea0f8a046c091047900061058923126e250404689d5023205841d1839b127224f44a1805900be09b42d9855501a200042d885f5141e085449d8521129105860b08219128905860468938826f12dc0458031048a028c4d983568233076c4ee808d924624dc046844d0746250c4a081e700ae017c2da89bd0a9e17dc2d8854d0bea0d0c1c783a302c204dc0418105122217cc045803107760284297835503920464203815c82c3181c01c85d90026018c497860d0b4e112c22381970322101c204893b124e058416589488b4f0fb438281970a4a24ea09bc54f0bee13641c783a3026d031613180c4826f04dc2d3892f0c1a24ec0cb869a8bef0e8c4a1805f0b6a26f42d885f5031617f40d3892f085a112420485f68bfb249c01a8a0f0bef14644a445f3924e17dc488454f873624f209bc063026d113604681db871e24fa046c1db011a)) (q (ReplayFast.packedGroup 6 0x6a60d484a7118d06a610b821b11ad031e1bd83a680bb010c02e40678072019c424884500720884292884a80cf019c45b85250c89019e11382230a4a235a011c8b10046019c06381a9112a084444c41a984ba2174070804309e20fc44ed40c79396005c037831880cf00e4063885b00ce148442c84fb05be21044e580730a2e213a063c0670072031c2ff8840818f059c02d406780ce0c5c17340678072211c0638067082e011442e40678072019c42981c503860b340d4885b108a135c0d5884d048a00dc0038189084e14841368858835707140e0804705ea056a063c03900ce214c189846f062e11cc41f80c701c2105c422852105b2216420f840d057a1fea070c04910b9031e01c884d018e148418b82e0818f00e40338853107e00d425e8859141e16a42fc885b09f6140c15e84471089030e12e893e804722c403380390356030c0fa84c710ba09740228a550046080415b80c701c218e442a8853107e216425985a70b5217e428184fb10b50386457821f1131031e458838b0187176401c822f042a031c003806b0c76038407180e5018621b2070c067035600e411782df0c3a085447b80c700e623c421688c1005206540278370818f019c0d58039045e0b7c30e8215118200a447b8195009e23ec06380e10a8601ea070c5af0b56295c4784003800605aa063c2150382038c070863b01ca03b443688f304c60f2c0634215845622520d5c039044a08540d58428842b212c10a8854844b00e41c5822480cf00e4189831700ce0994263885d04ba011410082d50a3e11d4112c22510aa211c10e884a88eb09941c5c85d000e272a132c06704ca00e423a84171462158c4258215071621522b1c2650072019c20b8a3108ea158c1c584288ac7099401c8067082e28c423a81ab07170e2c1f144178ac62114423820f1095019e132803900ce14a420b406788ea11bc42e825d008601240334417845e28c44e5847513ae08ba061c1c1038e030a117c417045e2152132c3f504c914e629c85028c7721ec11588748c3b224411588888bb300e4421444784ba13b2132c0391086111c12e82a8844b08941324447873a111a2b1c563044e086c45a45639192084445c4447912a08ac457442991ce08ac45c41ab846606aa20bc41711a208444604417843e08ac45a426591ce087c464422f908e084c42242258466086c4684215845208cc42241ab90aa089c46040e1838e070c07040c384c6030a02ec4c704ca080a01cc20b0072226202dc31705c500e601c889f042a083c44a8269113500e601c822f00b607bc33481ab035e06b40e281c7010a00841a58887114a21f402e88a1115610b42b1405b80b60e3c112405b844a00e40d581af035a062c1cd888711322294455887d114222cc02d8446845f019400a82258c3a18fc1348894807300e420b822500ca018c445888d04321762112c417007207140e181370c760894443822f0311089621482df1112223411288908c77099431d45d9802a224220bc269007207140e1888700c6062416f8895045e18fa134c03d10b908be239838f074610d2033c3d309e100e6033822f000e00e41538136845f020c033c16708ea11bc20b870104d2175c03385d910760f4c27581c5038e08ba41dc47307360e643348385086e07bc31f800080cf019c13485d7082e024231fc899042622ba134c41710ae217c380841702ce11cc044863f020220ec214838f074610dc12288510002083413488de907711d40e281c703de20ea42fc701082e215c33481ef10bd215e23a89d88853215c214485f873623b4214c8e10852231a380c41708ea131c42e820304ca276409b4417882e041c085807f026d105e1ca816708de11cc044839f07420e24025806100ca10dc122841d10a2217c263885d0406099420b88eb110a23c438088f6882f079c269821910ee219446f88db082e220a42fc47308de10740b3843710be21844338701117e084c47b486791e2084c45e48619176084c475485f910a084c43f485d84ba2872428c47308de10740b38437119e233446588810e0310b420581910e0120f626588968f3f267c19c46bd8b0a166a30ec89b115e086444c44ef89de231c11888d089df085c10f88e0894f08b44644015802a005c35e4319862e1e7c1714267826e226c42f80e701e221cc0308842845f129c2548020826f214444d813703da07bc42b41378c3a04dc42e883d113504de42e861d113607140e38021045e089409b8089094e218209bc85d1136071c0e28021045e129c31f813706320c4c2778267040a0bd444f4861912a227c179820489df129c1fb84ee90bb22bc428c63f0742187231fc9cb0c7d20f601e8225112920ee010834b07c519a60e281c7069200fc010463f8c7e226c42b813706260c6431f82670c8d18fe45481c7038a270c23a846f07a6187444d885f038e07140f6803d0042270c450846f08e60eec44c8219042a22bc44f83a3059a1074455887d081619a231dc03d11e9187609b889b0c7618fc41e861d097a11d40e2846f038e214442e8845138620ea42ec313063207d4133889b026e18ec31f883d0c8e1872428c63f113618ec41e861d042e08b423a83e31462149446443558bea14bc09483548c3b21540e281c704461874460483d8c7622bc31f8137097a11d4237838310770f4c275479f83de) (ReplayFast.packedGroup 6 0x108e23183bf8af20bea16bc3bf123505662878422828b11841d640df88fe1a8a06ec32901ba0b4c16b81f302b2139206ec32901be03740f681f910a61ad40a245ab865616aa483c90312c6087c4a648ff8386225a47ec845067923ee04a88f98642073a455c8ab13d9170e20185c2901b11ec40946f5933e226a379c6f50de6110c40646f5888a10fc37a48f791ee1c0c221882e91ef111421f87068c1311fc23e847b0e7d0c66193828d063103c6078860891eb0cac35a82d505a607b4422470d82ce094204dc09b0e1902ce05980208b870abc2e148f388fe11f43a148f188fa1b1a280c501127517f619485fc91db11fc23d874691d715ac25348e986420c7c39345758aea0772128c48d04a20772354c09d01321c5207bc6a50d5103c607b891b01e2241a07bc0f501ee23f2304c95f0c12240a473c47d0f19239623e880a8d531d543b0827d0d511a9e0348061036d06a605b81a88d4b1a9c3a882870d491a9e13d82930d4d238e246833111c3125c2ba81de91bf0ccc12348dd865e226c3af48db88fa11ec41148d9891a0cc451f4507863e1ae20b1c013000e058a282c5070a09235e25389ad11350dce04f84e306e52356199822e91a7057c49448d1879628444ff83d4883b121c20e48cf8176051c0e84039807209aa0e9c489028e074a334c32d0cd1233613684ec90b310bc0ee41d3817a074a191c40108690c3611c832306190f3641587cb09c620e2090c1c1135e12241e683b102422162262c2ed0c1a1312465c2db02d509ce1038272918f0ad417041ab851606aa434c32110d10c2e176888509890aae18582ab118d232615982e28b0b11445064373941616141b942b985720922463c89905c12316021841691870ad428389ea84ef00f4102427384ee0c1413948c182fa0b9452b887e917f22e423889d2917b0c9424081350399220e2b581cc8a9f01242a745058a1612b2280c88312d9128628284a10a01092e18f824a82bb001c0ae42d1916e00f4168443786f210da45dc44f07f622e61ae89b68987130c27648b785a2132c10148b587f6113c242835d083505fe0c1817f0041222e242888a9157010402182d6915312144e048a59212240410988fe90db21b444d484b89120cac425489f880611da42cc9ab10b1226e18f833a9133081c13848958a1e121c44a44cb85a2132c16a4897855a0c6a44ac157111522462c2824e828b051416a488d84720922445c451134122261dc847487a312141e84885935a0ce22f8c481110917b62f885ec910f12041908885825a0732441c213129d220605580928563100428482b090ff116421d487d83c601a40f241538652054c05d81d090f7214c0f0487987e227ec275487190e2089c10d893690e3240410788fe82db078c0b681e4845308a449b4867903a0bd44388839053e038c38482f110cd21de0c282e28b57121c2d544e78912287a21bc5e7086d13961578858893f139c24f84e490eb143c0a882d690e711840dd487185f20ab43f28a2b050e0cbc41a82e305c205d41038799019a21242bd858b04ed05b60b6885290df143c2ec486d8d7a28d2435c379074d21a64208136867f026c19f4867854e2562432c321026d218e0308069036521861be843a90bf11840db485d8b2e0cea35ac1f30d69216e23c89a883f70ca40fd850d05a505ce0b98a2c90b3214c0f24669818219a242bc0cb03c921560b6812290a7037c4fa4851933e0772427c33303bd213622b81b89097054c5214849819a0ccc2d34847946a16162c2856e908b05040a98020908326b419d4605890a181241fc99f067520ee4cf81de8ed30cbc198876889af115426b4701850e0a7c3f146bb88f226aa27ec31506220b4a158c2b109f914e629c84728acf159c2ce46b5855e0082334c48903b1191604a81d88c7f05442ec463b923a084c489463992fa250410989508c3b010c2d9460d935a0bea304c0f3122917f64d784ac85830ca416085fc8c0b0d741e845d986ba16e622e84208b57055c0ec42d9890e0b622d3c48f03bd16861f889d28ac70fc450f453782ce06d228ac0430a2910a619584288a3f0544210451788b6055c1ae84208a070bc417d44ef862a09aa26bc3790875016e13389a2806700cc02d40098012269a136c3b104d9131e14386b4898b0c944c8402f805e1822253c32706e511d601b860c88e700d4491446f80c624f2223c32d128510a62438948882f130410243cd838216821e5c0490a6d0f1e23e83e7092d0dce2418a528633120c19a8a5285b30cf40eb808f137504de241813684db13141e94267816a289a132c0b7146d098e156817505e60b8a122c48b08fe1252121c18503c1090619581d4845f123c0b481dc844b110c2314223852e155a110c0db03c9080628789b283570fac07d41a98912075a09bc09b039d019e1e383cd08ed016e20682bd0271009624283b11381008e1f889fa802b22c401180150bb213bc02d805d026e01cc012405b80b6238411588b680b708c443140258bb2005418b847309de016c16f80250462088c46084c700ba04dc00b80070c0a081416484fc804b005402d888d11b62384121822b09a222dc1b984c700ba16e409b826710ca1524003802500f609040c6888280b7016c119823111ad016e35d88e0802b016c01c806700ba210c09b806f002a06a202dc52500b5))) (q (q (ReplayFast.packedGroup 6 0x2461f980250122071c0e2837f016600841b589da8dbf052c334437586620dd2007c1e3001e07921e5c8750796147a343c6df09291a060f781ed0a4a2772074c3210662123420e833b01d220ea33cc321026a11c232bc32108e118ce2b585df078d0fae192813686b30de41ac433f87d60cfc432462b85ee2302312c1ef03da1e7c185c52510810616315832103de1a1c23f86790cae22f42b585970bbe11b4340818506160ce431282e90e09061619881850c6520561908885110d06160f781f3030a0b9a407c32f139d0076006801d035a056a3cfc937114a254c10889448e0b05f417246f3864a0c2a35dc37900451a3e3cf81dc85ab0ab417982d48d170cbc13d88d68d0b0cc4143883f123519f61f98a1e8cef11f41f4894e8ceb05a422182508ce7110c24a400f81a6003a337c1e510fa0b6231bc48b0cb5060620181810871006600c80130c6d19ae22182448ccb123448d4567834a159c19c460d82ce16f64ce849887830fec50440858b7a0f02040c085010200821acc5e7141100c601883588083023c020800e89770a4c3068a3c806f12ec205803681db260449280ed1219196e23d84948c9b0d8405e83d28aeb12342ba8492801f003c493464b801e23f231bc00f11e917f600785fc81bb003c06e462f801e2112282c00f0a0905fe007817e82e7003c0b94629801e21ea0b6c00f02d91886007885285b3003c16c461f801e26e230cc00f1375184e00789e680b7003c02d4611801e27a2256c00f09590086007802081df0cc4190847f039e15ac077885c8c1f0bb400d45ed853e0fb44e8424d83ee0932059c00f015202ca2f2c00f015e17922f5c931120a063449545db8de6203c40a84410ded13761fa83ae8847241c2118909042e254a211c23104322402207c2eb051a0bea1d4c31d13f10dd6149889a86e70fb414f8422869b0fb4231434b8bb6177a1a4c31d05da0ce214ec29d00f203f218bc3270be10b5e1dd83b9123d0566198894881b70cbc19d401f92e60b5c4bf4017864e0dca007c68b0cca003c00b801f044217ac31481e50c221a1422183df12f5007e00b8221002e1a3c291867708f217ac21e80db0bc6156400f866f02b218640f2834b0692032c18b807707be0ea218bc29f01f905661f3860e803f005c2f58677001e11e421e80db0bbe070c28d852708f20d342b5801f06ea1214317832102b2073c33982ad013e0b54194864a803f15ac31786210935006e491899f0c81005e31b800f0bd6005c31481690d09005e246800f003e005c2f5818900360d2c1a68613133a177418b861f0c9a125c26e83e507c60f941a58349074e04042f6840e8c9b11fc33a88f70cd618ba30fc88f0d76125218bc43d0a4e12541718479062e26aa309c48d09320774199864c8bd711542f541579396271200dc01b02ae199200dc3e50035055e34786190c6e0a7c20e81570c5d107623f8321129d055e31b81c1083a0c7432d81570c3e19f220ec29f0d76253a007c00f0d1d0d3e4af88bc81b7036c231400f801e1184382834f0c5e1a14332848b0536107421f86130cfa196c17582fb0b2e16742b5859309360f1c09288b90ce51076007862f064211fc4fe89a50c6d003e337868f083a1c1400786850cfa1994339848b078e0a6c2f4859f05f60ba417589a50cb6187c195814904ce0ab445b401b8696005c1a6801b13c51c1622c85ea8b7b16f42f146df8af20ce233fc8eb0bbd19de0e189aa82b3126c314812b0cb5055e0ab81588aaf11fc2ab467588fa19ca337c1c1091226aa28fc50f08be147a335c0b70bd910760a5845f083916ae05b85aa82b30d241a7848702b1194e24480b703b110761a4834f083918c62448a328c47021c0dd460f87da183a310c67d025a18a230fc68b0c3218dc23d83ed11c60334329461b87da125a26ec34b0692125424b83e509ba0e9a272c08709c918560b384988c27185433e843f0c2518561a4850f0842054431484430c2717ac34246118d1e0fb430c45ed869a0d2424283f707a517ae1a5834f0869157e2b685c70825036e06d84948aab0ef44ba40db891612341f2834b069a18c41f180db0cfe0fb430944dd8aaa19d433f844507da13743104555887e110c33b861f07da13760438610881f103c335866f08860fb430d80870c1d103e1f383e90cfe185422180870c450d6e207835a885b12dc36f442b885624cc2178978885710b42158934895f157c4444037806e0d6224fc4af09ba17b424f435386a617d42f5849082c3018c2aa405980b203a40b0460180b2180236fc0310dbd14e60cb844a896b157c2394045808a1c1215dc4fb057511260ce844886a712d420483b906a50aee15d8538926f2294115821f126d25f6197828906760bf413a494f866212344e845fb876217ea49dc195085a112230ec25b0c3921c626c89e4908321c449d894f04222412238c841093511b621f8244883711c4236841a82bb004c0ae495f8b96124a4a8ca1b0925252614a889a92870bd44e245178a1e145a004c1c10011215609f88548e830c94528435586820d5239fc741087e1cfa49fc327039d24f60be843a90eb0be443a45c3827a170a46fc0cd11bd248e198822e923b0cc44ef491b819a213a48ac7dd087e1f82489c813087e206235ac43f0f2503be24685690ad626742ef81df01de125a272c1490375) (ReplayFast.packedGroup 6 0x1c032890d046625c41628515058a08f451040198052255c00c894b041a259c015890d006224b401981ad004e25dc1d0838f130225e402f85b1095e17d44c58475005e0edc4908105018900ce00c894b005200cc4ab40318052255c00c894b006200ce1078970806300644a5802712ee14a44c280370b5217e42058521131a0af425040198056243402e802b121a0e3c4bc802912ae009c4bb8019059a14c4022892c803300cc21e802b121a0e3c4bc892f03da00a44ab802712ee25c401a8427087621c42d885b50bea26f4023892d059e047400c898d0c2612e420480311241011e2058448806b00ac486802912ae0e3c4bc802712ee00d44968519008b12d44c6403592e200a44ab802b121a0e3c4bc84d9125e09dc194802712ee0b3c4c684090a7224d42378a2f11fd00ce015890d071e25e413b82b70052255c013897700c624d402f85b10ab6127449682cd05c900ae019802b12cd00ce014885c805700a44ab803512e200ac1668211129500ae0148957008a009c4bb8047131612dc49688930b4616bc028821112961874490802b033616b42a4807b01ca249407980331301011e022803512e200a44ab8051004e25dc0158211042e252c4b382cd0186097449682c90336263423985ad0a9201ec07182a8808b112c01ac02900e900ce1ee805f12f100a6105890d006a252c014822712e100a601a894b00c2082c4868029125a0b7c02385290a4224d42d48985131a046c2ae8032806b00d4105890d008a259c0758a311249011601a820b121a28c430e892501ca248201ac04500c2082c486802712ee00a4496803514622494026807b0a8e26f41ce8387130a25e4205893b0bfe24d2022c20b121a013c0228971009200a4496802712ee082c4868981009e01144b882271296018401a8a310c3a2494490804d01160eec03d85450bea15341ab80a109460d52027ca3101d90116105890d05be24d4027802712ee0184014892d006a01ec2a285f508e60112030c20b121a00a44968199031a25c416f893480bb0e8c4c240298052014e105890c805300a44c0802712ee01dc01585ff126a013c029894b059a272c167897100d626340c980ed097201ec2a285f506ae0ee41dd898b00ba2482029c2270a4a25c2014c029073a0e1c0308984808f009c4bb85290a42261450b898c808b14844c640298a4a00a452b89788053009c4bb820b121a00ac4b8836f00a628c44e585ff124a24d4523819306e20e740dc843b0dd21b5c06683f50d35009e014890d004e0e6c4c44027804e252c014842b1219009e0138045059e2632022c04512f21344014890d073226140238935059616dc2f78395130212c424884f5131603844b34047899a00a44868027008e22cc08e8063034e080c10281ff0c220b0c18d404580520e144864029804e01144c4802912960b344b88073126a17fc03ac21b12ad01ce013804513120e5c4c2802912960b344b8819f00ee059c0dc821b12ae272c03582c1009308b44b34029808a26242698029008a26241cb898500ee0844113895712e228c416f8925072624d4076819500e60e0a022c049004e01d411f8391130a087c4ab8a5712f2134426689cb008a24440378971080e14e449a423f80ea087c4ab8a5709b601dc01383ad04561064488894a80eb009c1af822b1296011422640498456252a013c04912e208fc013898907320e22024c07512ce22cc2068957093e252c02484cd058a080c28ac2531441103611f80271312087c1cc890c847f009c4c4823f121a10344bc8a57043e255a24fc027131208fc115890c881b08fc486802713121034226c23312e11036013898909a224b44c2823f121a08ac4a58049107a2634206844d043e24d42ff8956847f08fc4a58027131210ae109842c847f20fc03a896704d2262c2668515124210ac01f8203047e009c4c48395130213cc268849e88570ef4215407580ea24341058027131208644ab442b872a260203ac02704622622030c5ff0855009e1cb802707362432013c98500c224b4013819b00ea0e4c492807701da134c1c1c04d00f6150c2d7805f1396255a03ac92d130a066c0138061124a013403b8075126a01c4037897912ae0e4c0768a1480eb24b44c2819b004e01840b38077130a01cc1c1807480e72494026807700e60e4c4bc842b06e303b41b842c180ee2614492861d124203941c1843b08561a6c1c9810e80c316cc003806100d624344ab88451296085c16045b390a6252c4e5895700920e6c486886d0583259c2d984171166086c160897090db0e6c48689cb10bb085c4ab485390a628c44ab444b889625c2429c213131221161cd8211121920fe1c2897889a70e0c4bc444b8a5226121c4c23312190d4e4c284db12ee0d4c4bc83a502160e24216c20b12ad0e262688213043a252c4b8803d04d214c4212898b131a24d420482cb089616c40c885f5125a10b4163892104b610521a9c3891302082c4ab84d3042608744a5897104d214c44c5835313190ad615a82e287fb0ff42fd483b8e82172c33547058642273a326c3210b2a165c4ce856b093206440e6460f84f61c12229c4890c990d6e18e860e82c300d41ad403b82fa114a00cc03b02c1002e005801886070bd43034277898209da155c30305550d5601a83548e0b0cbc436464b8656192a100c45f0401)) (q (ReplayFast.packedGroup 6 0x1a2423f8039020e0c0424684950bbe15ac0e68125039e0c241288167048e05544e782e9031e039c31381d50c2d0406007868908fe00e40838301091a0c2433189cf02020a343244101801e1a2423f8039020e0c0424684950bbe15ac0e681250cf6040432c85c5068e0d0420884ff0be2189c19482d4807300e421e8689091a003c23f867b087e111434186270cc60c84198868d0bda185c0edc08706f20fd443583ad0646038625f8020807300e4184830103b61a0c344848d001e11fc1a085850cc6059c34685ed0932185c4ce85dd01c20f1c33841db80720c0421e8689091a003c23f81ed0aee26742b585dd039e073424b8095024a0f9445f81db0ce107b601c86890886189c184848d068207740b3842f05ee0ad44778363004100e60f6805d007107b600781bd0d12123423f8345068e11a42b981250936198a01cc43d084200e41ae86708073003c0de868908fe123401c85df03b70f1c34641d588ba03920e3c50f11690406344800f117a04d42b685c702010586344800f088a05820d7c09509c219f20d6c3b10b4106960bb858483470da401040ed865e03b20cfc48907ee07041d886bb08a611dc06a80d908060072027c1c107e20ec435d847708a6100c027400f801e1a220cdc487076222e41ae83f107fe0f4c229818d009e0dec2f3419587e218120bfc50f0c7d02161fd86bb076222e402089d2801f18b4042817f001d063605680bd003905fe33d8445087e189c315868282e712241d883f10d76114c034801d0042023c1364085801e05cc3138663010a19c413286170dbe192418f817f030a068c31a408582e6189c0bf814b090e0214346417f891612343418a490c6902161f3847d06820d1404283c709c6177c32485bb065a19141e14173887a110c1e08682810b0d041a2847d07ce02141e3416986ba0fdc20d83d282030d041a3847b0825003e00781010cc5041e1a38345037e12340ed41018d121a0c3468101069a17742f4899d0b12167c08386350ca225f40658242820f066c34441018d1205cc246802b0cf6194423d828902d20c044fe40e1804a00340e381c5114203640c6400f8c5a0384007810106820d1c30b86710d120fa4245847d020e04940a5867b12a2104a083c68908fa122c1f48341068a041c24985df0b760f0c04e8649065a0742083c68908fa122c1f48341068a0652080c0e102fe052c12089bf146e109c17b819303620404083419382de05e403541078c921964083841503ee00020bfc17f044218d20bfc00f0d1205fc23d847d0ccd05fe344848f02fe177424a417f891e06fc1a383450b220d041a1819e801f03840c982650c62074c344817f001e18d20bfc48b024a0d041a181bf0cf605fc0cfc8a3114e0e04456419381c2064c0cf86df0d12122c30b86630c920c7c33181a38d0a19420c9c19f0c6a052c0ea81d30325067e0cf89a50c69067e344867b0c2e11ec24584950bba26740cdc6650ca1064e51b830f015a215402c801d08be218c0f0417f86820d1c1a2847b02fd0386070862681af035c5234169868e0d140df81da82ab0d1c1a2849502aa177418082ff0b210386070816902ce078c31a4165832617ea0aac347068a1a1c183830903b503863448343068e122c219853b0bc2118c24a847d01c218b40aa867b0c6a19c40b2861707da1a320c9c3ff009d05960c981e482ab05943314143808e1692029c12502aa050c0d1816700a5064e06b8192832b02541e185bb14450386070834706861a2431a848b0cb617742e4843302ce078a070c347068a06fc247816901c2173429d857d03ba0c242e9847b0d11064e06980470c6106361b5801c830b074c028417f8bee104a0b2c48f01c2059449141738c6a05b6110861682c30d041a38481025a157c443411d855a21da079c2ad05e628aa076c28710d103ae043810e81cb021c0db40e1868e0d0c0b48432818b01e417781a481870a0c3eb40b390ce1b3a050c289083902462e583ea80730d141a38534806300c401c4081865a075a03dc3ed148900360068090801f00340074041801a010203ac00d010101ce006866e80d700342f24063801a02ca030c00d0c95017e006862e80bb0034282405b801a05fa02cc00d02e5014e006862880a300340b6404f801a1882026c00d05b10126006861e808f003430c4045801a016a010c00d09590076010800d803a0034340403d927224a415e896480730b5c48c403785d60c6201ac09f108e129a019c3f3016e139a006c00d003900c600f82d70aa900760f781f305c100361538625020a040c08584a903de003425581ed0a4a00c41508035135e17f4130801d0a3a149c31c8033070a28942f389fb083e0db2019c5f308420614019403583e207b418980388067198432f83e70cb900c615081c1065a26ba017c329112d00ae22883c080531494211402782360154296401980aa022c29940118022262c00c8989004e259c0148957043e084c4868269129500a60138967003226241c58028804f00640138988802300644c4801112ce009e1188219085a2432008c02712ee00644c484b30022255c10f8213043a24344a5897106a600f429881af071a0e7c2eb898d12f2260449284f30772180402c85b1124217d412d89ff02c20b1c4964011803226240088029929608ac0294011939600644c488b30022) (ReplayFast.packedGroup 6 0xc0c2ff89428063055c23e80690062122c22184950bba17a44ce859f1246060a018c0310b3a164c189403180620d241868313906e0f1c2468796861b1e5c2ee899d0932059c18187fe8613122c3394305863e0a5e1f38295129d086613e86ae83ff1dac14a875083f30a24392402f838600bc17a81f909f9055e23e80690626038c1f4815702a6122c22184930bc614f41f482970fad055e189821901c60b34182807302ae11f41f4848b102607fc3f7430581c60b34245844308fa0fa424985df0ad6055c18442198626038c186830483f30ca447f823b03f2016c10c81e08633065c3c1431380d20c4c11086c486272064186c47d0f06065c3eb43098fde1d0439e430785da0dca0c1c2b905861daa0abc2f50c0e060c0ab430580d2054a074c0e90aa50b9e06c82e6832f0ccc33a418f864211fc2468331032e1254343818f04a10c0614981a4813f138c14a809e85ff0d9c1d742f389c6207a04fc31f11ae0c1404f42e780fe045216fc131024e0062154c293063e19da0cbc32105be0aa43208569032e16f216fc49b06420aa40ce864085b71c840ac87348483172c120409f894e027c448409b813a026a16cc16705af0fd421b418f831e0d2a10bc3b1042d024e3088092810b113c0424169890a05a2154c47f0c9909f613e80e30551068e0e181a2859f10fc31b42cd82f6054a165c3310d1d0b1e1988250848311fc249408988fe0c84343406984820f9401fc37908aa0c8c50484d706b2100c0708069017600fc00e80d501110b0e14d850284830b0c163848d0662090414184970bba17a44ce859f03ba059c376834905930c0c3e74241858e0b0c12086ff059200ac46d42c98662123424b85dd0bd226742cf81dd0692059c18187f884830b0c1638241091a11f4164849684830cc4246847d092e17744ce81dd02ce0c0c38582410de10b1e527876d0586293c36c82c7059317a42cf82b8858f118c21e844507821e4a161c2c30fad0b160b383028587239452787830666123424b85dd133a06040ee4297903e0a5c3dd42c18aba0012096c12d0cad0af613d86e085730a0428142b5865e09ec44d429789c609fc27c427d84fa1f5414b879c84fb0a2c13e87b885530a7c26382930f4108a60478a38843b1404154821d04510aa64a2820f12a5085e1f882170c090a9e23e86fe815727bc0348860812700740558092850711f43ec40f5847603d20ffc12f088a07fc249403f874a00fc1d642778cca1f5a0bdc17b05620ab417a81fb004101c61fd843500e22832134c579078d099614380da81df03bc2a540e788fe039a127c47f0e79091e23f847b0e71061e1f4820482f705ec22c81868487071444f41fd84da0082078c2a701e1061e1bc893d02f70de422a83230176008426b817b03fa0a9c2ff89dc82f7135c0c3845506f205ec29584c901120eaa0bdc2df084a05ec3cf4241863a041a11fc4bf06d903861bc886b01c20eb2027c489009d08f624688e084630a1c14f86ea843328c410c422d87da0fa4404411d85ea0472113c46b0871086615682e6842f13a4010420d88f61b2a100c3b3008d05ee20b854f075502ee26f8020811f05ec04740ab815602ea0c0c16709ad05de23d847d0f0905c61fd84850401023e0b8801c80db11640f68a4b02ee21fc0c08a0700da11ac00e808f0101081624685410cc907fe4e680c48357160c18e832f04720ae418640bb817600720b5c16b05b600120d2c31f07da11f404e84e303560f1c23383c50b7e167c2c381a483570c7c2ef85e90b06167c0d2c1a5060a25220d2c09d09c6093a0a9c1a502a61b320d2c1a50d9a03743e38835103220dc3f0832f129216542cb859b133a15ac2ac8665149a1e5c3a5818503ca209c065809d035507ce19281ce834b20d441b88190d9a07cc1f681a50f2e10742b8874a834b20dc40c86cd07da1f8419785710e960c8419d859d0b26118c21e8657024a070c0ff87ff026a20bc0d283fd0407142c01041ff84c603720f9c6cd01ba209c41a847d106e0fb440c81f30f2e238c06687e083e71f8407681ef0e9507c625284ec83df01440f6c32d119d069621081a387fa068a0b6c51b0375058650c8a4c82ab094c12c831a82a70a6440c4137823e173a013c4e30c1d003e00780268033003c00c4005801e0012077c00f0a5903a6007852e80630cc41978766803f00c400f40dd81ba20d2039c32d00e5037607486cd01ba1c1c40c8837053e03bc19685030b3a164c1a6807311ed03d61da888081df20643f086cd106e0a7c1f687c7054a26d441384e3013a183a06ec6cd01d220643a588370fc20fb414f847f0642079406585570f8e1c1c26287ff065e11c4096882f0a1e0bd406e40e9906a1b343cb88190fc212341988665133a16542ee80e90f8e1a14190831d0e961ffc2b88429104e23dc46d83e9092503a6143889a81cf03bc07480e701ea238a02cc153144e02ac02c81e2820f0a24080c32f13a100e633f83c6801f00e4331868d001e0cbc328400f801e198c190833b0512194201cc0390c4e003c34481010b3a164c335802b0d05040601c86270cc6058433d40398b3a164c0808039001e1a2433d846d14921a0a080c039034a117c2ce85930b2e15ac01c800f0d1211fc3318683064223e424d848b012a049424b83e5117e19c409b816c807318d43318101001e)))) (q (q (q (ReplayFast.packedGroup 6 0x9ec14487cc8107122c0834057863e09ec446404f84e209d40f38056805f00bc027826301060b3436087cf09160cbc02c81ef0e6d020e01782630d82013c10c802f04c61f3c50282650b2e15ac3d781a5149a1fe40c2873680b311fc19085ec809f1f9c40186d1050e00bc0278059059a0cbc245874f10d203a4416843f010620ca027c6d1100600bc17c80dd07b6052451381e5009e15840b640dd91d209942cb856b0f9a29343a740838346147a027c3db1156289a026c8e911da273a017c04f0d3e03ac027804d0dda1bc401783ed010601a415380dd09160234083408387da040c06e848b0dc6291404186d482071b8c19782b50b2a1624085408d863e1b8a027c0eb0016070c04686c10f9e0fb414f832f0762013c166817b0916110c112837301d2177417487370b121224334832d00e611dc08f823713921012027c6c10f9e0fb450287af04ca165c2ce856b0b262934112804f0e6d0236075808d0d7e00bc005832f0512141c35c833b0b2a16742c4859302061a8c08580dd0612145c106410b93ee041606586ba8207141c19d859d0b26165c2b586b9062e195c33586cb024a054c287888a811b00bc0758103053e0fb400581c30f460414195848902160d342f1853d112e023427c84e10ac5042e221844502a622543ee41058e5a079406585568207040c166844305e20dca081c32f053e0fb400581c302060cac08285dd0bd216242cf82fb05d208dc44b4105844a013e027815282070fb447481e504ca032c2cd8559053903ae38586d110061f9c08e832f050e0374245844301d21d3c214883308f6273c18f802f0f9903a623f870481070cac090407f866203aa000c001103900561d88485119a271a009c2f702de2322003c45b06ba0052000c80105d6088418e800104f21e6419883370b2e15ac009803f106222f4003874c807f02e40d640138002004c01ac489016e0fcc4668032803f0fcc4ea8145021d004e13c80010f321d3400987e4802b0f54261816880270c7419883370b2e15ac45e88310f9606fc0d580950359001e24484468003088400080070c3a00d40f0818b020a0a8405a80b10616272c009806f02b614942f5400780020414150825f04aa096c3cf800714422802003c8af042a210a000c01f00020054150803f139617fc003841705c60c3c277403f8542007c0008015118e28bc170830f04d61304010401f8a4a0006000803503c200544b7891712da007c1fa896a803f13cc1de882880030fd4041820b0106040c03f8015003e00d40c5803f0c72000431d83bd0fea1e24403835b1049020e07480150f3e007e2a7801f105501fe150801500fe042c458890b130e087c1158955128e0b740aa407f810600544c3807f128e084c105895480ff005445882a104b2094c18d82b3047601fa041c08301d3295c29383ac810700544858987043e255200ac4e101d213c4130825704ba0054510831b0566149411d879f00ff020c03f801c81d303a425e84ea81d303a427841e185de0bc43f540e984ba03a44e58065140103a612e821c819f033c14d82810fc5033e3e982851035015e02b80e9019d016e065805b03c10afe24186f285570a24138424b810e0f5a09fc2d10361048e159813f02450926150811283eb0dac1e941af849606bc12441cb823604cc00c41ab8ad624fc0e58465035505ae094816a836b04fc02480630c15064e11c82b50d7a092a0c4c087109900d601a882a828b036400e40eb8642062201ac0351039035e22f8a370296064c0da40358e1200d40a288390fca0a2419784e103ea1d34190833b0b2a165c4ce856b01ae02544d287990c5620d42d380cb01d507d6144832f065a099c05a880103a20c741d482eb024a16542cb85890b1a0bdc15582bf03ea09ac11bc237113228ba0a2c14510710c1e22f8622828b051418342bd8476007406c80ea828b0bdc0a282eb057a20020a2c62b106a123c17b87e506620a6c189859b0a7a05143a68321059600440b3843105ca295c4b44145808a02d427b84f909b60f940a2810e862727841d483211002099c3a6414587c2051201ac035107104264c78109128101f603e801c860f08843cc4035879a00d41e684f10e120bdc150829b132e0bac3a68801144e064c18142e787ea0b9a15ec9c50bfe181a15cc2f90517021c43940c788c2031a09ec13d029a0072075c3f501d500d614587c9006a1f8a145c7cb002e1f9211dc23b13a907ae22b82d683d307a40f5858e8463123c428833a83f707ec15e86f883f70a2413f86dc831322f4175833481af120c47c40d3852a0a7c349404d809a1b941188694809b0a2414586988017060c00580d7006201a4413804d11b60c242ee85e90b12167c40581e5019620b44be87d8809b110c026880b0ff220b418386c680d70a4c1df400b81a60ab406b832b00d20c0c4a182f500de06244f9800b099601aa069c03100d2209c06988e711ca0d6c3fc40d791e601a40188827061217a42cf882d0586202a069c0690062209c18485dd133a1e34491880a805f0bd4156802f03f601ae2848020809b035c0f280d3009a050c023830f015e01ac02d812282af0ad43b6403188fa01a401881570b3a164c184822102a5055e0348157006208840a9822108860c4c0c182b90f9d0c4e1768349065e1f9c1b986be861b0a2414386d08307) (ReplayFast.packedGroup 6 0x20c0b083cb0d9507e615b8023066608aa0d2c3cb0e8d039615b8009087a008c199808305f2122c0d2827b056a195c2ca8125133a07740b380e4834b0adc0048083084e0f2c48940dd856e008c19980830012122c213830302ce09440ee899d0b2a069447480dc83eb0f2c3e141a58796069206ec0dd0675015e15a86bd00ad05860b0884883770cc44a483750da106c60dd81b1087a1c320f8c31f0bda1b2a0e3c2950da106963d9843f0f69067e05d852a832f0a344fe4195887e1f0a0b8c47f0e4d026e04d86a90ead020e15b808282d311ec38141558016055424582a70e161b6437186fb0dfe0c7c14a833107ce27420aac00b00d21c1a0a0c3b1032904b604281528227220c2ef4105864e11fc0e640ef88fe1b52046c4850762036406a806303ea0072041c00900c200bc04680ef0df6041436c870b065e122c1448113087a04b436a847f01ce143c041869f017205a2096c42711ed044e07486d4820b1bec21486d9084e23dc381847b058a0b1a077c443001603bc0aa8105032e063c49188ed133a1d3c2ee8225069a0f9435183b10172274a082c44309161e6c197828901d21c72077c155049e0c62046c00909160184017808d01de07ec37d832f11d20cec2ca899d0db203ce16281dc81df0234077847f004e093c39380dd06661bd449140ef832e03ba046c10503f603cc19986fb011a10a4381408d891611ec21f808d139d04160798429066608bc4ce85dd0b2a065c167880d056a1f0a079c6d901de10a411b40ef84120c242f4859f11ba1e0a033c6a300961d3a02fc43d09c9013622c8212804f11fc38e4009801220dc004815300c200bc02f8797004e206403382f9009a1d2a013c153103203bc1338a27012a009a077c00b0e0d01361448333091a0c8432b80e90676049421e804d0b29019e00586d30dfa0f9c050405f8012054c030802f0f2e0ccc40c828900be087421e806705f21d2c1908657067604942ca899d0a6e1262033c74b031e1c1a02fc32b0b56122432980b70282019c1f98033047609b402f80d906f621e2033c0b7091207041d883f300660f4c0f8840500cd002600480f2809b021c4ce8615036d0026017806101de207c3cd8009009a0b3411f81c711da0fcc02680b9065e041412582790226032c09688d8820b12342ca899d020a077a026c2b1009a170c22c8171033e0694263419f91da23a41d8848d065e092c4a7859507ca26740ef84990196059c1f1837f033e018c0fc419f891a23a434286d0809b0214026819f01d50136246832f025a0132125c32f06760c843a7419f831e07ea004c06101de207c1958489033e05ec26380090b860be422c814903b21aec353818c844711ec419412d90661114385400982f6225400440ef80c200bc077812d01e508561f386c681e703cc034412d825a123410a41f98042089c1364009833e0a94004412d825a05c422c85c303f2069411b817b0446165c2b588e90e3a073c3af80990d5907e62e1832b0912212c0a481d9015a06340478860825b071c0fc82cd033e1e4c144832f0db204b438e41f9838e0a2411185970ad607e40cf88e90db21c742f8879283f3071c1528009136a07e434886ab110e1a8211bc47b0f25088e15a875e81df01840178783044608dc03482b101dd08de472821e844700bc0308783046e088a11fc5c308b206961f981a4846f0ac407781c70666203437d8813088a08ae1628250844700bc0308783010a203410fc6c500970fb4102400980220ac41958489067a002402f804b06fe257426a83770b6a175428884fb12ca143401040ef88b20fd4077421d891a03a43a5421586661aec06581df0af626742c5859512f9084e1fd837907ea021c1d3836504520ed406a83e2834b0de404386bb074e036406a81a4804f1f1c013882684130824144827b0eb908263c0827f0ea907e61f687810eba1e4438d847b0a7d078618f8684830b02e412540618f9e008e0c2806100461f5a0d2c3610039008e011832903c2008c133872d08fe00bc3b6833101e624540fc825081df021c07040a381de028a0b5c23f0759018601183cb005e06943b681850e5a1f740b580e30fae0cc43d1864f091a01843f385950b2e0a544ce856b0cae12640ef81cb11f10696011802f0eda0f6c3ec848d00c209a43f3418580460694194818503c3054428782d4830b00bc0c281e10ed906160d2817b004600bc0a486690eda1f5c35f8185122a1f6419883e90aea07e60b382c8834b00bc0d2876d085207863eb86bf03af039c39641a5805e1db43ee87a308f612343eb86bf0fce0cc418f85ec82d711fc23d872882070c9c49f8097039a00b40b540238f9e1bb401780230eda1f5c0c7872c80c31f5c3f381590f45008e005802f004616ac0c2876d00c2067c0814061891a12542ee899d0fae18541644023801612241958571085200240eb8219054a01840d2843d02060df40558022834b012c4b085230a36258c4b28011099e13ec28986030afe08244a6806f0605061623d87dc82db0c7c14a847b13f9056e38f82950e55048623f812082ab15c4005402f830600bc3f7412187da088a08ec00b0df5042e21f8812810b0fc404285848207040c22184450fb5040e373843f0dd1013e04b804e805f08840174083801601a437f86d50e161c1c1f38321010503ae13d81f881bb)) (q (ReplayFast.packedGroup 6 0x69418e804f0e2a1c3c1f38107091600ec38c4015934a05b41f9875f08fe005404a88f90ad6165c0ab404d8ad623ec088402d934a1e3200cc9a50ebd0036006800311e60134198848d092a177c2f4856b0b3e00b400c891d05d6002407287ac8033053c00c402d809a123424a85e90b3e177c2b5833104a22364203818b129200b2026c9a502da01343ae878b094e15ac2ef824500761e52027c47f08fa1c52026c9a50ebe05b400489a5034a027c207859d0b2609140268786801b000c0048485001a0cc4051804f08fe029439587250e6a08e418f889b0b2e160c0fb81ae809f000c00680a3091a013c24a40a38146028423183e5010e0d7422e80db8282191c1d740a3880e028c23f81ca814712340c588d9058e12542ef85e90ad6167c0ac802d829e00b2006c9a503f2000c4d2815b063a00342f480a30b3e036c3a8400d934a05b4122800d0f2d028e4d285e90b3e055a050c3310bd2167c1d4408b91720dec024404f829e002410187ac805b015400482db0c7a126c47c802d023604e404582c0806f26943c14003800626940278017091a00dc39c88110f6600e44024037934a000c0278017091a002401b80a10ad6177c40f83c71015005e38987550f021dec00b8760809f000c4d28813009e091c3c18813091a12542ef856b00121cf445e87ee814304140fa404f887e1aec40c40378e7a000e02780a3000618240758133006e02843e088bd0ad215ac4ce85df09320b3c0b382d70f890286190848d01c606c43de8643078e0f9c2ee85df11c602844ce856b025212620d8c331026a0a6c32b40378146013c001860901d604cc1988103036200dc41041b18c1203ac0998331117a04d42b4856b0cae26742ef827b09320b3c0b381eb0fbd040e1908159052a165c20e856b07ca073c04a810282670c8400481330f4e1eb41f381c5129d04ce2468009040612544018159013e16543f8899d087e126416c87f281d7182400c831d01d61c8c39283e70536253a075c6090032053c24681b1092e0f940758745087e0d643a440eb891a05641e385950e7e267430a82d68033002439a872f060a1c82001c04f014603ac00c80030f860c8445e856b0b2e022617586408007028c02780eb003202240c5800310660c8423f8159052a165c20e856b07ca073c04a82488253073416f81ce8207021c1508110800711fc1db8331091a038c45e8135087e15a42b58657133a177c13d82950932077c24b805507de17042a883cf00050066044800900321ea421f86bb0f55006604480090ff6038c0c5843f025210fc23f8331091a056400c85950b2e08e44ce85890ad612640ef80550556079c08141298d761ff200cc32108fe0cc42468159052a16542cb8657133a15ac09481330932077c0e780190d761952101c331001217a42cf81c511350226190847f066212340448251092a0ba40b385df0ad628a40e641c5851a0a6c3d640eb809e1d1c075843f0d761d2a0d8c5e90293167c20740eb934a07140a4404f809e028c07581b1134a1d7c0ffc78d013e1e6a0d8c9a50e2e10fc38c83f506b106963bb87530ee2027c38840eb81d6013e07189a5034a080c18e81f9036206f40ff87590eca0ad411c832f0b2a165c32b8589035604c4093804e83631c5c21f81b0840700243b9843f0d761dd20d2c9a502b605b40fc81a5048a07fc35d878e83ff04d432b81fb865e1db20fcc20903fd06c635d8718827f0cbc33c40a3934a002421e80a30c1206c40fd813f091a12542ef856b03f104fe21e876f027e15ac2ef8459048a1dfa0fdc1b10e7907e608287b303eb22f43d24105894e041440281350fd107c600487ae8397002439b41b18146182421e81b1091a0cc446c8251029e10f430484950bd2167c2ef856b01c62694004814901ca03a424d88f90f5218f43d68289039506c6051843d01d72694075816d034a01f42314151856a1d8c04f876a81d700243bb81490ea6027c3b840a38146091c21e89a50f06123424a85df0ad606c40a880ea83631cf4051c43d014606c40e2c8ed029d06c605189a5087a05b40d28245038a06c422c875a838b115c3c741b1917a15ac2cb82b508b21d9a0d2c5df0bd215ac2cf88bd081e1d620b6c9a50e39028e21e8161066212341db89a50012052423f80e911b2125412885df00aa15ac24d88f9023600b4045816d0c7a028a0b6c48d08fe12542f4859f02b2200a0b0c9a502b700243bc4151917a204a0a7c331091a0c7417586868293002439a87310e4205b4388413f8e2622f43be40eb80121fba028c1c307fa080c07580508123024424b410b8ad60faa075c14f06d616e2072c949094e1fda06ec0091406203a057c74f07da1a8a052c0eb02b501f63cd83e70f19017e0a88306804f002c36c4023838a0ffc2e840098012017c15b802f0106239c1ed802680130adc0048023005e017c03e80a501060f2c35a40a5891612542f4859f056a1e0a03ec05f056e00bc3af405f8106037442d808301ba0be40fc805f03f201f404183cb056e002421f80230666122c085831f03e21a14364407d80fa0adc004843f03ea020a03ec2b7010603740a4832b00460ccc17c88df04a2059c35c8a27027e029405781b1055e01f206ec08301ba0f2c47640dd856e020c00480dd03f210fc0b080e50349058615b800903f210fc06e802300ce) (ReplayFast.packedGroup 6 0x11e447688f301720fcc13688c30041003e246831d001e1cb408383e70e85003e198848d063a000c05c872d05120cec4fe8595133a07740ef8167019610f40d682d7001d018e083872c80ab088438e404f83061cda024c48d092e17744ce80f2806309ec0c9402d853e0cfa011c2a70e11007e0c580828017062c0054019876e00c200bc0a7047500560e18164801f1d1c21f874a801b12340898494800700343dd8003002a11f400689a500121e0c362848d07d2125c2ef8583013a1fbc14782f30499000e00b800d002a0bcc00784f10006002400f814b0b4a27fc4a3801903ee1fb200fc00f09e2003400a82f3122611844c1401987ce1fbc0fb829102110056006800f1015003600a8019001a0024501800f0f7e07c4246801f08fa0f1c24b83e90d6d003600b800c803f17a42cf8088801b002450180030032123400a8461001a007c3e3400d810e052c18381b305d2003200fc019002a007c043846108fa0cc417b81b902ce0654128401f802a003c3df4019934a00543af401788b2076a00ac01509ae05f400ac017003e000c00c8015055211f418f82970da1007e00b80030032003c00a831f091a1f6434286c6802f26943cb800f134a239c18f848b002e007c35286ad0eda0fa4080401f8006005400cc019063e008c23e8297106e11f400f847d063e0a5c41940238032003c413800f11b6208c00fc31f0091006600789a50f1a1e5c00789a502ee002400c83e70f35006624584970bd205243bc4017801e00b200ac2f701ad003e001800f091207041d885d10802090c22b83f101c207f40568074801f005c00780150006054c24582cf0d8a007c406861b1021005e2ee899d001e269400b82770f05005e00780150d89003e00c80091406005c0078003002a008a00cc00f0662005c00485e90b3e280c13e833a801f003c00c404d859e00ea00bc00f002a1ae2007c00f063e0054001801706ea16742c980238382008c0a583fd00420da428585b880471234342803b059e1f7200bc00f0006005400b815308b206ec0118595013e0832011c331091a0c7c0dd86d10b2a0a544ce894f03be0f940658358802f013422f814b091206ec2ca899d0932059c17b8023036e0b941718065002d013618f820d0d96012621f8196801f003c00189a50f26007e0a5814109861762007c00f002a000c4d2801f0077054c01cc1c10912174420083b1048605cc26b401f88f60a4c245843f01ba1db2007c015001d005e0c6830f03b10056001800583520c44318813b03a602dc4ea8075003d000e00a80050006032c4d28049002e123401c833303be15dc2b5803b0006269400280150092005c24680cb00720ccc23f823d07ce202a01cc7d10f3a00e43ea4049800a207c00a80050006032c02487bb02421b12024c9a50006001400a804900121e0c065848d0fde204c45e85690fae2674427404987e6035406c808d00920d7422e83ff136d00de23e8186802b1cf4002c04d000a00dc246800301960cc40ef899d0b2a2474073801500120bac358404d806e0014246800301960cc40ef899d0b2a0c84146833a806f26943af8015134a001402686ac802b00140018015091a032c19881df133a165448e832105d60cc44ce859506760a04030401580322694002801503fd008e0b78122802b001400189a5001207e400a87530ea20cbc32b813507e61d642428023011900560b0847f134a055c2cb856b11f222f404a81ad0f250016001816d091a032c19881df133a165439382b50e59000e4d280090006001400a847f009e00dc3aa86b30f621e9424683e90121013e00a847f000a26940018009006e1d5435987a50f72123419283ed092e177c2b581cf117a02540d687b2806f00540028003006e1234362807b103d00de0028036802b1cf4002c005134a0054190847f01ce013c04d88f90ad6165c132875108fe23e42b5859701ce0542027c015000a000c4d2804d009e122c35d8152809f039c3ae83ed064211fc0838750809b039c23f8099147a0a4c25d856f0ad60ba42ac85df0f3601ec1f6834d091603fc21e815300ee05f40dc400580061ae400181c70316000c00a804d009e0cc4246832108fe06f44fe8657067604c409385950b2e26742b5849903be23e41528055012e22740f48011000a10bc465404f80121b02026c9a500061ab200ac009002a05b402687250e420a7c1f6831d02e2253a026c48d063e1a14396401580061a8a007c9a50d5900360b382ca8007003440f8003001e003402680148007000c043835d08ba050432384dc809b1eec2468039101500ee3dc84a710110056006873c801f26943c1800d80761f34001800d002a00ec3a7808b06420cc424681bf01c600243f3827b0d160ad420e86570fee19b42ca859707de04c44ce81ab0b8212640ef8097001d00ee00a800d0006013402780630075027e30685848077021c1fa803b0f7d022e21e83f3010e0d7406d4063887a021c1ae83f7074e06b41bd80a900c60ffc045404f8006003400a804d08fe040a026c48d087a0024026872101420f1c39182f700ba0504323852a809b12340ac859d0b260f1c3a181590b2a267421e849902ce0bdc1718315010e0d741fb81d5074e0dec0da403b88fe12341f383c7083a177c13c804c802b000c4d2879b134a005401d875f013e1e3201dc009134a))) (q (q (ReplayFast.packedGroup 6 0x1c0178003003e1de40038003003e0184005848d001a281434286c08007001c00181830011000e003806100160cbc2468003001a004c34282870cca033417e857b0b1609bc103894280271b4400380610016000c00680130ae2020c166828901be1234197806701d2195c21f812510de1b2a009c00d000e018400586d111e20cbc10a8048801b002c00380610d82039c01b87370ae21fe2004c02f0ef1000e246800900061b6c0f086968017001c005800f01061fba005c0070016007c3f7400b800e00bc04b800d00161e0a006c0a10df5002e005803b084e001c03086c50096237c37c87ed02fe004a005c007005e0184472821f01a9001e00c800708fe002c379801504420292005c0150442001c00c883b0016028c003812b064a11fc3c18813088a003200cc0210032001c01c80250016009c042874a804f23b438e80270e8e12342228494804b0d6c38e402184420056003803f002a20ec0104015807e0054010ca4f02a50056003800b007e00641d881e503c6070c012848b008e121400a81a307fa008428583df01820f4405f804300820a8c10c803c808f0c74476804c807f0094003803f08fe063c41d84c5059a03da01fc007004a0bb400c803f059a086415289590a4e2584012800705da062c00c803f02a60c7400582b7010a057c38e892903221234165403f85da0d6c22180a8804b00940e18019000e062c00582b7076200e441d812b02a60b344548219054a234a01cc0190e79001e0038221009e11fc01c803f0d3e1c2c376809b07da011c032404f8072006436a403f8df600e60038039007e000c18e800f059a122c00c82b7009a013c36887e7061a03b41978657105a014403a404f8032003c00182cd09160c7401f804d02f6013c028807b065e1afc3ec863310c9013e02783ed0d7e1b2c186813e809f0c7408387dd122a0232026c74f015e018a01fc01911da01444794039800e0064001824f001e0b34245817b0e7a207c36283ed0116125c02885df0216202a003c019007e003c01180ef00720c7436a86ed014a1c2c144833b0cae165c09a856b0e0607cc04a8006808f122c166403f807200640268003059a122c00c80a5007e011a026c09f0da9011e38e86ad00b21e6a01fc48b063a006401f868503ad00fe24580190d461afc18680e9087e013c365403b859a034201cc089004b006412786c5015a207a00cc019004602dc00380c900330064012803f008e00ec00582ed007204b4005844306e61f3414982fb0b3215940294039809a054c01c800a809b110c1b982230f9a01ac184403b804a035c3768047004a035c00c803f01761c2c01d86e306021bfc18e82650b36156429e81a30762016a01dc02501ae00fc00c86e306021bfc01d802501ae1c0c01f843f00d1011e00c802501ae00fc0e086d10d3e1ae414a800b05da0bec2cc8565009a01c4023815280e3002c2218052809b00fc01280190d721b4414a80d70d3e0bb417d859d0b26002c02686ca803300640398024803300940bd801901ae00fc2b888f700161c2c034c2eb06e5006601280d70031009601f806900fa02f400181c1004a1e6c36c86ad05da0dcc21e844302a622a445d807104010096246803f063a0704012815306b61a7c34286ec817b000c0aa407d82f6054c2458571007e0c7405e879b00fa239c083876c817b122c01f831d066202f434287e7050617b205ec33109161b44478807a80d301a40a9803f017a000c47b80d30db21ab417683730f35034e001848b063a0d6c19880bb02d2273a05ec1530ae200fc18e88db0916029403d879b0da21a143f3407b8bda1b1c03d86be807f02f401180b701a6001e1f9803f000d034e05e80c9801e008c15b8489016e070401980a7147619a44f840c187be032205ec0bd00d300e403440bd903e034c05e815301ae1b14039821907da04740d183b10df6110c23185e30ab214f402d405380a6116c0cd40bd81a6035c2ed81530d8a070415b811d09120ec42e883f901820864245881f023a203424a85e30a7a15642ef85c510261bec097841306a2016e24483ed09f213841ec80bd00b5030624481c10ba219a4060811f0b9e0fc406440d783de000a023c3fb1152114403883b3008e050c1e489b681a7034c40f40d58d861e043ea822d0409034e069811d0ae2086415286c507da26d2069c003014202b436240d180061bea056c78300961f5a02dc095015a016c07d40bb81a61a7414986e081531a841b9871a814f28ec09b85d080d301a40bd8002814b0cc40fd40a3810a2062050c8e5101a1b7c127409f8df61a7c07386d881371bec34f86e30a7e1bb204bc00300121bc2048c3fd042d023612088bc811711fc04540198ae21b1c00c869e8117204c489834e804f17a42cf8349065e1cb2011c00f00161bec005800f0046020c3784023801e002c01386ed0dfe123418e800b004601ec3854089801e1bea03dc3e7020d019618e81070e15009e110800f004d004e408843f102d003e001800f0392013c1fa801708c2021c17b8013030601940bc85ff003a231c01080bb05fd019617b82e500ca058c4e5404f88be013a03ac833026a200a032c08710bd0176086813b002e051202ac4030451003e0078003016a0cb40e8813b03da0af4001400f8e7a003c3a7404f85ee0174068819e801f013c0018055001e) (ReplayFast.packedGroup 5 0x4600a801305ea0c0c2138221128601bc4f98011000224a44ac8199033a240c4b083990a36256c15d8964806f00dc0208042806f0bc4177803e806300c401f8321006d00c618e8325007100ae01580470016008414d82f1006a0cbc02980270442004c018801505f6015400c8599009a0afc2b2804b00ae01cc024405380160cbc0158047004208bc4ce8595058500ae01580790026014c000c0010541014e015807900260fd403b800b00420a6c08a81171462253421182110306231449c402b80160bc4010829b05f616642b28183003200ac024812f03020682018c0250016008414d82f1002601e417d801500a6166c00c804d0b0207dc11a83f111a2250427980310069015e09784410189015603c8299002a0064176831d01c60084161859b0ab201540f283e5019603e452783b1012a00d40a989d3065e012409784410acd015642b80fc80a7027400a801903ee015c01a40458442004a020c2eb00810006000894300a60004194801700aa02d412d804480ab014c1fa8a31021d014e000820b1285011615682f502320b4c022850f02b900ee14d8291007501460058289006901164e58840803b0a1c19081bd013206ac00c401780a60164022802f010e0074028801700a90166043801d00a2005c000805580be0fd41458461027a05341bd816b018d014e00e817d0311007600e805305f200bc022c1ed008a02d4196805d03a1007600e805385f2000200ec3f5010e045408b80b1002e036402a801c80a3061404380b900020fcc00b810f01b204f415c40038006033a000c0030001013e00183cc809b000c415404b80061d32024c0031061011e00188348087000c37b404180061bba01fc0030fd500f600187088077000c3db403980061cea01bc0030e6500d600187e4805f002c0018021044220d43a6879900060cc4247880100020bdc175829b00fe0ea44cc88310b2a117c4ce8859132900860018838801f002c001800f02a600845018a4904321da4012879900060cec2ca85890fca03344fb402780061e62012c0030f950086007815300da008422c80ab010211ac21a822707ba0cb40e881a701e2004a010c00f02a607b422c832d01ea023c43f8a41044e0cf41bf80208047000c3804021828e04ec049400f801e006400fc003016500660018800802b000c433400f934a003a009c0030d9d003e00187e500160c7400186cf0f32003624786848017000c40e400982ea26c2003c31d04c9000e003802f0006003c04187790016001c001800f010600240c78023001a00d439b400d831e001c39b8023001e122433481c101720fcc1d889d3014d002600786f08007)) (q (ReplayFast.packedGroup 3 0x9c1ad8018801b001c01c80430089002601d8020800f002c0258321007e0044010801b0026007c0a9829f006a0064003800d0b2a009c2c481e50012032c139401b8042004401f8221005e0c0c0b380a500960c84013804700a208c2008c03f007a006c010804700a2004200dc0370036012c01881e5001608840e1801300460bec2cb8021019600b401a803d009a0cbc00e8815004a024402440318016006c01880a5067216544ce803f00a6009a00dc04b003e00fc110800b007a009c00d804680a700d401e88d5008d010e00a800e8047008c061400f81c6003a020c017007100fe3158039805600f200dc3210035) (q (ReplayFast.packedGroup 2 0x402784f10012266c043890f04660bdc4cb40038006002c009800105ce272a001c003001601040094003800e000c00580130c8e00ca001c003125e002c0098001001224e402784f11326149410789968007002c00980010052000c4a689590436240a005c0e3001a001c0098015001e00f401f81530016) (ReplayFast.packedGroup 0 0xac01e80070016004c002800b0026005c001800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17339 : (runProg 6 (evenMask 217) (s17339,get4 s17339 0) p17339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h62 h80 h84 h91 h100 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u91 Z1592 91) 93) 127)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u91 Z3032 91) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125) 127)
  have u119 := (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u55 := (R u119 Z2787 119)
  have u117 := (R u127 (R u119 (R u103 Z2827 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2830 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2833 103) 119) 127)
  have good : Claims4 f s17339 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5645 u62 62) u112 112) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z931 u84 84),(R u109 Z2121 109),Z3856⟩,⟨⟨(R u100 Z176 100),Z6182,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u20 Z1206 20),(R u45 Z2336 45),(R (R Z4686 u62 62) u126 126)⟩,⟨⟨Z380,(R (R Z6780 u16 16) u80 80),Z380,Z380⟩,(R u29 Z1472 29),(R (R Z2969 u60 60) u62 62),Z5036⟩,⟨⟨Z551,(R (R (R Z7466 u16 16) u80 80) u123 123),Z551,Z551⟩,(R u100 Z1846 100),Z3512,(R (R Z5264 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5798 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u20 Z1000 20),Z2186,Z4100⟩,⟨⟨Z269,(R (R Z6310 u16 16) u80 80),Z269,Z269⟩,(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R u49 Z2492 49),Z4751⟩,⟨⟨(R u65 Z447 65),(R (R (R Z6944 u16 16) u80 80) u123 123),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1503 29),(R u124 Z3093 124),Z5089⟩,⟨(R Z586 u16 16),(R u100 Z1863 100),Z3620,(R (R Z5427 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5966,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1107,Z2246,Z4336⟩,⟨⟨Z293,Z6378,Z293,Z293⟩,Z1335,(R u113 Z2552 113),(R (R Z4836 u62 62) u126 126)⟩,⟨⟨Z491,(R (R Z7403 u16 16) u80 80),Z491,Z491⟩,(R u49 (R u1 Z1669 1) 49),Z3339,Z5159⟩,⟨(R u109 (R u93 Z654 93) 109),Z1945,Z3689,(R Z5490 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6046,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1136,(R u124 (R u100 Z2288 100) 124),(R (R Z4538 u96 96) u120 120)⟩,⟨⟨(R Z347 u87 87),Z6470,(R Z347 u87 87),(R Z347 u87 87)⟩,(R (R (R u91 Z1408 91) u95 95) u123 123),Z2734,(R Z4962 u120 120)⟩,⟨⟨Z509,(R (R Z7427 u16 16) u80 80),Z509,Z509⟩,(R u100 Z1751 100),Z3427,(R (R Z5224 u87 87) u96 96)⟩,⟨(R (R Z771 u80 80) u95 95),(R u119 (R u103 Z2022 103) 119),Z3760,(R (R (R Z5575 u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5721 u96 96) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z962 u27 27),Z2150,Z3868⟩,⟨⟨(R Z188 u84 84),Z6238,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1210,(R u109 Z2364 109),(R (R (R Z4703 u62 62) u112 112) u126 126)⟩,⟨⟨Z395,(R (R Z6787 u16 16) u80 80),Z395,Z395⟩,(R u29 Z1476 29),(R u124 Z2976 124),(R (R (R Z5049 u62 62) u112 112) u126 126)⟩,⟨⟨Z560,(R (R (R Z7477 u16 16) u80 80) u123 123),Z560,Z560⟩,(R u100 Z1851 100),Z3536,(R Z5280 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5807 u112 112) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z1004 20),Z2193,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z277,(R (R Z6318 u16 16) u80 80),Z277,Z277⟩,(R (R (R Z1253 u84 84) u96 96) u120 120),(R u113 Z2510 113),(R Z4773 u96 96)⟩,⟨⟨Z466,(R (R Z7190 u16 16) u80 80),Z466,Z466⟩,(R u93 Z1531 93),(R u124 Z3098 124),(R Z5108 u87 87)⟩,⟨Z594,(R u100 Z1867 100),Z3637,Z5436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5982,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1116,(R (R Z2266 u36 36) u60 60),(R (R Z4363 u62 62) u126 126)⟩,⟨⟨Z299,Z6406,Z299,Z299⟩,Z1348,(R u113 Z2556 113),(R Z4885 u120 120)⟩,⟨⟨Z497,(R (R Z7408 u16 16) u80 80),Z497,Z497⟩,(R u113 (R u65 Z1695 65) 113),Z3359,(R Z5179 u120 120)⟩,⟨Z671,Z1957,Z3716,(R (R Z5499 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6070,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1145,(R u45 Z2312 45),Z4596⟩,⟨⟨Z357,Z6538,Z357,Z357⟩,Z1413,Z2779,(R Z4973 u87 87)⟩,⟨⟨Z519,(R (R Z7435 u16 16) u80 80),Z519,Z519⟩,Z1755,Z3451,(R (R Z5230 u87 87) u112 112)⟩,⟨(R u49 (R u1 Z849 1) 49),Z2045,Z3764,(R Z5599 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5734 u96 96) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u20 Z992 20),Z2157,Z4024⟩,⟨⟨(R u65 Z226 65),Z6270,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u20 Z1214 20),Z2440,Z4734⟩,⟨⟨Z402,(R (R Z6932 u16 16) u80 80),Z402,Z402⟩,(R u93 Z1486 93),(R (R Z3020 u60 60) u63 63),Z5060⟩,⟨⟨Z569,Z7533,Z569,Z569⟩,(R u100 Z1855 100),Z3591,(R Z5294 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5845 u62 62) u112 112) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z1008 20),Z2209,Z4232⟩,⟨⟨Z285,(R (R Z6330 u16 16) u80 80),Z285,Z285⟩,(R u93 Z1287 93),(R u49 Z2524 49),Z4800⟩,⟨⟨Z476,(R (R Z7296 u16 16) u80 80),Z476,Z476⟩,(R u29 Z1556 29),Z3320,Z5120⟩,⟨(R Z612 u80 80),(R u109 (R u103 Z1899 103) 109),Z3644,(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5998,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1121,(R u124 Z2271 124),(R (R (R Z4415 u62 62) u87 87) u126 126)⟩,⟨⟨(R Z323 u39 39),Z6426,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1354,(R u49 Z2578 49),(R (R (R Z4899 u62 62) u120 120) u126 126)⟩,⟨⟨Z501,(R (R Z7415 u16 16) u80 80),Z501,Z501⟩,Z1712,Z3382,(R Z5208 u87 87)⟩,⟨(R Z718 u80 80),Z1971,Z3732,(R (R Z5533 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6090,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1170 u55 55),(R u109 Z2322 109),(R (R Z4615 u62 62) u126 126)⟩,⟨⟨Z365,Z6578,Z365,Z365⟩,(R u20 Z1430 20),(R (R (R Z2784 u117 117) u120 120) u126 126),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨Z542,(R (R (R Z7442 u16 16) u80 80) u123 123),Z542,Z542⟩,(R (R Z1787 u36 36) u39 39),Z3456,Z5238⟩,⟨(R u113 (R u65 Z875 65) 113),(R u103 (R u100 Z2057 100) 103),Z3813,Z5618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5741 u62 62) u96 96) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u20 Z996 20),Z2177,(R (R Z4044 u62 62) u126 126)⟩,⟨⟨Z261,(R (R Z6298 u16 16) u80 80),Z261,Z261⟩,(R u20 Z1218 20),(R (R Z2460 u16 16) u64 64),(R Z4740 u96 96)⟩,⟨⟨Z406,(R (R Z6936 u16 16) u80 80),Z406,Z406⟩,(R u93 Z1496 93),(R u128 (R u124 Z3089 124) 128),Z5067⟩,⟨⟨Z579,(R Z7641 u123 123),Z579,Z579⟩,(R u100 Z1859 100),Z3616,(R (R (R Z5305 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5864 u62 62) u112 112) u120 120) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 Z1044 29),(R (R Z2238 u111 111) u123 123),(R Z4314 u87 87)⟩,⟨⟨Z289,Z6358,Z289,Z289⟩,Z1315,(R u49 Z2530 49),(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z483,(R (R Z7399 u16 16) u80 80),Z483,Z483⟩,(R (R Z1629 u16 16) u64 64),Z3326,(R Z5141 u96 96)⟩,⟨(R Z616 u80 80),Z1936,Z3651,(R (R Z5460 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6018,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1132,(R u124 Z2278 124),(R (R Z4463 u62 62) u126 126)⟩,⟨⟨(R u103 Z333 103),Z6454,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1358,(R u49 Z2591 49),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z505,(R (R Z7423 u16 16) u80 80),Z505,Z505⟩,(R Z1736 u36 36),Z3395,Z5215⟩,⟨Z722,Z1975,Z3741,(R (R (R Z5557 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z6126,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1201,Z2329,(R (R Z4666 u62 62) u126 126)⟩,⟨⟨(R Z374 u16 16),Z6654,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u124 Z1455 124),(R (R Z2864 u55 55) u64 64),(R (R Z5008 u96 96) u120 120)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z7459 u16 16) u80 80) u123 123),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u103 (R u100 Z1796 100) 103),Z3463,(R (R Z5245 u62 62) u126 126)⟩,⟨Z926,Z2083,Z3847,(R (R Z5623 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5648 u62 62) u120 120) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z932 u84 84),(R u109 Z2122 109),Z3857⟩,⟨⟨(R u100 Z180 100),Z6186,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u20 Z1207 20),(R u45 Z2338 45),(R (R Z4687 u62 62) u126 126)⟩,⟨⟨Z385,(R (R Z6781 u16 16) u80 80),Z385,Z385⟩,(R u29 Z1473 29),(R Z2970 u60 60),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨(R u91 Z555 91),(R (R Z7469 u16 16) u80 80),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u100 Z1847 100),Z3528,(R (R (R Z5266 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5800 u62 62) u126 126),Z35,Z35⟩,(R u20 Z1001 20),Z2187,(R Z4108 u120 120)⟩,⟨⟨Z270,(R (R Z6311 u16 16) u80 80),Z270,Z270⟩,(R (R (R Z1250 u84 84) u87 87) u120 120),(R u49 Z2494 49),(R (R Z4766 u62 62) u126 126)⟩,⟨⟨Z455,(R (R Z7068 u16 16) u80 80),Z455,Z455⟩,(R u29 Z1505 29),(R u128 (R u124 Z3095 124) 128),Z5093⟩,⟨(R Z588 u16 16),(R u100 Z1864 100),Z3632,(R (R (R Z5429 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5970 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1108,Z2249,Z4341⟩,⟨⟨Z294,Z6382,Z294,Z294⟩,Z1341,(R u113 Z2553 113),(R (R Z4855 u96 96) u120 120)⟩,⟨⟨Z492,(R (R Z7404 u16 16) u80 80),Z492,Z492⟩,(R u49 (R u1 Z1675 1) 49),Z3351,(R (R Z5163 u62 62) u126 126)⟩,⟨(R u109 (R u93 Z660 93) 109),Z1946,Z3690,(R (R Z5492 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6050,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1137,(R u45 Z2297 45),(R (R (R Z4547 u62 62) u96 96) u126 126)⟩,⟨⟨Z353,Z6474,Z353,Z353⟩,(R (R (R u91 Z1409 91) u95 95) u123 123),Z2750,(R (R Z4964 u62 62) u126 126)⟩,⟨⟨Z510,(R (R Z7428 u16 16) u80 80),Z510,Z510⟩,(R u100 Z1752 100),Z3430,(R Z5226 u87 87)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R u103 Z2025 103) u111 111),Z3761,(R (R (R Z5577 u87 87) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5723 u62 62) u96 96) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z985 u84 84) u87 87) u115 115),Z2151,Z3875⟩,⟨⟨(R u1 Z195 1),Z6242,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1211,(R u45 Z2383 45),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨Z398,(R (R Z6788 u16 16) u80 80),Z398,Z398⟩,(R u29 Z1477 29),(R u124 Z2986 124),(R (R (R Z5052 u62 62) u120 120) u126 126)⟩,⟨⟨Z565,(R (R (R Z7481 u16 16) u80 80) u123 123),Z565,Z565⟩,(R u100 Z1852 100),Z3540,(R Z5281 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5809 u62 62) u112 112) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z1005 20),Z2197,(R (R Z4182 u62 62) u126 126)⟩,⟨⟨Z281,(R (R Z6322 u16 16) u80 80),Z281,Z281⟩,Z1254,(R u113 Z2519 113),Z4777⟩,⟨⟨Z471,(R (R Z7191 u16 16) u80 80),Z471,Z471⟩,(R u93 Z1532 93),(R u124 (R Z3102 u123 123) 124),(R (R Z5111 u87 87) u120 120)⟩,⟨Z599,(R u100 Z1868 100),Z3639,Z5437⟩⟩,⟨⟨⟨Z88,Z5986,Z88,Z88⟩,Z1117,(R (R Z2267 u36 36) u60 60),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z300,Z6410,Z300,Z300⟩,Z1349,(R u113 Z2557 113),(R (R Z4887 u62 62) u126 126)⟩,⟨⟨Z498,(R (R (R Z7409 u16 16) u80 80) u123 123),Z498,Z498⟩,(R u113 (R u65 Z1701 65) 113),Z3372,(R (R Z5181 u62 62) u126 126)⟩,⟨(R Z692 u16 16),Z1966,Z3719,(R (R (R Z5501 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6074,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1146,(R u109 Z2314 109),Z4600⟩,⟨⟨Z359,Z6546,Z359,Z359⟩,(R u20 Z1424 20),(R (R (R Z2781 u117 117) u120 120) u126 126),(R (R Z4975 u87 87) u120 120)⟩,⟨⟨(R Z536 u27 27),(R (R Z7436 u16 16) u80 80),(R Z536 u27 27),(R Z536 u27 27)⟩,Z1756,Z3452,(R (R Z5231 u87 87) u120 120)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2046,Z3794,(R (R Z5603 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5736 u62 62) u96 96) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z993 20),Z2158,Z4028⟩,⟨⟨Z244,(R (R Z6293 u16 16) u80 80),Z244,Z244⟩,Z1215,(R Z2457 u16 16),Z4736⟩,⟨⟨(R Z403 u80 80),(R (R Z6933 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u93 Z1487 93),(R (R (R Z3021 u27 27) u60 60) u63 63),(R Z5062 u96 96)⟩,⟨⟨Z573,Z7573,Z573,Z573⟩,(R u100 Z1856 100),Z3613,(R (R Z5296 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5848 u62 62) u120 120) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z1009 20),Z2211,(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z286,(R (R (R Z6342 u16 16) u80 80) u123 123),Z286,Z286⟩,(R u93 (R u91 Z1292 91) 93),(R u49 Z2525 49),(R Z4802 u96 96)⟩,⟨⟨Z477,(R (R Z7298 u16 16) u80 80),Z477,Z477⟩,(R u29 Z1567 29),Z3321,(R Z5122 u112 112)⟩,⟨(R Z613 u80 80),(R u109 Z1906 109),Z3645,(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6002,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1122,Z2272,(R (R (R Z4416 u62 62) u87 87) u126 126)⟩,⟨⟨Z328,Z6430,Z328,Z328⟩,Z1355,(R u49 Z2579 49),Z4915⟩,⟨⟨Z502,(R (R Z7417 u16 16) u80 80),Z502,Z502⟩,(R Z1733 u36 36),Z3384,Z5209⟩,⟨(R Z719 u80 80),Z1972,Z3733,(R (R (R Z5537 u87 87) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6110 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1171 u55 55),(R u109 Z2324 109),(R (R Z4616 u62 62) u126 126)⟩,⟨⟨Z366,Z6606,Z366,Z366⟩,(R u91 Z1442 91),Z2852,(R Z5005 u96 96)⟩,⟨⟨Z543,(R (R Z7445 u16 16) u80 80),Z543,Z543⟩,(R (R Z1788 u36 36) u39 39),Z3458,Z5240⟩,⟨(R u113 (R u65 Z876 65) 113),(R u103 Z2060 103),Z3823,Z5619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5743 u96 96) u112 112) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u20 Z997 20),Z2183,Z4088⟩,⟨⟨Z262,(R (R Z6302 u16 16) u80 80),Z262,Z262⟩,(R u20 Z1219 20),(R (R Z2461 u16 16) u64 64),Z4745⟩,⟨⟨(R u1 Z408 1),(R (R Z6938 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u128 (R u124 Z3090 124) 128),(R Z5069 u120 120)⟩,⟨⟨Z580,Z7673,Z580,Z580⟩,(R u100 Z1860 100),Z3617,(R (R (R Z5308 u62 62) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5954,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1076 93),(R (R Z2240 u111 111) u123 123),(R Z4316 u87 87)⟩,⟨⟨Z290,Z6362,Z290,Z290⟩,Z1323,(R u49 Z2532 49),(R (R Z4815 u87 87) u96 96)⟩,⟨⟨Z486,(R (R Z7400 u16 16) u80 80),Z486,Z486⟩,(R (R Z1630 u16 16) u64 64),Z3333,(R (R Z5143 u96 96) u112 112)⟩,⟨(R Z617 u80 80),Z1937,Z3672,(R (R (R Z5462 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6022 u123 123),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1133,(R u124 (R u100 Z2282 100) 124),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨(R u103 Z335 103),Z6458,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1359,Z2628,Z4953⟩,⟨⟨Z506,(R (R Z7424 u16 16) u80 80),Z506,Z506⟩,Z1737,Z3413,Z5216⟩,⟨Z724,Z1976,Z3756,(R Z5566 u87 87)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6146,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1203,(R u45 Z2330 45),(R (R Z4667 u62 62) u126 126)⟩,⟨⟨(R Z377 u16 16),(R Z6666 u123 123),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u29 Z1468 29),(R u49 Z2895 49),(R (R (R Z5010 u62 62) u96 96) u126 126)⟩,⟨⟨Z547,(R (R Z7461 u16 16) u80 80),Z547,Z547⟩,(R u103 (R u100 Z1798 100) 103),Z3464,(R Z5259 u96 96)⟩,⟨Z927,(R u109 Z2110 109),Z3848,(R (R Z5636 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5718 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z933 u84 84),Z2133,Z3861⟩,⟨⟨(R u100 Z182 100),Z6210,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u20 Z1208 20),(R u109 Z2360 109),(R (R Z4688 u62 62) u126 126)⟩,⟨⟨Z391,(R (R Z6782 u16 16) u80 80),Z391,Z391⟩,(R u29 Z1474 29),(R (R Z2972 u60 60) u62 62),(R Z5043 u120 120)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z7472 u16 16) u80 80) u123 123),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u100 Z1848 100),Z3531,Z5278⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5802 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u20 Z1002 20),Z2188,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z275,(R (R Z6314 u16 16) u80 80),Z275,Z275⟩,(R (R (R Z1251 u87 87) u96 96) u120 120),(R u113 Z2508 113),Z4769⟩,⟨⟨Z459,(R (R (R Z7080 u16 16) u80 80) u123 123),Z459,Z459⟩,(R u29 Z1506 29),(R u128 (R u124 Z3096 124) 128),(R Z5098 u120 120)⟩,⟨(R Z591 u16 16),(R u100 Z1865 100),Z3633,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5974,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1111,Z2255,(R Z4354 u120 120)⟩,⟨⟨Z296,(R Z6394 u123 123),Z296,Z296⟩,Z1344,(R u113 Z2554 113),(R (R (R Z4857 u62 62) u96 96) u126 126)⟩,⟨⟨Z495,(R (R Z7405 u16 16) u80 80),Z495,Z495⟩,(R u49 (R u1 Z1678 1) 49),Z3352,(R Z5174 u120 120)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1948,Z3708,(R Z5495 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6054,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1140,(R u45 Z2300 45),(R (R (R Z4548 u62 62) u96 96) u126 126)⟩,⟨⟨Z354,Z6494,Z354,Z354⟩,(R (R (R u91 Z1411 91) u95 95) u123 123),(R Z2758 u62 62),(R (R Z4968 u87 87) u96 96)⟩,⟨⟨Z511,(R (R Z7431 u16 16) u80 80),Z511,Z511⟩,(R u100 Z1753 100),Z3434,(R Z5228 u87 87)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2030,Z3762,(R (R (R (R Z5579 u62 62) u87 87) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5732 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z990 20),Z2152,Z3881⟩,⟨⟨(R u1 Z207 1),Z6246,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u20 Z1212 20),(R u45 Z2386 45),(R (R (R Z4715 u62 62) u120 120) u126 126)⟩,⟨⟨(R Z400 u80 80),(R (R (R Z6791 u16 16) u80 80) u123 123),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u29 Z1483 29),(R u124 Z2987 124),Z5058⟩,⟨⟨Z567,(R (R (R Z7486 u16 16) u80 80) u123 123),Z567,Z567⟩,(R u100 Z1853 100),Z3564,(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5812 u62 62) u120 120) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z1006 20),Z2198,(R (R Z4183 u62 62) u126 126)⟩,⟨⟨Z282,(R (R Z6323 u16 16) u80 80),Z282,Z282⟩,(R u93 (R u91 Z1281 91) 93),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨Z472,(R (R (R Z7200 u16 16) u80 80) u123 123),Z472,Z472⟩,(R u93 Z1534 93),Z3317,(R (R (R Z5113 u62 62) u87 87) u126 126)⟩,⟨Z605,(R u100 Z1869 100),Z3641,(R Z5439 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5990,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1118,(R (R Z2268 u36 36) u60 60),(R (R Z4380 u87 87) u96 96)⟩,⟨⟨Z308,Z6414,Z308,Z308⟩,Z1350,(R u113 Z2558 113),(R (R Z4892 u62 62) u126 126)⟩,⟨⟨Z499,(R (R Z7411 u16 16) u80 80),Z499,Z499⟩,(R u113 (R u65 Z1704 65) 113),Z3373,(R (R (R Z5185 u62 62) u112 112) u126 126)⟩,⟨(R Z694 u16 16),Z1967,Z3724,(R (R (R Z5504 u62 62) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6078,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1154,(R u109 Z2315 109),(R Z4605 u120 120)⟩,⟨⟨Z360,Z6550,Z360,Z360⟩,Z1425,(R (R (R Z2782 u117 117) u120 120) u126 126),(R (R (R Z4977 u62 62) u87 87) u126 126)⟩,⟨⟨Z539,(R (R Z7438 u16 16) u80 80),Z539,Z539⟩,Z1763,Z3454,(R (R (R Z5233 u62 62) u87 87) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2050,Z3795,(R (R Z5604 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5738 u96 96) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z994 20),Z2166,(R Z4036 u120 120)⟩,⟨⟨Z247,(R (R Z6294 u16 16) u80 80),Z247,Z247⟩,Z1216,(R (R Z2458 u16 16) u64 64),(R Z4737 u87 87)⟩,⟨⟨(R Z404 u80 80),(R (R Z6934 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u93 Z1493 93),(R (R Z3023 u27 27) u60 60),Z5064⟩,⟨⟨Z574,Z7636,Z574,Z574⟩,(R u100 Z1857 100),Z3614,(R Z5299 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5855 u62 62) u112 112) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z1015 20),(R (R Z2236 u111 111) u123 123),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨Z287,Z6350,Z287,Z287⟩,(R u93 (R u91 Z1293 91) 93),(R u49 Z2527 49),Z4804⟩,⟨⟨Z478,(R (R (R Z7305 u16 16) u80 80) u123 123),Z478,Z478⟩,(R Z1627 u16 16),Z3323,(R Z5123 u120 120)⟩,⟨(R Z614 u80 80),(R u109 (R u103 Z1912 103) 109),Z3647,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6006,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1124,(R u124 (R u100 Z2276 100) 124),Z4445⟩,⟨⟨(R u103 Z330 103),Z6438,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1356,(R u49 Z2589 49),(R (R Z4919 u62 62) u126 126)⟩,⟨⟨Z503,(R (R Z7418 u16 16) u80 80),Z503,Z503⟩,(R Z1734 u36 36),Z3385,(R Z5211 u96 96)⟩,⟨(R Z720 u80 80),Z1973,Z3735,(R (R (R Z5538 u87 87) u96 96) u120 120)⟩⟩,⟨⟨⟨Z139,Z6114,Z139,Z139⟩,(R Z1172 u55 55),(R u109 Z2326 109),Z4652⟩,⟨⟨Z369,Z6610,Z369,Z369⟩,(R u124 (R u91 Z1443 91) 124),Z2859,(R Z5006 u96 96)⟩,⟨⟨(R u91 Z544 91),(R (R Z7448 u16 16) u80 80),(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1789 u36 36),Z3460,Z5241⟩,⟨Z883,(R u103 (R u100 Z2063 100) 103),Z3829,(R Z5620 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5745 u62 62) u96 96) u112 112) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z998 20),Z2184,Z4094⟩,⟨⟨Z263,(R (R Z6303 u16 16) u80 80),Z263,Z263⟩,(R u20 Z1220 20),(R u49 Z2490 49),(R Z4747 u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z6940 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1501 29),(R u128 (R u124 Z3091 124) 128),(R (R Z5071 u62 62) u126 126)⟩,⟨Z581,(R u100 Z1861 100),Z3618,(R (R Z5420 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5958,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1091 u87 87) u117 117),Z2242,Z4317⟩,⟨⟨Z291,Z6366,Z291,Z291⟩,Z1327,(R u113 Z2549 113),(R (R Z4822 u87 87) u120 120)⟩,⟨⟨Z488,(R (R Z7401 u16 16) u80 80),Z488,Z488⟩,(R (R Z1631 u16 16) u64 64),Z3335,(R (R (R Z5146 u62 62) u96 96) u126 126)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1940,Z3675,Z5474⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6034,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1134,(R u100 Z2283 100),(R Z4518 u96 96)⟩,⟨⟨(R u103 Z341 103),Z6462,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u91 Z1388 91),(R (R Z2649 u36 36) u60 60),(R Z4955 u96 96)⟩,⟨⟨Z507,(R (R Z7425 u16 16) u80 80),Z507,Z507⟩,(R u100 Z1749 100),Z3417,(R Z5218 u120 120)⟩,⟨(R Z747 u16 16),(R u103 Z2010 103),Z3758,(R (R (R Z5570 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨Z172,(R (R Z6174 u16 16) u80 80),Z172,Z172⟩,Z1204,(R u45 Z2331 45),(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R Z378 u16 16),(R (R Z6716 u16 16) u80 80),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u29 Z1470 29),(R (R Z2942 u123 123) u125 125),Z5023⟩,⟨⟨(R u91 Z548 91),(R (R Z7462 u16 16) u80 80),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u100 Z1800 100),Z3467,(R Z5261 u96 96)⟩,⟨Z928,(R u109 Z2115 109),Z3854,(R Z5639 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5720 u96 96) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z2136,Z3866⟩,⟨⟨(R u100 Z185 100),(R (R Z6234 u16 16) u80 80),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1209,(R u109 Z2362 109),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨Z392,(R (R Z6785 u16 16) u80 80),Z392,Z392⟩,(R u29 Z1475 29),(R u124 Z2975 124),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨(R u91 Z558 91),(R (R Z7474 u16 16) u80 80),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u100 Z1850 100),Z3534,Z5279⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5805 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z1003 20),Z2189,(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z276,(R (R Z6315 u16 16) u80 80),Z276,Z276⟩,(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R u113 Z2509 113),(R Z4770 u87 87)⟩,⟨⟨Z465,(R (R Z7188 u16 16) u80 80),Z465,Z465⟩,(R u29 Z1508 29),(R u128 (R u124 Z3097 124) 128),(R (R Z5100 u62 62) u126 126)⟩,⟨Z593,(R u100 Z1866 100),Z3635,Z5434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5978,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1114,(R (R Z2263 u36 36) u60 60),(R Z4356 u120 120)⟩,⟨⟨Z297,Z6402,Z297,Z297⟩,Z1347,(R u113 Z2555 113),(R (R Z4874 u62 62) u126 126)⟩,⟨⟨Z496,(R (R Z7406 u16 16) u80 80),Z496,Z496⟩,(R u49 (R u1 Z1679 1) 49),Z3355,(R (R Z5176 u62 62) u126 126)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1956,Z3710,(R (R Z5497 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6062,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1142,(R u45 Z2303 45),Z4595⟩,⟨⟨Z356,Z6510,Z356,Z356⟩,(R (R (R u91 Z1412 91) u95 95) u123 123),(R Z2760 u62 62),(R Z4972 u87 87)⟩,⟨⟨Z512,(R (R (R Z7432 u16 16) u80 80) u123 123),Z512,Z512⟩,(R u100 Z1754 100),Z3437,(R Z5229 u87 87)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2044,Z3763,(R (R (R (R Z5582 u62 62) u87 87) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5733 u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z991 20),Z2156,Z4016⟩,⟨⟨(R u65 Z221 65),Z6266,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u20 Z1213 20),(R u45 Z2395 45),(R (R (R Z4716 u62 62) u120 120) u126 126)⟩,⟨⟨(R Z401 u80 80),Z6824,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u93 Z1485 93),(R u124 Z2988 124),(R Z5059 u87 87)⟩,⟨⟨Z568,Z7507,Z568,Z568⟩,(R u100 Z1854 100),Z3589,Z5292⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5841 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u20 Z1007 20),Z2199,(R (R Z4184 u62 62) u126 126)⟩,⟨⟨Z284,(R (R Z6326 u16 16) u80 80),Z284,Z284⟩,(R u93 Z1286 93),(R u49 Z2523 49),(R Z4799 u87 87)⟩,⟨⟨Z475,(R (R Z7293 u16 16) u80 80),Z475,Z475⟩,(R u29 Z1555 29),Z3319,Z5118⟩,⟨Z611,(R u100 Z1870 100),Z3642,(R (R Z5441 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5994,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1119,(R u100 Z2270 100),(R (R (R Z4413 u62 62) u87 87) u126 126)⟩,⟨⟨(R Z322 u39 39),Z6422,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1353,(R u49 Z2577 49),(R (R (R Z4896 u62 62) u112 112) u126 126)⟩,⟨⟨Z500,(R (R Z7412 u16 16) u80 80),Z500,Z500⟩,(R u113 (R u65 Z1705 65) 113),Z3375,(R (R (R Z5188 u62 62) u120 120) u126 126)⟩,⟨(R Z695 u16 16),Z1968,Z3729,(R (R (R Z5519 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6082,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1169,(R u109 Z2317 109),(R Z4608 u120 120)⟩,⟨⟨Z363,(R Z6563 u123 123),Z363,Z363⟩,(R u20 Z1427 20),(R (R Z2783 u117 117) u120 120),(R Z4986 u112 112)⟩,⟨⟨(R u91 Z541 91),(R (R Z7439 u16 16) u80 80),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1765,Z3455,(R Z5236 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2053 u36 36) u39 39),Z3799,(R (R (R Z5606 u62 62) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5739 u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z995 20),Z2175,(R (R Z4043 u62 62) u126 126)⟩,⟨⟨Z255,(R (R Z6295 u16 16) u80 80),Z255,Z255⟩,Z1217,(R (R Z2459 u16 16) u64 64),Z4738⟩,⟨⟨(R Z405 u80 80),(R (R Z6935 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u93 Z1494 93),(R (R Z3025 u27 27) u63 63),Z5066⟩,⟨⟨Z575,Z7638,Z575,Z575⟩,(R u100 Z1858 100),Z3615,(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5858 u62 62) u120 120) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1042,(R Z2237 u111 111),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z288,Z6354,Z288,Z288⟩,Z1307,(R u49 Z2528 49),(R Z4809 u120 120)⟩,⟨⟨Z481,(R (R Z7398 u16 16) u80 80),Z481,Z481⟩,(R Z1628 u64 64),Z3324,(R (R Z5125 u62 62) u126 126)⟩,⟨Z615,Z1924,Z3649,(R (R Z5459 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6010,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1125,(R u100 Z2277 100),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨Z331,Z6450,Z331,Z331⟩,Z1357,(R u49 Z2590 49),Z4931⟩,⟨⟨Z504,(R (R (R Z7421 u16 16) u80 80) u123 123),Z504,Z504⟩,(R Z1735 u36 36),Z3393,Z5213⟩,⟨(R Z721 u80 80),Z1974,Z3737,(R (R (R (R Z5540 u62 62) u87 87) u96 96) u126 126)⟩⟩,⟨⟨⟨Z141,Z6122,Z141,Z141⟩,(R Z1173 u55 55),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4660 u120 120)⟩,⟨⟨Z372,Z6630,Z372,Z372⟩,(R u124 (R u91 Z1449 91) 124),(R (R Z2862 u55 55) u64 64),(R (R Z5007 u96 96) u112 112)⟩,⟨⟨Z545,(R (R (R Z7451 u16 16) u80 80) u123 123),Z545,Z545⟩,(R Z1791 u39 39),Z3462,(R Z5243 u120 120)⟩,⟨(R u20 Z894 20),(R u100 Z2069 100),Z3830,(R Z5621 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5748 u62 62) u96 96) u120 120) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z999 20),Z2185,Z4096⟩,⟨⟨Z267,(R (R Z6306 u16 16) u80 80),Z267,Z267⟩,Z1221,(R u49 Z2491 49),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨(R u65 Z441 65),(R (R Z6941 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u29 Z1502 29),(R u124 Z3092 124),(R Z5088 u87 87)⟩,⟨Z585,(R u100 Z1862 100),Z3619,(R Z5422 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5962,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1095,Z2243,Z4334⟩,⟨⟨Z292,Z6374,Z292,Z292⟩,Z1328,(R u113 Z2551 113),(R (R (R Z4824 u62 62) u87 87) u126 126)⟩,⟨⟨Z489,(R (R Z7402 u16 16) u80 80),Z489,Z489⟩,(R (R Z1632 u16 16) u64 64),Z3337,Z5158⟩,⟨(R u45 (R u29 Z634 29) 45),Z1943,Z3679,(R (R Z5479 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6042 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1135,(R u124 Z2284 124),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u103 Z344 103),Z6466,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u91 Z1394 91),(R u124 (R u100 Z2668 100) 124),Z4960⟩,⟨⟨Z508,(R (R Z7426 u16 16) u80 80),Z508,Z508⟩,(R u100 Z1750 100),Z3422,(R (R Z5220 u62 62) u126 126)⟩,⟨(R Z748 u16 16),(R u119 (R u103 Z2013 103) 119),Z3759,(R (R Z5573 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z6178,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1205,(R u45 Z2333 45),(R Z4680 u120 120)⟩,⟨⟨(R Z379 u16 16),(R (R Z6779 u16 16) u80 80),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u29 Z1471 29),Z2946,(R (R Z5027 u62 62) u126 126)⟩,⟨⟨(R u91 Z550 91),(R (R Z7463 u16 16) u80 80),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u103 Z1809 103),Z3506,(R Z5262 u96 96)⟩,⟨(R Z930 u84 84),(R u109 Z2116 109),Z3855,(R (R Z5641 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17339 ok17339)
