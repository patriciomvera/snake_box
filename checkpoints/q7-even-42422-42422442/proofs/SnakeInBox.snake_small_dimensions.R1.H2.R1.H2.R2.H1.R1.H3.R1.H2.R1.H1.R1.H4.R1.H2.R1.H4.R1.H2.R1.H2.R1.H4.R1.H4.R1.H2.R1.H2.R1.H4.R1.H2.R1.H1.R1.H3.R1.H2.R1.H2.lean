import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s34637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 135247849521174) (lf 57349)) (node (lf 8707709974640019669132) (lf 864786790262095907) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 7822338308443889827870) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 129752774836244) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033287691) (lf 3424599) (lf 1044949469739221048) (lf 5033287691)) (node (lf 64325255864341) (lf 131951059927056) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 9150368781461153497132) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 1062957274601717828) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801122309) (lf 136352529055779) (lf 46732801122309) (lf 46732801122309)) (node (lf 2056347) (lf 112160789856286) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 9150593965840568942644) (lf 1728667) (lf 1728667)) (node (lf 134705544077493) (lf 3758260232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30239724216359) (lf 16107044899) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 85221546491912) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 936825693676175372) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597575) (lf 3457325) (lf 747687701855387684) (lf 1597575)) (node (lf 96218744414351) (lf 963877534855512118) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 7084333443002902364200) (lf 16040730767) (lf 16040730767)) (node (lf 15906726091) (lf 138005084798998) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3260771) (lf 8707800059272789360708) (lf 112711552835723)) (node (lf 30239992635415) (lf 6715389541134645952528) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 8855446056262632734764) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194349) (lf 140750777180230) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269907) (lf 1008895936393117712) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 123156577386536) (lf 4362592311) (lf 4362592311)) (node (lf 1135030266232471756) (lf 8855446061760190873654) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 7986667575) (lf 1062940778772611080) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486322024707362447522) (lf 819744752982736926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430036103) (lf 131955086458956) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 138002668584968) (lf 15906676933) (lf 15906676933)) (node (lf 1157561459784024256) (lf 78069083848718) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 78582687194285503361908741) (lf 3506491) (lf 8560226089090658467876) (lf 78582687194285503361908741)) (node (lf 12953428113) (lf 1080973872671359048) (lf 12953428113) (lf 12953428113)) (node (lf 62128917192781) (lf 7896026211044618059816) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 1130511269750145062) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961376916589078724614) (lf 3342703) (lf 9076843028238220197958) (lf 9961376916589078724614)) (node (lf 35737953558569) (lf 8855247882485865283600) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711868617) (lf 7527172397661583638574) (lf 16711868617) (lf 16711868617)) (node (lf 17248952529) (lf 1130537662458789992) (lf 17248952529) (lf 17248952529))) (node (node (lf 1843393) (lf 13087653934) (lf 1843393) (lf 1843393)) (node (lf 1581121) (lf 98967723868206) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 9298122889031309770816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393785) (lf 1098987168514752520) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10920940896786378440740) (lf 878296496611885096) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13490512069) (lf 138554572243056) (lf 13490512069) (lf 13490512069)) (node (lf 16040927463) (lf 1130511268005314572) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 7674593210272011567118) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 1062940778772758566) (lf 11208351879)) (node (lf 7717953587) (lf 1080987068958376032) (lf 7717953587) (lf 7717953587)) (node (lf 16174948553) (lf 7896125290236420390952) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167116) (lf 127553751547960) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44531361882121) (lf 3187075) (lf 1153056760107286632) (lf 44531361882121)) (node (lf 417835) (lf 8855355968876922372112) (lf 417835) (lf 417835)) (node (lf 761883) (lf 7527091336166825705524) (lf 761883) (lf 761883)) (node (lf 68727329300533) (lf 140753864188020) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 88253503491431971867082756) (lf 13690830883) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 8855392030659290234956) (lf 1892581) (lf 1892581)) (node (lf 16712114409) (lf 140753998102536) (lf 16712114409) (lf 16712114409))) (node (node (lf 8633859947400709554314) (lf 1135014319756378152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 8264925058224903012382) (lf 1925323) (lf 1925323)) (node (lf 57731139051561) (lf 78069083889678) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195157) (lf 936838887815544852) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286727) (lf 3326245) (lf 1044942872669356054) (lf 286727)) (node (lf 61026049777679) (lf 900827139535339566) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 9298113863140357341214) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803241) (lf 138005219033108) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 140753058463800) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 6420178585559972954128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879364) (lf 9297969755648862617644) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1974385) (lf 1130538759554515012) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371475) (lf 734173610343907344) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 131951999451166) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 7822284278442500816950) (lf 1810525) (lf 1810525)) (node (lf 9150688575524852891828) (lf 114354578178056) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88858040197222780681601030) (lf 16643981347) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 136352327729216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 16844488712) (lf 7852630117) (lf 7852630117)) (node (lf 210014103650366) (lf 140746884055052) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 1153012775078117412) (lf 7158066364012550996100)) (node (lf 12953444525) (lf 1116999922186387510) (lf 12953444525) (lf 12953444525)) (node (lf 14966907023) (lf 8855220874082240544808) (lf 14966907023) (lf 14966907023)) (node (lf 68726792478797) (lf 1130494776941264932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 774698310208405636) (lf 3178857) (lf 9076843027138708570180) (lf 774698310208405636)) (node (lf 93696104730989123407855654) (lf 9150359758868735950864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134471) (lf 8264952088618760306734) (lf 14430134471) (lf 14430134471)) (node (lf 141303419363537) (lf 1062963871671484496) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960982613777399822) (lf 10603487262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 95669054717996) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 9298276005921082507318) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440087) (lf 114354578456584) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1384489) (lf 918823944785068062) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 123159530176596) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 138004547862536) (lf 15369543845) (lf 15369543845)) (node (lf 3195139) (lf 1044913185855029262) (lf 3195139) (lf 3195139)))) (node (node (node (lf 107763146522757) (lf 3440961) (lf 9076734923155465437220) (lf 107763146522757)) (node (lf 16174817449) (lf 1008918477656555596) (lf 16174817449) (lf 16174817449)) (node (lf 53331750363153) (lf 9297978760649094119464) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639757) (lf 1130531060959739942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671497359) (lf 3482023) (lf 1153056757825585222) (lf 10671497359)) (node (lf 66524816023605) (lf 8855256889685120040976) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950549) (lf 8265060175009817395246) (lf 16711950549) (lf 16711950549)) (node (lf 7986896947) (lf 140754334580840) (lf 7986896947) (lf 7986896947))) (node (node (lf 319523) (lf 13087703092) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 112161863598126) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843421) (lf 9298276011418640646208) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164280) (lf 1062963868517138440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 128104447402149) (lf 864783498371137576) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012103) (lf 7084306415907579953182) (lf 15638012103) (lf 15638012103)) (node (lf 16577847527) (lf 1044920335097200652) (lf 16577847527) (lf 16577847527)) (node (lf 3293449) (lf 1044913185855307790) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541129293831) (lf 3342663) (lf 1153049059096592422) (lf 22541129293831)) (node (lf 12148170899) (lf 86871082516496) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 9298077839840896450600) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298226494919463764140) (lf 138004682096696) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956877) (lf 3416479) (lf 1153056760375722092) (lf 9731956877)) (node (lf 1548459) (lf 9150539902853831098384) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 7379562419573154644020) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905641320629) (lf 747674506507681800) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 95119098552453) (lf 14227767331) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 138550545711156) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 8855446073854818779212) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 76969572204556) (lf 2056435) (lf 2056435))) (node (node (lf 11068532865973856059428) (lf 878301994438541356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162629) (lf 7822230222052832739358) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 1130531059349127182) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162391) (lf 1062963868517138452) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1071965570347876374) (lf 1106053)) (node (lf 11142328850567594852366) (lf 1116988373152940067) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 9298167906335885885470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063144) (lf 3758317590) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42332338626565) (lf 3440993) (lf 140753863868472) (lf 42332338626565)) (node (lf 134153036538034) (lf 6715371526736136437776) (lf 134153036538034) (lf 134153036538034)) (node (lf 134704470319301) (lf 7896071249239915102252) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722695761) (lf 1130517868967493702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777031044682629126) (lf 878297594512916496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107757) (lf 95668786282536) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 8855337975369133785142) (lf 6241820749) (lf 6241820749)) (node (lf 8121147507) (lf 90163711868936) (lf 8121147507) (lf 8121147507))) (node (node (lf 100617059377319) (lf 16912769148) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664485213765386246) (lf 117661166649416) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564517) (lf 91269867290632) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751809) (lf 9002947933666353479692) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 1062939679261130788) (lf 2483101701)) (node (lf 11745435793) (lf 918839888039215168) (lf 11745435793) (lf 11745435793)) (node (lf 1071971074081079438) (lf 7527082322370501181480) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129722662957) (lf 1130531060825522212) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 918828891447050372) (lf 3342697) (lf 1153055658179723332) (lf 918828891447050372)) (node (lf 1107989974220161190) (lf 7379481334988652527632) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804116164807) (lf 8264961095818015064110) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507057856721) (lf 1107999867945271376) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302673) (lf 11274616867) (lf 1302673) (lf 1302673)) (node (lf 516143) (lf 109962706092076) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 9150485886046581620800) (lf 1843423) (lf 1843423)) (node (lf 1117028513516142806) (lf 891820483057057800) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 31338833174537) (lf 963877533244899358) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 138005219033096) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 1107963581577740302) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 9076861023945032040484) (lf 2617319431)) (node (lf 1080969475363537064) (lf 963886881576763476) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12396716465226405969936) (lf 9150449844055423057960) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057823917) (lf 1130537658029604902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 3342709) (lf 8781713142954398154832) (lf 10671480967)) (node (lf 11511308765289750364200) (lf 7822284257551779889168) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2040021) (lf 9150539919346505515054) (lf 2040021) (lf 2040021)) (node (lf 16577880275) (lf 1108015261108060268) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 12885426211) (lf 1368227) (lf 1368227)) (node (lf 17248559295) (lf 131953073193006) (lf 17248559295) (lf 17248559295)) (node (lf 2105569) (lf 8855446071655795523656) (lf 2105569) (lf 2105569)) (node (lf 141303956300021) (lf 1062977062656868360) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1400875) (lf 918841537642201128) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 8855193846986918133790) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 1130537656284774412) (lf 16577781927) (lf 16577781927)) (node (lf 3162383) (lf 9002947934765865107470) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 1153056755678101542) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 98965710602256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8855446076609772716176) (lf 8265105207707556298792) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584210991) (lf 17181139000) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 3539325) (lf 14026940559) (lf 14026940559)) (node (lf 1564843) (lf 9298275985030361579536) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 9298023803242437673012) (lf 2056413) (lf 2056413)) (node (lf 139104933028069) (lf 1098955282677071880) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99517413499013) (lf 14362001443) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 116560447045686) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 9150593983432754987092) (lf 1892515) (lf 1892515)) (node (lf 1711436585662906428) (lf 6125057699778824273932) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 11611234469) (lf 918828892922937388) (lf 11611234469) (lf 11611234469)) (node (lf 100344237589254090412032012) (lf 9297969747952281223198) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751456828358694338600) (lf 140754333843470) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326231) (lf 140753998102548) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 140751447654422) (lf 1597573)) (node (lf 11745419407) (lf 954870335466537012) (lf 11745419407) (lf 11745419407)) (node (lf 14966988999) (lf 7527046293573482151976) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052578913616040) (lf 138004279394326) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887797105876965343236) (lf 3539297) (lf 9002902928456405270596) (lf 9887797105876965343236)) (node (lf 1499191) (lf 7822176171160722800656) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 8265060173910305767468) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1657386792662138960) (lf 1130533262130511942) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269787) (lf 900827137522073616) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 109962437656616) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 9150503894947532996662) (lf 16980386013) (lf 16980386013)) (node (lf 66528440148023) (lf 140748494503944) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100617059360903) (lf 878296495940796446) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 138551887888456) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 16844783624) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344281824) (lf 1153051256375050252) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630618117) (lf 3309881) (lf 8781532974780047196196) (lf 4630618117)) (node (lf 16174669969) (lf 918844288233209928) (lf 16174669969) (lf 16174669969)) (node (lf 1712209) (lf 9297969753449839362088) (lf 1712209) (lf 1712209)) (node (lf 68726792429645) (lf 140748495478820) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 17043571204103) (lf 3211631) (lf 9002947965552190685254) (lf 17043571204103)) (node (lf 1107989974220161190) (lf 9297942718657935556624) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711868629) (lf 7822284274044454305838) (lf 16711868629) (lf 16711868629)) (node (lf 16175177937) (lf 1062977065811017832) (lf 16175177937) (lf 16175177937))) (node (node (lf 15100797073) (lf 11543273516) (lf 15100797073) (lf 15100797073)) (node (lf 12953575583) (lf 123156845821996) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 8855355995265201438784) (lf 1843297) (lf 1843297)) (node (lf 1117028512710705334) (lf 1107993268392067080) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 57728185999397) (lf 1116999920575774750) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 131956428636256) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 137998104690700) (lf 7449927719) (lf 7449927719)) (node (lf 3449251) (lf 7674584203072756809742) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 1153056755543883812) (lf 4764852231)) (node (lf 1080969475229286544) (lf 1080981571400237142) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 15101206733) (lf 8855337967672552390696) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590605) (lf 138001863180344) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 3342711) (lf 1153056758496673872) (lf 1187857)) (node (lf 499755) (lf 7527172381168909221904) (lf 499755) (lf 499755)) (node (lf 1117015867253227720) (lf 9150593962542034059310) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 68727597867093) (lf 1130537662861443182) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29140078370853) (lf 13422362659) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 105565196386356) (lf 1597507) (lf 1597507)) (node (lf 843811) (lf 9298239987019668127816) (lf 843811) (lf 843811)) (node (lf 17249018103) (lf 1108015258624950280) (lf 17249018103) (lf 17249018103))) (node (node (lf 11745468587) (lf 1080956280485314600) (lf 11745468587) (lf 11745468587)) (node (lf 12175328511995280900106) (lf 7822194193255813709854) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 66528037642341) (lf 85221680791566) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408145) (lf 9076861011850404134926) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152082650513412) (lf 3244369) (lf 1062957271447273528) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 112159850332176) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 9298167911833444024360) (lf 14430150867) (lf 14430150867)) (node (lf 16175194347) (lf 936856485035114564) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 98966650126366) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 8265060178308352278580) (lf 2056415) (lf 2056415)) (node (lf 136905641074869) (lf 78069083783176) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8412490009117514285188) (lf 15033172003) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 136351656640566) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 9150666042126304673878) (lf 1990851) (lf 1990851)) (node (lf 141304224653501) (lf 747674507715854348) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15906218149) (lf 1080971124496269356) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 7896071241543333707806) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 138001863180308) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473695) (lf 936839987327189014) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 17180327958) (lf 90117)) (node (lf 1433647) (lf 864786796906020910) (lf 1433647) (lf 1433647)) (node (lf 130306960662733) (lf 8265060166213724373022) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899561) (lf 138004547862548) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3490135) (lf 1098992666072973368) (lf 9597722763)) (node (lf 64325524299797) (lf 136349106503696) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929188018558074372242) (lf 7084360466799689891884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943791) (lf 1130533261996294212) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243022085866012676) (lf 10939924496) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224227824150015983770) (lf 116558836432926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 9298167918430513791028) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513108) (lf 91262015422472) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 25841275035655) (lf 16107462768) (lf 25841275035655) (lf 25841275035655)) (node (lf 125907840311429) (lf 117660629778496) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 137998104625160) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 1044912086343680012) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3359023) (lf 7231871364596804927524) (lf 1335435)) (node (lf 131403384938639) (lf 1008906383028650038) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 7379481348182792060968) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 138005219033110) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 3309923) (lf 9002947964452679057476) (lf 112709673787525)) (node (lf 65424633258023) (lf 7379472327789397770256) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672326) (lf 9150593961442522431532) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303419363561) (lf 140754334302278) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 1080971122617221136) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 131952670539816) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 9150593966940080570422) (lf 1826911) (lf 1826911)) (node (lf 113038991888536552793096246) (lf 140748628738056) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8486285992611741450374) (lf 864780749256523806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 136353133035596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 127553751547912) (lf 15906676901) (lf 15906676901)) (node (lf 9482761497348356702400) (lf 882783596853772302) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8707800041680603316260) (lf 11074117765)) (node (lf 16174817453) (lf 1080973874818842696) (lf 16174817453) (lf 16174817453)) (node (lf 53331750395921) (lf 8264961092519480180776) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091627) (lf 1130512369261789222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448974183116652550) (lf 3375473) (lf 1153049061244076102) (lf 9961448974183116652550)) (node (lf 66524816023607) (lf 9150395787665754980368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761481) (lf 8265042160611307880494) (lf 1761481) (lf 1761481)) (node (lf 9445818464107210014928) (lf 1108013062084804712) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15101075601) (lf 12080021539) (lf 15101075601) (lf 15101075601)) (node (lf 1441187619047702584) (lf 100067235512366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818512) (lf 9150593972437638709312) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528440295481) (lf 1107994367903711240) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10920940888539839889416) (lf 783718705078321192) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128106595147973) (lf 138555109113976) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1130512367516958732) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 8560036925811680657422) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 140748628885542) (lf 13355835527)) (node (lf 7717969971) (lf 1117015863829921888) (lf 7717969971) (lf 7717969971)) (node (lf 14027399313) (lf 8265060171711282511912) (lf 14027399313) (lf 14027399313)) (node (lf 9298240007368016167084) (lf 138004279394360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225023080250851340) (lf 3219847) (lf 9076870070726705397868) (lf 1225023080250851340)) (node (lf 11584834534455200006170) (lf 9150503874056812068880) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778315) (lf 7896026217641687826484) (lf 778315) (lf 778315)) (node (lf 68727329169461) (lf 140754334679156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274378863047984037892) (lf 13691543628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 9150539935839179931724) (lf 1925349) (lf 1925349)) (node (lf 17249018089) (lf 6124958620587021942796) (lf 17249018089) (lf 17249018089))) (node (node (lf 1417261) (lf 878297596391964716) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 8855220868584682405918) (lf 1663115) (lf 1663115)) (node (lf 66528037642313) (lf 1130511268139532302) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 140748628738068) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 936857579513495574) (lf 548871)) (node (lf 11142112669538808283150) (lf 918829992434565166) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 8265105202209998159902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 17181138964) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 3318163) (lf 1108015258624950328) (lf 1155085)) (node (lf 134702322573477) (lf 6641539514444890226704) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544200348022960848916) (lf 7084369473998944649260) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856946281) (lf 140750642962500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836371463) (lf 878288798419763216) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389140541) (lf 136350046027806) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 8265006136212335362102) (lf 6510321749) (lf 6510321749)) (node (lf 9298262528114529304756) (lf 127550328324104) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88859811084653856798556166) (lf 16644333688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 138551351017536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 16844505096) (lf 7315693637) (lf 7315693637)) (node (lf 1720439936224313406) (lf 1153029266142167052) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1089541) (lf 3391797) (lf 891802890870915108) (lf 1089541)) (node (lf 11745468561) (lf 1135007172595253302) (lf 11745468561) (lf 11745468561)) (node (lf 16040648847) (lf 9150368779262130241576) (lf 16040648847) (lf 16040648847)) (node (lf 68726792478765) (lf 90170355810340) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918813498284261508) (lf 3211625) (lf 1153049061109858372) (lf 918813498284261508)) (node (lf 135801968418983) (lf 6641611572038928285712) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650899) (lf 7084369475098456277038) (lf 16577650899) (lf 16577650899)) (node (lf 17248952559) (lf 1130533262801600592) (lf 17248952559) (lf 17248952559))) (node (node (lf 12819095695) (lf 10940039198) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 98967589650476) (lf 4228309023) (lf 4228309023)) (node (lf 778327) (lf 7527172407557188288576) (lf 778327) (lf 778327)) (node (lf 136905775440055) (lf 127550328602632) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 31338833174565) (lf 918841536971112478) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 131955623329876) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 138004682096648) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 1062927584632946702) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1153035864822644772) (lf 1105927)) (node (lf 16174620817) (lf 1080976071694614604) (lf 16174620817) (lf 16174620817)) (node (lf 62127843385361) (lf 7379562412976084877352) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307900154029) (lf 1062940781927301158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745239183) (lf 3539313) (lf 9003056057440805912656) (lf 11745239183)) (node (lf 66524279119913) (lf 9150404794865009737744) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843413) (lf 8855355985369596788782) (lf 1843413) (lf 1843413)) (node (lf 16577896691) (lf 1071986464089030764) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 116559910174766) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305041) (lf 8265060189303468556360) (lf 15101305041) (lf 15101305041)) (node (lf 1693419988264583224) (lf 1098992666072973320) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15637749927) (lf 900812289282998307) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 7379454321087469649950) (lf 14027399365) (lf 14027399365)) (node (lf 16040911047) (lf 1130531059214909452) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 1062927584633225230) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338247) (lf 3457353) (lf 9076861025044543668262) (lf 40133315338247)) (node (lf 16308936883) (lf 92368640737296) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 8855392010868080934952) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 138005084799032) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9731956877) (lf 3441021) (lf 1153056760509939822) (lf 9731956877)) (node (lf 1548443) (lf 9298113855443775946768) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 7822284277342989189172) (lf 1827037) (lf 1827037)) (node (lf 139104664576213) (lf 76969572139016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125905692598437) (lf 14228414548) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9150593979034708475980) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 936825693675880460) (lf 2056427) (lf 2056427))) (node (node (lf 11068532857727317475340) (lf 864785697394393132) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 7896017198347805163550) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 1062934733740933134) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211543) (lf 1098992666072973332) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1107994367903711254) (lf 1138821)) (node (lf 11142328850567594819598) (lf 1135002774548742190) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 9150666011339979096094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855486620552901755048) (lf 16844783638) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42334217707533) (lf 3473761) (lf 140753998102584) (lf 42334217707533)) (node (lf 134152566751396) (lf 7084306408210998558736) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804037) (lf 8265006130714777223212) (lf 14832804037) (lf 14832804037)) (node (lf 1657386792662171752) (lf 1044943975603830854) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10256777044239291965458) (lf 810727101253836816) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953559221) (lf 98967321215016) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 9150485880549023481910) (lf 8389369941) (lf 8389369941)) (node (lf 8121147495) (lf 936838887815544840) (lf 8121147495) (lf 8121147495))) (node (node (lf 100616656707719) (lf 16912449603) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 123158724870216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 137999849668616) (lf 6778560549) (lf 6778560549)) (node (lf 141304224686305) (lf 9076734909961325903884) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 140748494667812) (lf 4630585349)) (node (lf 16174669993) (lf 1008911880586788928) (lf 16174669993) (lf 16174669993)) (node (lf 1071978771065159822) (lf 7822230227550390878248) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727060930637) (lf 1062939682415673380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401540) (lf 3178861) (lf 1153056757691367492) (lf 918828891648401540)) (node (lf 135252682399922) (lf 7527055287578597376016) (lf 135252682399922) (lf 135252682399922)) (node (lf 1108007568553951430) (lf 9150404811357684154414) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16175177961) (lf 1130538760359821392) (lf 16175177961) (lf 16175177961))) (node (node (lf 1581215) (lf 11275624488) (lf 1581215) (lf 1581215)) (node (lf 516127) (lf 112161729380396) (lf 516127) (lf 516127)) (node (lf 1827031) (lf 7822338327135587500096) (lf 1827031) (lf 1827031)) (node (lf 1117028513516142774) (lf 936856480001851400) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 57728185999399) (lf 1008895937332641822) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 131955757547606) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 17181138952) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 6125057700878335901710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 1153051257985663012) (lf 4764803079)) (node (lf 1080959579624636560) (lf 1117009268907638868) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 12396716473473078755344) (lf 7527172394363048755240) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 139104396091597) (lf 1130538757541249062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222791) (lf 3211639) (lf 9076861048134287851600) (lf 11745222791)) (node (lf 11511308769138242404392) (lf 8855301925681393827856) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843401) (lf 8265105211006091182126) (lf 1843401) (lf 1843401)) (node (lf 9224480056519836713138) (lf 1130538762238869612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 12886237248) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 136351119769646) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 9150593976835685220424) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 1099005860212703240) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154485291) (lf 954870334661230632) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 9150341752166807830558) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 140746883817484) (lf 15503777959) (lf 15503777959)) (node (lf 3244303) (lf 9076734911060837531662) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740061023700435124228) (lf 3391821) (lf 891820483057057848) (lf 9740061023700435124228)) (node (lf 1482805) (lf 100065222246416) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9150548923247225389096) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 17181925432) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187981) (lf 3359103) (lf 1187981) (lf 1187981)) (node (lf 1564827) (lf 92369580261406) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 7896107282434980642868) (lf 1810587) (lf 1810587)) (node (lf 139104933028053) (lf 140746883694600) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125906229502117) (lf 14362632278) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 117659958689846) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 9298167936022699835476) (lf 1990891) (lf 1990891)) (node (lf 1711436585126035516) (lf 738667308461096972) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 11611234445) (lf 918841537910636588) (lf 11611234445) (lf 11611234445)) (node (lf 100344827885064449117683724) (lf 7084369466302363254814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487591464) (lf 16844505108) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359007) (lf 891802890870751254) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 140753058463766) (lf 1138823)) (node (lf 16040452263) (lf 1008905283517022260) (lf 16040452263) (lf 16040452263)) (node (lf 16040730823) (lf 7895981175048344272936) (lf 16040730823) (lf 16040730823)) (node (lf 7449976939) (lf 129752774836246) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 9076689904751377694788) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 8855193839290336739344) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 9150503889449974857772) (lf 1761367) (lf 1761367)) (node (lf 1657386792527921232) (lf 1130534361642156102) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 253979) (lf 918841536031588368) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 112161460944936) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 9298113876334496874550) (lf 14832804045) (lf 14832804045)) (node (lf 7986896983) (lf 91263223513096) (lf 7986896983) (lf 7986896983))) (node (node (lf 127005875364007) (lf 783715955963707422) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 116561923440716) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 138001863180296) (lf 15638241477) (lf 15638241477)) (node (lf 1157563659344281792) (lf 1153055654421626892) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 1153029267752779812) (lf 2483200005)) (node (lf 12953428137) (lf 954873085252239432) (lf 12953428137) (lf 12953428137)) (node (lf 53331750395977) (lf 7379517376979811090472) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792429613) (lf 140754334023716) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603766799) (lf 3244399) (lf 9076734941847163109446) (lf 25840603766799)) (node (lf 35737953558581) (lf 7084360451406527102992) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761493) (lf 7896071250339426730030) (lf 1761493) (lf 1761493)) (node (lf 141303419314385) (lf 1130533264412213352) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15101075615) (lf 13087637548) (lf 15101075615) (lf 15101075615)) (node (lf 12819292335) (lf 131952938975276) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 9150503900445091135552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1112522164304265398) (lf 140750642249736) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 57727112224777) (lf 1135014319085289502) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532530700077023300) (lf 136354475212896) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986798663) (lf 1130494775330652172) (lf 7986798663) (lf 7986798663)) (node (lf 3457285) (lf 8560027918612425900046) (lf 3457285) (lf 3457285)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 882796790993584166) (lf 2617434119)) (node (lf 1466419) (lf 1117010368419266646) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 9150485872852442087464) (lf 16174948557) (lf 16174948557)) (node (lf 139104127590573) (lf 138001997414456) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 3424633) (lf 9076861061328427384936) (lf 9346855575561)) (node (lf 499739) (lf 8855337954478412857360) (lf 499739) (lf 499739)) (node (lf 778333) (lf 9298167915131978907694) (lf 778333) (lf 778333)) (node (lf 68727597867061) (lf 1130538762373087342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 55528357437477) (lf 13423108168) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 109963242962996) (lf 565315) (lf 565315)) (node (lf 876611) (lf 9298276015816687157320) (lf 876611) (lf 876611)) (node (lf 16712130793) (lf 140753326931976) (lf 16712130793) (lf 16712130793))) (node (node (lf 11611234443) (lf 1080971124227833896) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 8264916051025648255006) (lf 1679563) (lf 1679563)) (node (lf 62129454227529) (lf 137998238924814) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457297) (lf 1153051256509267982) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152083120300038) (lf 3391829) (lf 1107993268392067128) (lf 9740205152083120300038)) (node (lf 64324987412501) (lf 116557896908816) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 9150666016837537234984) (lf 16309199059) (lf 16309199059)) (node (lf 132507192090799) (lf 1130517868833275972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (node (lf 2056371) (lf 100066161770526) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 9150503893848021368884) (lf 1826971) (lf 1826971)) (node (lf 139104664461525) (lf 1044913185854963720) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526037914533249156) (lf 15033720928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 138550679928886) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 9150666047623862812768) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131228) (lf 7674593209172499939340) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684992653) (lf 1135014320024813612) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871749) (lf 8265006123018195828766) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 138001997414420) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 140748628738070) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 891820483057057814) (lf 155653)) (node (lf 61026049810471) (lf 900815587817930787) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 9150503881753393463326) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 138004682096660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 3539287) (lf 140751447654456) (lf 11476787339)) (node (lf 64324987297813) (lf 138548129792016) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 7822230229749414133804) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 1130534361507938372) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243039678052057092) (lf 9664225296) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1548349) (lf 117658348077086) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 7379562420672666271798) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618513076) (lf 107756703105032) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 56628003282983) (lf 16107044931) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172896167502018) (lf 123158187999296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 85221680726024) (lf 7047258181) (lf 7047258181)) (node (lf 210014640652350) (lf 1098955282677432332) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597579) (lf 3457327) (lf 7674593222366639472676) (lf 1597579)) (node (lf 8781505959233624260750) (lf 1080963977066709046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13624729743) (lf 7895990182247599030312) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 17181925398) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 3342691) (lf 9076734940747651481668) (lf 112711552868493)) (node (lf 65424633258007) (lf 7527046280379342618640) (lf 65424633258007) (lf 65424633258007)) (node (lf 12617996332616565440534) (lf 9298167914032467279916) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507192074449) (lf 1044949473161969744) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 1116999919636250640) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 136350717116456) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 9298167919530025418806) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538391) (lf 107756703383560) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8486322021408760414342) (lf 878307491057238046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 138552156323916) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 138004279394312) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 891790796242731022) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 8781587017975575740452) (lf 13221601413)) (node (lf 16174653585) (lf 1135017070347386952) (lf 16174653585) (lf 16174653585)) (node (lf 62127843418129) (lf 8855256902879259574312) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873101) (lf 1130517866820010022) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956875) (lf 3408241) (lf 9076861042636729712710) (lf 9731956875)) (node (lf 66524279136297) (lf 9297969740255699828752) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040023) (lf 9150485876150976970798) (lf 2040023) (lf 2040023)) (node (lf 1990771) (lf 1130538761970434152) (lf 1990771) (lf 1990771))) (node (node (lf 123158188507280) (lf 12080930868) (lf 123158188507280) (lf 123158188507280)) (node (lf 1441187619047702584) (lf 105564793733166) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 9298167925027583557696) (lf 193520556802128) (lf 193520556802128)) (node (lf 66528306077753) (lf 140750776483848) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10920940896786378424328) (lf 810740302842593320) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14027399367) (lf 6346436652957855711262) (lf 14027399367) (lf 14027399367)) (node (lf 15638257863) (lf 936833944040112140) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 882783596854050830) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 1153035864956862502) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 1117024662070427760) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079633) (lf 8855355982071061905448) (lf 16175079633) (lf 16175079633)) (node (lf 8855504637150434525356) (lf 129752774836280) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023080250851336) (lf 3375485) (lf 9076897092324469669996) (lf 1225023080250851336)) (node (lf 1564861) (lf 9298077826646756917264) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 8264961099116549947444) (lf 778267) (lf 778267)) (node (lf 112434528969722038816768052) (lf 140753998405750) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274414891845003001860) (lf 13690830915) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9298113888429124780108) (lf 1990885) (lf 1990885)) (node (lf 1153058410315284712) (lf 639588116658765836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 59926403915789) (lf 810742501865848876) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 9297942726354516951070) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 936833944174329870) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 114354578456596) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 1044943972181000214) (lf 286739)) (node (lf 11142328850567594852390) (lf 963877534318641198) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 8855446048566051340318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835670185) (lf 17181925396) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 24740152582155) (lf 3375457) (lf 140753326932024) (lf 24740152582155)) (node (lf 103366241173668) (lf 9150296708473952649232) (lf 103366241173668) (lf 103366241173668)) (node (lf 12544308438262509879316) (lf 8264961094718503436332) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946257) (lf 140754334285892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447049751) (lf 774708755769425936) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 138549069316126) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 9150449851752004452406) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040562678857908) (lf 17180049416) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88859811120682653817520134) (lf 16643981379) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 112163608428616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 90170355646472) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751857) (lf 8707800028486463782924) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 872488965) (lf 3424565) (lf 936838887815708708) (lf 872488965)) (node (lf 16174669997) (lf 900825489529700416) (lf 16174669997) (lf 16174669997)) (node (lf 1071978771065159878) (lf 6715425583125804515368) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 59930564993069) (lf 137999715598372) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7527046280383705464964) (lf 3260777) (lf 9076861041537218084932) (lf 7527046280383705464964)) (node (lf 135802505322663) (lf 6715398548333900709904) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038151) (lf 7379517380278345973806) (lf 14967038151) (lf 14967038151)) (node (lf 16175194321) (lf 1130534362313244752) (lf 16175194321) (lf 16175194321))) (node (node (lf 14966841503) (lf 10603749406) (lf 14966841503) (lf 14966841503)) (node (lf 516151) (lf 100067101294636) (lf 516151) (lf 516151)) (node (lf 6376054815) (lf 8265042170506912530496) (lf 6376054815) (lf 6376054815)) (node (lf 136905775308983) (lf 129749620293640) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 22542605918217) (lf 954870333990141982) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 136353669906516) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 138005084798984) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 1071934784021905422) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 8707908128071660404772) (lf 1006706695)) (node (lf 16174817425) (lf 1080976073842098252) (lf 16174817425) (lf 16174817425)) (node (lf 62128917192721) (lf 7896071247040891846696) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 1130533259983028262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480971) (lf 3178869) (lf 9076843033735778336848) (lf 10671480971)) (node (lf 66524816023593) (lf 9297978747454954586128) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711852233) (lf 9150503890549486485550) (lf 16711852233) (lf 16711852233)) (node (lf 16443662547) (lf 1130534364192292972) (lf 16443662547) (lf 16443662547))) (node (node (lf 417827) (lf 12214362166) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 117659421818926) (lf 175926223011896) (lf 175926223011896)) (node (lf 17248821457) (lf 8855355999663247949896) (lf 17248821457) (lf 17248821457)) (node (lf 1693419988264484920) (lf 1107999865461932040) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 15637749925) (lf 900827139132686376) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035269) (lf 7527028273677414498334) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1062934733606715404) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 140747018272782) (lf 3195149) (lf 3195149)))) (node (node (node (lf 22541129293829) (lf 3195211) (lf 1153051258119880742) (lf 22541129293829)) (node (lf 12282388627) (lf 94567664025616) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 9150539916047970631720) (lf 132505178579089) (lf 132505178579089)) (node (lf 1957999) (lf 138005219033144) (lf 1957999) (lf 1957999))) (node (node (lf 1187983) (lf 3473789) (lf 1153056760912593012) (lf 1187983)) (node (lf 2056381) (lf 8855401004873196158992) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 8265006135112823734324) (lf 1810643) (lf 1810643)) (node (lf 139104664576181) (lf 936825693675814920) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517145063557) (lf 14227767363) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 109963377180726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9298167931624653324364) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 140746883760140) (lf 2072701) (lf 2072701))) (node (node (lf 11068532865973856059404) (lf 900814494413422636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162573) (lf 8264952079822667284510) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820840) (lf 1130533258372415502) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277079) (lf 140751447654420) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 140750776483862) (lf 1204357)) (node (lf 11745452199) (lf 819754099167117364) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 6715389554328785485864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150634525732254580904) (lf 138001863180310) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42334217674757) (lf 3490145) (lf 7674737355146901635140) (lf 42334217674757)) (node (lf 1098981675319574692) (lf 7379454313390888255504) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443416773) (lf 7527172396562072010796) (lf 16443416773) (lf 16443416773)) (node (lf 13577312605488510992464) (lf 1130531063107223622) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777044238822162438) (lf 819744752043212816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 100066832859176) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 9298059833138968330294) (lf 8389369933) (lf 8389369933)) (node (lf 8121147479) (lf 1044925280483049480) (lf 8121147479) (lf 8121147479))) (node (node (lf 127005875314855) (lf 16913031292) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 131954818023496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304034852) (lf 3758317576) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304224686273) (lf 1153035863212032012) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 12953444497) (lf 1080969474624847936) (lf 12953444497) (lf 12953444497)) (node (lf 1071978771065127054) (lf 8264952085320225423400) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 68727060930605) (lf 1130533259848810532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3195245) (lf 8560226107782356140102) (lf 1171471)) (node (lf 135252212596902) (lf 7822203192758487072784) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101255893) (lf 7379562416274619760686) (lf 15101255893) (lf 15101255893)) (node (lf 141303419347153) (lf 140751448268880) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1843359) (lf 13087604776) (lf 1843359) (lf 1843359)) (node (lf 12953575607) (lf 116559775957036) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 7896125303430559924288) (lf 14967038111) (lf 14967038111)) (node (lf 1117028513516011702) (lf 1044942872669356040) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 57727112241161) (lf 1080953531370700830) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 136353804124246) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 17181925384) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 738668407972724750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 1153052357497307172) (lf 1543626759)) (node (lf 1080969475363537040) (lf 1135023667417153620) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 12396716473473078722576) (lf 7822320299542938452008) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104396091565) (lf 140748629696550) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745353871) (lf 3252619) (lf 1153051260938453072) (lf 11745353871)) (node (lf 11511308769138242388008) (lf 9150449830861283524624) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 2040033) (lf 9150548926545760272430) (lf 2040033) (lf 2040033)) (node (lf 2007157) (lf 140753327317100) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 12885450816) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 138550143057966) (lf 17248559293) (lf 17248559293)) (node (lf 942181) (lf 9298167929425630068808) (lf 942181) (lf 942181)) (node (lf 16712130805) (lf 1108013059601661960) (lf 16712130805) (lf 16712130805))) (node (node (lf 3020251147) (lf 963862690173468712) (lf 3020251147) (lf 3020251147)) (node (lf 7181279307) (lf 9297915704756752678942) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 140747891376140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326223) (lf 1153035863346249742) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205138888510980100) (lf 3457357) (lf 936856480001851448) (lf 9740205138888510980100)) (node (lf 31339638579237) (lf 105562780467216) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 8855446054063609479208) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 891820488761327684) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 2056383) (lf 94568603549726) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 8855337974269622157364) (lf 1827027) (lf 1827027)) (node (lf 139104933028021) (lf 738668406630367240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6641602578041397330052) (lf 14362001475) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 123157516910646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 9298276022413756923988) (lf 1925315) (lf 1925315)) (node (lf 141304224719085) (lf 9002749775282748817420) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15906218155) (lf 954870334929666092) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 8264961087021922041886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205353373736) (lf 137999849668628) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408159) (lf 936838887815544854) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1108015258624950294) (lf 1204359)) (node (lf 16040583343) (lf 1116991674574110772) (lf 16040583343) (lf 16040583343)) (node (lf 14027382927) (lf 8264916056523206393896) (lf 14027382927) (lf 14027382927)) (node (lf 7449960523) (lf 138004547862550) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743115) (lf 3195235) (lf 1153030369411907652) (lf 95117487743115)) (node (lf 65424767508519) (lf 9150341744470226436112) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003799) (lf 8265096202707324796972) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192107241) (lf 1130537660177088582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 221203) (lf 954870333050617872) (lf 221203) (lf 221203)) (node (lf 16980091053) (lf 116559507521576) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 8855401025763917086774) (lf 16980353237) (lf 16980353237)) (node (lf 7986896951) (lf 891803990382395400) (lf 7986896951) (lf 7986896951))) (node (node (lf 127005875298439) (lf 878297595452440606) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512007) (lf 117661435084876) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 138001997414408) (lf 15638241445) (lf 15638241445)) (node (lf 1157563659344150720) (lf 738668406630432782) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 7674737337554715590692) (lf 4630683653)) (node (lf 11611218065) (lf 963880284506996808) (lf 11611218065) (lf 11611218065)) (node (lf 62127843418185) (lf 7527091329569755938856) (lf 62127843418185) (lf 62127843418185)) (node (lf 59930162339885) (lf 91269867438118) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 25840603750411) (lf 3285391) (lf 1153035867104346182) (lf 25840603750411)) (node (lf 31339772813353) (lf 7527082309176361648144) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101255881) (lf 8265006131814288850990) (lf 15101255881) (lf 15101255881)) (node (lf 17248952553) (lf 1071984265065775208) (lf 17248952553) (lf 17248952553))) (node (node (lf 1581201) (lf 11677319203) (lf 1581201) (lf 1581201)) (node (lf 12819292319) (lf 136350985551916) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 9150539929242110165056) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2039929) (lf 936857579513495560) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999369) (lf 774711497837576227) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532530700077023240) (lf 138553498501216) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7986798631) (lf 76969572261900) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 1153011674090078222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 936839987327336486) (lf 4764917767)) (node (lf 3691421747) (lf 1135024766928781398) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 9298059825442386935848) (lf 14027432081) (lf 14027432081)) (node (lf 130307497500845) (lf 114354578456603) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 3449251) (lf 1153051262549065832) (lf 44531361898509)) (node (lf 516139) (lf 9298059812248247402512) (lf 516139) (lf 516139)) (node (lf 761939) (lf 9150666020136072118318) (lf 761939) (lf 761939)) (node (lf 66528306045013) (lf 140754334629998) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 29140078338053) (lf 13422362691) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 112162266251316) (lf 581699) (lf 581699)) (node (lf 942147) (lf 7896161338824648720460) (lf 942147) (lf 942147)) (node (lf 141303956283625) (lf 140753461166088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15772000427) (lf 1116999921246863400) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 6715398556030482104350) (lf 15772262603) (lf 15772262603)) (node (lf 66527500738633) (lf 747682759824424974) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522833) (lf 1153055654555844622) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205152083120300036) (lf 3359063) (lf 1044943972181000248) (lf 9740205152083120300036)) (node (lf 31339638464533) (lf 117657408552976) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 9298275998224501112872) (lf 14295916691) (lf 14295916691)) (node (lf 16175194343) (lf 1044942876092203076) (lf 16175194343) (lf 16175194343))) (node (node (lf 115460667555987) (lf 3506559) (lf 115460667555987) (lf 115460667555987)) (node (lf 1400987) (lf 105563719991326) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 8265096207105371308084) (lf 1728715) (lf 1728715)) (node (lf 139104664461493) (lf 1098956382188716040) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412526040113556504708) (lf 15033172035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 9298240000213807661152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131196) (lf 1153012773467504652) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15906218125) (lf 819750800632234030) (lf 15906218125) (lf 15906218125)) (node (lf 121510062301381) (lf 9150449838557864919070) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915945) (lf 138002668584980) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 108856349229078) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 936856480001851414) (lf 155655)) (node (lf 61026049810447) (lf 900815593925050414) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 8265096195010743402526) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803273) (lf 138005084798996) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3359067) (lf 1062977062656868408) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 6198817656675055681552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 8264952087519248678956) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796782) (lf 1130537660042870852) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182981059645083369476) (lf 13087408144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 7527136373262611120182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040563618382004) (lf 108856348950536) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 56628540203047) (lf 16107724912) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 131954281152576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 137998238859272) (lf 7047258149) (lf 7047258149)) (node (lf 210014640521278) (lf 1107962482066391052) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597587) (lf 3506479) (lf 8560036937906308562980) (lf 1597587)) (node (lf 11745468585) (lf 1116992774085738550) (lf 11745468585) (lf 11745468585)) (node (lf 16040845511) (lf 8264925063722461151272) (lf 16040845511) (lf 16040845511)) (node (lf 68727060930667) (lf 747687708499165220) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552835717) (lf 3391845) (lf 1153035866970128452) (lf 112711552835717)) (node (lf 65424633159703) (lf 8264916043329066860560) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 7527082325669036064814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175194345) (lf 1130531063778312272) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399830) (lf 1135014318145765392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532543) (lf 138549740404776) (lf 532543) (lf 532543)) (node (lf 794719) (lf 9150666024534118629430) (lf 794719) (lf 794719)) (node (lf 136905775538359) (lf 108856349229064) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8486322024707295297670) (lf 900827138461597726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 117661971955796) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 129752774836232) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 936826793187524622) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 9002947946860493013028) (lf 13221798021)) (node (lf 12953395345) (lf 954875284275494988) (lf 12953395345) (lf 12953395345)) (node (lf 62128917192777) (lf 9150404808059149271080) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 1044926383417786406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956871) (lf 3457393) (lf 1153051260267364422) (lf 9731956871)) (node (lf 35737953542185) (lf 7084369458605781860368) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101239497) (lf 7822338317239982850094) (lf 15101239497) (lf 15101239497)) (node (lf 7986913395) (lf 140753058881640) (lf 7986913395) (lf 7986913395))) (node (node (lf 303139) (lf 12080144436) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 109962840309806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 9298239982621621616704) (lf 1843423) (lf 1843423)) (node (lf 1693419988264583272) (lf 1044949469739221000) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11342766245) (lf 819747502097350696) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035271) (lf 6420223629252828135454) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1130517865075179532) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 936826793187803150) (lf 3260681) (lf 3260681)))) (node (node (node (lf 108862792384647) (lf 3293511) (lf 8707908129171172032550) (lf 108862792384647)) (node (lf 12282405043) (lf 1135039060579942512) (lf 12282405043) (lf 12282405043)) (node (lf 16174948497) (lf 9150503887250951602216) (lf 16174948497) (lf 16174948497)) (node (lf 9298240007368015970476) (lf 138004547862584) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1225023080250834952) (lf 3391869) (lf 1153055660864077932) (lf 1225023080250834952)) (node (lf 1548467) (lf 8855391997673941401616) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 9150404814656219037748) (lf 680011) (lf 680011)) (node (lf 139104933028083) (lf 140754334695542) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99517413531813) (lf 13691805772) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 136351522422836) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 8855401037858544992332) (lf 1876163) (lf 1876163)) (node (lf 2072827) (lf 9002650696090946486284) (lf 2072827) (lf 2072827))) (node (node (lf 11068316684945203691532) (lf 878300894926897196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551710733) (lf 7527082316872943042590) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 1044920335231418382) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326229) (lf 936856480001851412) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1062958370958917654) (lf 77978150488493595035746308)) (node (lf 11142328842320922066958) (lf 1008901984982138926) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707800064226900869260) (lf 9150593953745941037086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 137999849668630) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 24740152582149) (lf 3408225) (lf 140753461166136) (lf 24740152582149)) (node (lf 1098981675319574692) (lf 6420223621556246741008) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14295916741) (lf 9297978762848117375020) (lf 14295916741) (lf 14295916741)) (node (lf 62129856913489) (lf 936857584546742342) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256632915856606773254) (lf 878296495001272336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107765) (lf 94569274638376) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 7896107283534492270646) (lf 8389402717) (lf 8389402717)) (node (lf 2023543) (lf 747687700647411720) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952352403462) (lf 16644595832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 137999715434504) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751841) (lf 8781587004781436207116) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1044925280483213348) (lf 1409359877)) (node (lf 12953444521) (lf 900827140743299136) (lf 12953444521) (lf 12953444521)) (node (lf 999913480043151502) (lf 7379508369780556333096) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129722662989) (lf 1044925283906158628) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828891648401546) (lf 3309929) (lf 1153051260133146692) (lf 918828891648401546)) (node (lf 104465887019174) (lf 7084333429808762830864) (lf 104465887019174) (lf 104465887019174)) (node (lf 16577650887) (lf 7896026214343152943150) (lf 16577650887) (lf 16577650887)) (node (lf 141303419347177) (lf 1130537660848177232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 999903581552459918) (lf 13087522846) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 105564659515436) (lf 4228243487) (lf 4228243487)) (node (lf 778271) (lf 8855337980866691924032) (lf 778271) (lf 778271)) (node (lf 135805995245751) (lf 17180327944) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57727112241189) (lf 963859941058854942) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 138552693194836) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 135250333057032) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 1098956382188781582) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 1153049058962374692) (lf 1543577607)) (node (lf 864786797510852752) (lf 1135019269370642508) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 12396716473473078755400) (lf 8265006128515753967656) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 1130534359494672422) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222795) (lf 3228021) (lf 1153049061915164752) (lf 11745222795)) (node (lf 11511056563710617616424) (lf 7527136352371890192400) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1745097) (lf 8265096203806836424750) (lf 1745097) (lf 1745097)) (node (lf 16443662515) (lf 1130537662727225452) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 13087719478) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 123156980039726) (lf 1581247) (lf 1581247)) (node (lf 1843409) (lf 8265105225299742343240) (lf 1843409) (lf 1843409)) (node (lf 1693419988130267192) (lf 140751447654408) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 127554691580068) (lf 918826688060915747) (lf 127554691580068) (lf 127554691580068)) (node (lf 15638012101) (lf 8264898036627138740254) (lf 15638012101) (lf 15638012101)) (node (lf 16577781959) (lf 1130533258238197772) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 1153029266276384782) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 1153052357631524902) (lf 40133315338245)) (node (lf 16308953267) (lf 95667175669776) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353681) (lf 9298113868637915480104) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211051) (lf 17180327963) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026940559) (lf 3506557) (lf 14026940559) (lf 14026940559)) (node (lf 1564851) (lf 9150666003643397701648) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 9150449850652492824628) (lf 1810635) (lf 1810635)) (node (lf 134706483601589) (lf 1044912086343319560) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229469349) (lf 14228676692) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734143692805) (lf 112162400469046) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 9150666036628746534988) (lf 1892547) (lf 1892547)) (node (lf 1711436585663037500) (lf 140746883776524) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11068532865973856010252) (lf 900827139401121836) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551661581) (lf 8855247890182446678046) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 140747891392526) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293463) (lf 1108015258624950292) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1044949469739221014) (lf 1335429)) (node (lf 12819226791) (lf 900827139937992756) (lf 12819226791) (lf 12819226791)) (node (lf 14027415751) (lf 7379472340983537303592) (lf 14027415751) (lf 14027415751)) (node (lf 9150666052579047833768) (lf 138001997414422) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 8560181070686570725444) (lf 9887652990688889487364)) (node (lf 134153036538020) (lf 7527028265980833103888) (lf 134153036538020) (lf 134153036538020)) (node (lf 134705007206597) (lf 8265042159511796252716) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662171728) (lf 1062958374113345606) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10256777044239291965446) (lf 864780748316999696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980123837) (lf 105564391079976) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 8265060179407863906358) (lf 15101305037) (lf 15101305037)) (node (lf 8121147447) (lf 1062939679260966920) (lf 8121147447) (lf 8121147447))) (node (node (lf 127004935774343) (lf 756694358199435294) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504384708614) (lf 136352864600136) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 10402332680) (lf 15906709733) (lf 15906709733)) (node (lf 141303956250817) (lf 9076861010750892507148) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 8560172045895129923620) (lf 2483134469)) (node (lf 16174817455) (lf 1135012670153392192) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770662473870) (lf 9150395800859894513704) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722466349) (lf 1130537657895387172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204107) (lf 3244397) (lf 8707800060372300988486) (lf 17043571204107)) (node (lf 135252682399910) (lf 8855220860888101011472) (lf 135252682399910) (lf 135252682399910)) (node (lf 14430150857) (lf 7527136368864564609070) (lf 14430150857) (lf 14430150857)) (node (lf 17248952557) (lf 140754334384208) (lf 17248952557) (lf 17248952557))) (node (node (lf 12953313425) (lf 11544059948) (lf 12953313425) (lf 12953313425)) (node (lf 12953575599) (lf 117659287601196) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 8265060184905422045248) (lf 1826975) (lf 1826975)) (node (lf 9150697582724241866934) (lf 1098986069003108360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31338833158153) (lf 1080971123556745246) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 698136016963354636) (lf 7449927751) (lf 7449927751)) (node (lf 3416479) (lf 7231862345302922264590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 1153055656032239652) (lf 2617368583)) (node (lf 1080969475363504272) (lf 1008923975214694486) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 14027432137) (lf 8265042157312772997160) (lf 14027432137) (lf 14027432137)) (node (lf 132507057627309) (lf 140754334040102) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6420178585566483398790) (lf 3277175) (lf 1153055658985029712) (lf 6420178585566483398790)) (node (lf 516157) (lf 9298023783451228373008) (lf 516157) (lf 516157)) (node (lf 2040009) (lf 8855446057362144362542) (lf 2040009) (lf 2040009)) (node (lf 68727329415221) (lf 140754334613612) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (node (lf 2105537) (lf 100067638165556) (lf 2105537) (lf 2105537)) (node (lf 843843) (lf 9150666034429723279432) (lf 843843) (lf 843843)) (node (lf 141303956300009) (lf 140753058463752) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 90068884478223274941366282) (lf 963877533915988008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996939) (lf 6420241643651337650206) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 140754333827084) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 1153049057485979662) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 1044942872669356088) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 109960827043856) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933395) (lf 9150593959243499175976) (lf 5704933395) (lf 5704933395)) (node (lf 13503521126143666995246) (lf 1130512371275055172) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1712273) (lf 3408255) (lf 1712273) (lf 1712273)) (node (lf 1466539) (lf 95668115193886) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 9150485879449511854132) (lf 1827019) (lf 1827019)) (node (lf 136905641205941) (lf 747675606019325960) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8412526040113757855906) (lf 14362894422) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 131953610063926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 9298167937122211463254) (lf 1925283) (lf 1925283)) (node (lf 141304224719069) (lf 1153011673955860492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11611185293) (lf 963877534184423468) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114897932) (lf 9150404802561591132190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803303) (lf 16844783636) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 891803990382395414) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 140753863868438) (lf 1335431)) (node (lf 16040452239) (lf 900827140072210486) (lf 16040452239) (lf 16040452239)) (node (lf 16040845521) (lf 6715398561528040243240) (lf 16040845521) (lf 16040845521)) (node (lf 16040960235) (lf 138004682096662) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 3228003) (lf 8560226106682844512324) (lf 112709673787531)) (node (lf 65424767508503) (lf 9297915697060171284496) (lf 65424767508503) (lf 65424767508503)) (node (lf 65427317907479) (lf 9150548925446248644652) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419363565) (lf 1130538759688732742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302683) (lf 963877532305375248) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 117659019165736) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 9298122883533751631926) (lf 16980353229) (lf 16980353229)) (node (lf 7986798679) (lf 1044926379994693640) (lf 7986798679) (lf 7986798679))) (node (node (lf 6715398561535624495238) (lf 878300893987373086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503909063) (lf 123158993305676) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 114359611817992) (lf 16443613413) (lf 16443613413)) (node (lf 1157563658807279808) (lf 747675606019391502) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 1153030367264423972) (lf 4630814725)) (node (lf 16174653609) (lf 1008916278633300040) (lf 16174653609) (lf 16174653609)) (node (lf 44535388905489) (lf 7822239234749645635624) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792233005) (lf 137999849816102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750407) (lf 3309935) (lf 9003056051943247773766) (lf 25840603750407)) (node (lf 66524279136309) (lf 7822230214356251344912) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843415) (lf 9150449847353957941294) (lf 1843415) (lf 1843415)) (node (lf 16175145169) (lf 1130534363923857512) (lf 16175145169) (lf 16175145169))) (node (node (lf 1843345) (lf 11678277678) (lf 1843345) (lf 1843345)) (node (lf 12819226783) (lf 138550008840236) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818524) (lf 9298113881832055013440) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440393833) (lf 1044943972181000200) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10920724715757726105608) (lf 774711505823563816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455614661) (lf 136355548954736) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 137998104985612) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 747675607227482126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 1044926379994841126) (lf 4765048839)) (node (lf 3557187603) (lf 1080987066810892384) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 7822338313941447966760) (lf 15101206729) (lf 15101206729)) (node (lf 139104127393965) (lf 138002668585016) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 3539321) (lf 1153055660595642472) (lf 44531361898505)) (node (lf 516123) (lf 7822338300747308433424) (lf 516123) (lf 516123)) (node (lf 761931) (lf 7379517383576880857140) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 1130538762775740532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 55528894341157) (lf 13423370312) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8265096220299510841420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018101) (lf 140753863868424) (lf 17249018101) (lf 17249018101))) (node (node (lf 15772016811) (lf 1134999476013858856) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 7379481342685233922078) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738601) (lf 1130494775464869902) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178773) (lf 114354578178068) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006739467) (lf 3408215) (lf 140750776483896) (lf 1006739467)) (node (lf 64325255864357) (lf 123154966773776) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 8264925065921484406828) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 1130531062973005892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122323) (lf 3539327) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056363) (lf 109961766567966) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 8855446060660679245876) (lf 2056403) (lf 2056403)) (node (lf 139104664330421) (lf 140747017928712) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 112163071557696) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 9298276029010826690656) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 882782497342423052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130303739076749) (lf 819750794189783086) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 9150485867354883948574) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803301) (lf 138004279394324) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 114354578456598) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p34637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e320d3c33d067e069a8c0c33b055d45fe2b085630d0d45f60498b9ea2f7210c45851798106035a8bbc08301591ce63b3879c8e6b1cd42b68738906323744185175824602aa8b9c47b0da545c60a981db0051456e029915aa2df0a740c6516d803e15f28b5c5bf22d30d741c9421d843a1a1a8b3c35d00be0e528b2c1510b9a15f28b1c18d15d7440c3e14abf95d62b1436c8abe95d71b6c36f8aeaa2c301dc400c80122bf238c3e2515da20622a243bcffd10ed456e1ae839300ee456642f88e10f85455e1dc83ad1b3945562be87690da2141a809c3cf0c1d40462e08610a01f0b8c42288f51075239e19183448f6f239c3db888f0a7d236e475874b0f731ee446d500d86161dba1bac35b06e9402e3ff8ffd91c2217a7fcc4f30a0a10320b1c14702c53fce187876e9f5b1da47d64fdf876e2a52401c35b0b0a0ecc1ba47cf8f9e200a7d6c6cd0a0d20ce13e858700760592405c2d1101623844194fab8dfe1dfa059c535025d02be057801301653ea626f853e9f4f146c1bc840c9f4b0c8c8094fa18df61bac2be4f9f862218fc3b94f9d8a82137e1a483f7912a225c42643f387e6137c1fb4dd98a1614ea41bc7670a3a1bcc3c14809894e22043fb47818a3e1e023f2c7670efe1e04365859f0af91eae3e287a9801e1eac3d447b38a821ebe3c4854ba1e6223224bc59b070907262ce81c90c2501ae2c38162801303840278053009a125c8058fa5001210848084009809e125c02980e12016002439e90150a9e0d5c36087a08013013c24b8053009601447fb804d1f4a0864110900d0b5a038480580d9001240541ab86c104ad0026027849700a6012c0288ff7009a3e9410c8221201a03848058dd900d201ac06c80090002071c7f98ffd0b0e17c445588ad0f561ebc400883702c60b4c0f181e50682095435c900e892f0384034804f00a2013402584971ff23e9c0a885d30442068c80b81c71fea3ffc2c38fdf0012001c000827d02ca201c08187b30fc9125e0278051009a3e7c24b804f009a107420d8fac892f174c027804d0096125c110854b083a20222a5c04b02a2174c24b81a3038e08846ec806900d60364027804d0012000420e8fa91f3a3e842d685870be222ac45687ab0f5e200441b816305a6078c0f2834104aa1ae47d544978ba6013c026804b0432125c39e854b03223ec4404cfa910123e827d8c6bf078e185a404c3650e863ec41e287b5895e0e8a2a5c73d0ba605440d281cb1f5220247d044978432174c034806b0096125c0c88365078a0e8c2628c5a892f174c0a8806900d60364027804d0096152c0d281cb038e3ea43da8f9c8923124424b8506a2a714e40a2422182a2171c0e581a2810b021411080d68aab1c8c2aa85f0a2a3146c208514b84ce0ac2809c30b069120d689f8834a00b0a048234faf83c609527d1cba301262cf26edc8bd106d376614c80e100d201ac027805100a60134025800900023ebc6ec900b1f4a40147fb821902a2069c0cf85610ad616ac2e885c7038e404c8068ff31ffa161c3a185f111561eac400816303c607948a5900e9bb30a640278051009a012c6ec8ff91f4e44ca6ecc29901b2013c028804d1f3e152e1b2804f009a012c0a885d3226606947d183bf0746105c20e84191bb63764119854b229f12a4283514986c645228a6c363029e011c014514b87fe1ae43325149871a115c1c551478b42101c1c251458a36141a8a1c3130289152e2a583fd08e1450689f88aaa27b16a4023838890b7222c42d4faf9f5e0a64070804f00a2014c025913d201644cc7fc513d9f5e0a64034806b009e0144029804b22823fdc0a881a7033e17442e685c7038e404c808900d1fe644f47fe514185323ebc0278051009a012c8998f9f883a3e7a89fc8e3100144f63a187b4a2471b2c39b4faf85320384034806b009e0144029804d00963e9c89e841d08363e7c7d681510ba606940e581c71f523e747d087b50e7a20263a187451f623ebc36584af0e6d1ed62d685850012000489185f1012622c40b187b5101102260918088842b085c10a8302a27b3e9410c8ff69f4f3e9c10c8ff8a26f145c1ed845908191fce89b87f28f831fcc3e0888d0a8144ee3f987c1111a150a89cc50f17313e8e10c8fa2a26f23d44465135a24e1502899c1510ba6069a3e7c8d50f9d448e2d691228fc71f8c0835131917a1f8a45bc8d5116d44be28c831b225b1d9c3c0512b91c62152894c5d3034921f647a887c903f23a440f5127a1f6223a441c897110522063dc8880a24b147c2095123801600042c283750be2448642a88e3115532d619383311969447e36d830f0ee1231e4638696a23b170c30746198ac21cca30bc6170ac21862479c5c90e65231e47988f511851ef63de88c6a23743cc47251198572445e17b8224a22b054c0aa8302a2271d9c18e865f0f0544468848344905723a4415510f86ce0da4283510d84ce442e0ec83190605442687d8846a20f16941c551058ffe440e470880aa2030d341a5489b91fe213e1a287bf8f7e213a3d3c7a71136157a87fc8fb104b2324412482391ea208a87ec16d039d43ee47488e6a1f3211487bc8f50fe543d647e87fb912e1fea879c8f511e543c62af88a911c2226a877c349069b23cc47a884486970d3416b834a8a8b046c2948325024d150e2a284db0a850bf631182fd0a0d) (ReplayFast.packedGroup 6 0x171403483a506ca0e8c24d87b520923fd414f804f23ce072c8e791ed0c2e469c82290350d66411c1ad90430d8e1d04006c5b5001922d6140874119e510d647188b4872740141c94431886213dc21a5005a3ca4102679c1b110170a74405807c91a7030c3e8c8e10fa122ee46a88ba87270e4c78947e18cee205442188c0872740f446990251fea410403483ab206a40b40d891d50b7e017c8f8880d11c61f841c98fe1232e03e424d84a12092170c67990050205234640a86e510862342469d0410b8e01a41d281cb0c2a166c81a83ab1e2520ee47a883b05c5003630d872311a623644718843113a1fc42af800d02291f9e14f84950726411c3f386c70e82210c46c87228727121424a8fe1208e03e48dc4069a08201a41c98065204a3c4c025902d233606c48ea875b00f241243e491c700f9466e812902d1fea466c2de85b92092411435391f4a3c317148f051f58b8a0f24257860f0aca1cc28cdc1b1053605248cd818c872701a41c99040a3d303cc10051ad8ad6184242cc6cb0e61215642a91f68fc702ec8ad43939e2640f47fa8393205a012c8ea83cf09ae130c267903523d24754816835d0096171c7f080f90fc64124250829f23591f8e7f0902d23ea33cc42c9047117a0a0424387e2a3eb3f8467990470b1e121c1bb4cf38b321b2c38487030e6e099c18d828c87273fd4789903d072640b402591d519e647a681281b100f22bac8f84cf3a05a171c8d390471fc20a4c14091e90eb6131482484a119e50e4e0d48ff51e2640b402591d500f21f244458813072647c614d91da80d301a4789512982a244a28f1c07d0d8e1c8c8f8881490c71cb415a438b86c60e2a42ac0c3233e218a3f4c85511c6017c8f1439191c21fa2034d04100d20e428f3c5c50afe072c8fa91ed23cd47e614d818c88130d8c0228408a3cf479c82151eb840619da8f3c58b2069475e1ed843280d34794034407d829201f28e8c05323f9466e8ea919a917f0a6c7fa485f8c361902034c85f23ce217c03481a923d6473c82285c702a206a40d18203207a475c8fc85b7117e410a42fc85f00a20134904902490bf475442f91d1207948269038fb8a3a3474403c52078432088242fd1d510bd48162b78571005148061ae82a72356476c8e9d1c710cd217e8e9904900a6217c90048bf90ce186c44588bf0cee1a2482583570aa21e82901c05300f148062dd9168881310241c451ff809e01e28e9d1d323fd47862cd91e0a3f714cc28351d3a3f6409402891d323f947268b5885fa392217a8fdd1fb23ff40f43dac3650b860f243da51fb80a647ec8fed1d500f147ee02987cb108621a48fcd1cf208a47de2db9168a3eb072c3598610855b0aac15683028727072c8124391a0820e4c1c851f38786184a8f8c84311b147be471889d0abd475e2cb81a923ad06960a881a4872747941c951ed8b8a0f0c2cd861487270e4c0d491eb879247a63e98616a3cf40940d8902c8007000c06151e58ec6412a1c9c3932059478e430916a8fa71af48254393a07a014c1ae81a9036240940a885c70346473c10c8203208a3ee42db839310be218c47088d50f861f4c061800300e945be0a4805100fb16f48b7407b80f6000403e51e18786183a8efc35b00660dda8eed04705023f828ebc6110d5e412a1c8d04123ae0e428ecc1df0605457e8af8854a3af3fd4027807b23a31f0c47087e90b8a0d941e483a3095e41247fa91d1053e40b28e8c5c506ca0f241d18ff5009e126c08a80f91fc10e4681e904100a6475403b87c91116204c8e8829923b640942e391d70e7a1f2c421886906ba3fd48d5904923b216dc822904b0d4647740c886110aca0e428eec35d0d0e15cc1c8c39109361cc28edc1490b7e06328e8c05323aa01dc3e5884310d247448b59024a3af47548eb90490b76456a8ebd1d7204a014c8ea80770f92222c41c875b23a20a6481682d3068247642db90452096154435187a0a3b347548ad51d18b8e05448e851d780a647548e98076a3ab00bc7f0516382920a6c8b1807aa3a71f2c421886922d547460e581a4a39f086c11051b1a36220528ccc29b0e8a0a044059198a39b004401085a5092a0e2a8e5d1bb00f1472647087c300f107ee0fd81f30605471e4458812a38b15cc34351c38b0217c28e0c5f1237f45a48decffd115146ee3e5884310d245a28dcc281020d46de1ae83908d8b16bc0de872305a21b141398708a35b46ac8d68114a20f0d8c8834005809e04540028078a36b00cc03c51b3854e46628d8c843116217b28d7c3a5078217c42c29034a35b1fb443251ab8b7612841ca51a9a312014c4578079056f222c3e442b5856a0bbc15b51a78b321d8430a4833828e20ca8d2c70304d619aa8ccc1492331468e0a4829d036606348ae85f2a343203c8cfc8d50fa546760a481b10316466e5758078a33316cc02d818ca32f052407c829b031a04548cac8110fdb22f43f6429782da0a4e14b82e70525464e08d852706661e1c87a8126a25301948944c83991233c41888c8299130c2c1838309191146460a7804302e91c3619285291f511c1e1ed842e8cd71c342b287068ccf19ac2b18666a31f14540498f9f0c7e07b48c6c8ed10432324410518b8db61b7c69f4087886a10b404380d6a31316c42f8518783a608428c2c5a902f9020e04180a8a3071b2c3824f8d8126)) (q (ReplayFast.packedGroup 6 0x485e446853ea42b14fc41e888ea427099c14652118e4621c4456520f83be15f2906c4f509fa10ca905c1a7240d482627d8505085d47062d885852381481e29b812ea403165c30851fd87d2200a8fcc6a7202147de1ed840aa3eb0d5c82751f18a321dea8f3c5810d2217aa812c05b204940d62c29034a3bb04243d447e7a2d21a3c3f351db8b021a442f751d38b061d142f850138072404a8e8c58f06ed46ae29b833d025d003e00780c2a3471d8c8d1504985364122576c5c30ea62162564cac9021a2bb2007d19f001d17d61ed840c8be717d42a985f2a35316847fa48b58e8622d28d1c6bd0c2d0f7e1ef8088a2330cec88c51a187d60dd28cec7610931466e2208c58a33344848c25197a30a161401e88ab22560dda8c7d0f7024d46162c285eea2c7172c1d1445590ee1152824d14723a645ca809c3eb100523a647491468c07180c3ad87611f571b4c2be4cf389ea13f421748f5818646840c548e990d220540c548e3843623862e681a2917b13ac45e48dd8a621c1a46bc5d3074523562e283a2919302f43d448bd89de10ba45ac5b32345229e028919c914b0ec48d448a38362458a41cc5b3107122860288cf2913f0c448c742fd8ed60bf244bc3632091225602888b49117017c900488986ba46aa443c05f23e10876355821c80d7051c03548798ece3eaa428c59b202504a608d812882c3051c0b04165828e0592093c11b024d063e0a4818e831305240c4439586ba0e520c5c14903150e5e1ae83968ffb21443fe47dd90a21f72421c89711291f5642187d48f97210c3e5481d911620723d8c88b0f61219e44588668fdf222c3f740419192010243ac8c910e921ae464886a9033232440c47db91921f6a416c8dd1059205e46e88168b2b23a42ca483d91d220f23ddc8e90f7521ce474887289d323d4274482f91ea20ba132c8bd04c921c645e88d687b323541ec47ad91aa1eb2437c8d510f120a647188288f9b238c3e647a591c21e922cac8a70b29157e452855e90db228c2af48419142157a41fc89f0abd13a644384e8907b222427443d990de0f62414c86d07b1207643883d885c72104171481b907e0b8a3ddc83d05c50996414826483af20740eb47ad9036075a020c7bb0081003e3d6800e8f4b1e9400747b18f62003a8bdc05923ed45ce02f91da834f05440d3516b829e46128aec76922e5451e02f916a8167047c05947818ece1e02419c1b9106544f61b19146892f0d8c24b41c98b8e0722042c061010903f609080fc8da71da436941e182a607820d1c151034506860a881a082fb053c0be417b829e05ea0bbc14f02ed05e60a78178833f05440cf438786c60e1a1c6c3630719188e3b586228eff1d9c3bf477d8ece1df23bdc7670ef50e8e1b283a284e30554138448386d2120a0bac14f02e904be08f812e8f071d9c3c1438986c60e221c2c363070944ce0309206a2270194899510d86c644f2825c51f222541262008388a08f00a42b781a2a08b1e84379879e8fe31de43cf418d8b6605243f8818ca08713bc219503d8d1617aa81ac5af0fe246ca204c5a1081140b619d910c902b210c40a5025836641127fac3db08213f862e487309e2745742f748d98366466241cc1b30e8601f43f8d15d0be11f9e8de85ee893f13f4259406980d23c4c24f81bd20591b1610180c28aab14dc29ec3db0859127e7899043205a3c4c7f0802f0aaa0e9403483b7206a0ec481e91d11fea03e424f849b095e41242d7829f0fce04543f887ef1086222c46c88390e461b1c82385a520961d7c362449f8aaa0e940348f13076240f48168fe1076e40d47fa917b06c6175c1d185ab0b9e174c82482b5204a073c14f88b5232e466c24e849f09aa13446218c3f0a1614f48eac489111e21ee474887aa3a30d8c03487450e86411c82491cd095e173c1d151bf81da035a3e4c53702891556789806923a21f2424d84af20923fd48168743053e46fc2d78554a35f0524104818a86ef0d6c1bb47c98f92410c78947c9a05a1f248fe8f128f933c4c3e49043809e3fd2458c14903191f263e4888b10261f2c42188b123a20d940348ff523aa411481280650ba6410c1d190490b5e46ba822c1490b6647e2821d1d10b9e47543e4888b10721f2c42188b106ca01a403283a3235e16b4822821b22660a64168904310b247728eac0690e8641242e791d4a3cb0c6c18151d1a3a240f28eac0690e7a1d1442c9046a3a33c4c02991d510861f2c8e851e381b601da8eac86900d2471e2d891688aab22c446c8554a37f210c3e587f1000946e60178078819f033c014519ba05a0d940348ff522f60e8c2e785d320920ad43a1829f188d45ee0348065239a40948cc9046a0871d6482550418b6246fa802d12123113ee63e5917b0bdd22fe8bd87ca8007000c039489d8cee157c45c88e311390e4e02d919680d341048f29005204a40b47898051208201a42cc90470726412445a8fe0872741042b283930b8a1f4e257873080d340b478983930fa63fd480290250536018c7dc81b100a2052482085c500d20e9430786890d4e1acc82290430b72082430d87e103191f4e8029025205a3c4c82083930b8a0d9403483a50746126c45f87d3208e466c3da9048a33706c402885bd0e82478a3e9c39300d20e9482085c50b321f4c30747b38a4e1eca802d0051e2641041c98065205a) (ReplayFast.packedGroup 6 0x438c46b841d229f41ac8d08fd8895b12b48a74faf9eb2201606d92408803000c86d88d31eb23ebc1d283b907620edc86990c5215a01142008805221a0e1c2bf85a520a2121487280311fde407414280f9020f041c0b24faf9eb23ebc027901c9f5f000c86d915920a2161c7d788d31eb201e43e2913f02ca422c13e8feea2b33ebc4698f5923463f640268079234645647ec51a381d2010c0fb8082a2b33d6402680430006436c87187c3056e440c457915920d646861048414900b0efc4025159a1c6000c86d85ad11a607dc0e381790afe169c84585f10e8a43927d7cf59112f00bc7f747e78b5a1f9a402c045112d085e13f8804820701cc7ac400391a6438c0018f97042e07340e59051211641ac2dc8fef04fa49647ac802d0fbe040c07c901c952f164c1ba4a958b7200b406d91a2900b16440b24217842e45621e3c3ab22d1085e10b9051078e0e947ac80031f2e00b440288d321c6038403b87c522560f3492290ac879b164c8d042179eb2000c7cb802d11a63ebc10b85ab0b8a431440291cb1eb1085e2ce821721a61afc3098217078f434c7d78f5900063e5c016880511a6438c1e390c50b6e472a10bc3cd215a3ebc10b859d1eb2000c7cb802d100a234c21c80e107d6103c03b8a970f8a0914895861106ea163c874875d21c90f367d782170b3a000c7cb88d321c63d6491883cd21a6038454a92458786431491ec5b722b52a56309824515290f3635f83cd0c2548c67d780031f2e234c7ac85ab0b8a171c862906b22b6434c1e6924ea2b700b4070915a9f5f0e948ac43dd87ba188a10bc59d02f205dc0088faf20d6171c0d181a5042e467e13382b29f5f16740bc804721c616e485680031f2e20144698f591f5e1f0c881818b040608247ec919f21a6103c07091ed87d603b454b519f8d7e3ec607882529f5f3d64016807900e60ed41d580db21a6490486240039eb2467c001802b006248f48284003a116000c8cf86bf01ea201446990e31eb23ec483585b923da1f0c03c83a5226243142e2841d0c263f642ce820920a23ebc0c551eda1c616e4001880511a6440c7fe818b04123f6420e90c5226245a27d8d08b0006467c35f880511a6438c7ac85c722663f648f680790f861f1c7fe8ddb22f643141e38fb122520724309873d053241442cc82d104fe43928f6c5c7074a44c430b81c90c26431439e90510afe166489490e5053209fc0b28835906a0b42402cf5900a2013483591331fb1041e4028106a33f438c0e5906b0b723d6402881cd20a200c484580030d7e03d44698faf031608247ec841d218a44c48e44faf9eb200c44068813227e0adc03c83a51f5d44c67ac9231075601148564faf8a9e11c420090ad0b2648ec7f7400391a6438c7ac90d3000607340e59051211641ac01885b91f5e0e941da90ad008a166c1c58fef090a407407c827d2472041c89888109f5f438c00181cb20d616e47ac8051039a4144018908b11a6496a407cfaf02c1000e8698f59000641ac8998fd901be203c7ac91331fb201342e388d321c6467c856803300ee1f0c7fe917b218a0f248ac519f808a166c1e7838b09a21852407cf59074a0ed41d790ad218a01142cd838b23da0194922400391a6438c7ac80510b7249247ec80df0412062c4078813233e0adc0015249a1c616e47ac80512116234c924924f24ae43141e190ad0066496e03c87c324b3440c91c901ca4af234c824901ca4ab080c453524f82fe422c80e82b524970a6c61d52499eb20e941da83af215a4314022859b0716492c031924589722352921c59b215948be2dc805101be468e104807715d6062a8acd1a321d1234e7ac9159245e436c92188d31f2e010c9225243802200540098f59249242b41da92430d7e434a924cf59229a4912921c3a503523d641d590c50b8a184c845859d036e4142469d22f21b600ac0088f5911a64922920c41d1fb1234e7ac913304423f64101804d00fe036c03a88d30f8548be9278f58a2b3438c7ac92411f2e4564928924320a20e940d48f591da63b4484581b120d648bc0e480650d7e43141d790d2a487490c7ac524b9eb247b47d890ad076a434a8accf59005a4564862924b1fb2013406d80750f8a1f0c3e687d124a23d6406d807f009a495482881ad20d601943628220a4ab17147ac802d035216740bc81e301360f9492990ad07d6434c1e386bf0c25494e1e18388a4973d64929924b21b5494e03181a91eb206d48358219249b174c0d151599eb245647ec924d24a3436c927c1bd211549367ac924ba266492683592478362422a8acc02d01b64562920cf59248249168289243836e422a918cf59074a0ebc1d59230a2b301348ac5241a11648fe0d48f59037a436c91ec1f723f545668bd915900e948ee01e827d02c948e602d829b116148de2d3817aa28300fc1d481652282462291ac26706760aca8fdc59d02f111e623c91faa467146c7fa42d584fa20cc41a82d4a463434c856859b112d48be2e3859d034a068c0bd902d02f148b62d4817aa45716a40bc522983ee05e2913c35721d1489635590e8900b44c44025223880211c2910c3a507820f1485690d30d1e461220ac5b3036a062a207c40f09de1052802c585200a404a470c5f507b613ac2164223844623828ccd1992025487e19e82b2a43b03e4087521b86ae051290cc6e70af9))) (q (q (ReplayFast.packedGroup 6 0x1d22874d0f30f11439613690e388fa03f246fc7bf11bd436e3c98feea1a71c543c350c58bca1a6a856c6250ee5422e0b3828ea0d70e7c2be505183020aa280ec7170bca1d227fbc671118d23262b288c89fdf19548964fd9908614ea463c8c70f113ee643983f49f6346340f44bdf86620ccc5ef4faf86661e1c87a81289af31c5c3908d789f2f144c36c87709eb3138c1fa4f1d8f7223e2783c7210f0d3c0e1968ed38e2e1e1a441c88311f93b462d38176919315cc33048978e1e0aca41ac59d02ed206e0bb81750ac200440d148018fb61fe22a9c5531002017c02e8f029003154c78e805b1e0d154e027805100a63fda0e4c59b23e5025e10b827f106901ee91d880100f5000e7ac88970006025c21590c51eb2108486983af03911056384870304ce47920e4c415012e44cc83585530392000c7ac842b239243122a9c003012e154c7ac4415812e000c7ac84150aa7014c2a94415812e000c2a98f59112e3d6486d83b10b6246ec0e480791eb101ae2c380310f8a1f0c89f910300d6059420a830d03a6206a1fcc3f900f1206e2d98051082a22c412e832904221f36412881a8d4b1a943094553885643121c8c48723a1072604b80030352088c0e4906a8447018411141c9a48e3d6204cc4010f8a1f3404c4097839241ac7ac8fd9009a3fbc017908b0362025c06c8073020640720c4c04302f1040e3e1839122061f140a49239053603e42ab81891192487204bd2271fde3d6484581c920d606c40178fd9009a3b4c2a9810321a6037c03987c50f8644fc881818b04063b4412a81e3012e05848284ed1a44a000a04bcf591fde00bc0e4906b211606c47ec804d01be01cc3e287cd03c607dc7cb807f012d040e76985531fde3d6484581c920d606c40178fd9009a438c0818079114e1f1410187cd227e09540f181611f724142407c8450691058613e816082073fbc8718ed30afe3d6484581c920d606c40178fd900060e9476890db0b82040c30987c50f86073489f910320a243a413e8203101d3b461d2857f0b0a161c2c190ad20a23b448724ed39fde3d6484581c920d606c40178fd9009a3ec486990e31da6436c898807300f2036c1db8f97215a153c7d75131839241ac76990db1f62434c7f790e31eb2422c0178fd9009a1f143e187cd227e440c419841520a2080c12a81e31f7307dc7cb807f01b6025a769cfb121a63fbc8718f592116072483581b1005e3f6408187c50f8644fc8818fb9040643a2081cf59009a000c081807901b63e5c8988ed2a1d307248358f5903623f640268003031616fc76950e38d5a000a7d8cfef1eb2422c0e4906b036200bc7ec804d0006037c03982b7115e3ec434486a721b616cc1dc85ee9f633ec486d8f591fde00bc0e4906b211606c47ec804d01be01cc3e191030f8a44fc7dc820303120a6c80e4fb984ae09540e681e302c641427d8cf591fde00bc0e4906b211606c47ec804d01be01cc15b88af0f86440c3e2913f0b6620cc1dc8415116241442f8820304ae095415f82c302ce2aea7d7c3cb24452a562d48a9491a700440bd46cf8d9e09c243fc87f09451f4602283868d8b1d1401788a48ab316a4023838c8393000c7ec8f590392156435392508ab3000c10d85cd0352068c03280111eb24944862835d203a06a47ac804d1f5e422c0db9051247e3e5c016807f01b6030603a87c50f863ff43e89169236e03042ac91dc8393000c2e68fd90d8a436c8e781cb0d4e01948628faf11a61f1489f81c91f62135c8084fb19eb215fc2ce85991f6241420e4c0030b9a072c3538f590392184c828857f0b323ec601891a302c93ebe7ac83a50756490c30946c580063f647ac86c511a60ee41d890d31da7106c86248d39eb201342008f9711a64144018807891a73d640e381f7008605e42d491b521591b16001821b0b9a3d647ec804d0f863ff44699051038e1b12469c7c5227e422c4198fee8d8b068c03290c50762471a001c0032039106610c8fb0880300b402691e287f3002403d400387f23d642008f97005a234c0278079083241447ac804f07f210047cb90e30006436c2d688d30f8a0adc89588af0d8a434c8ad8805202643142bf8583215a43940239221092a0e2a768c495152b011c1c546c58f861f447fe9103083241447ac804f07f210047cb88d321c63b447ec917b00fe036c54a90c520d6453c2e981c70d8a068a768c7c31ffa0fe4871800321b616b420e9169218910667ac804f07f210047cb90e30006436c2d688d30b0e20148698419218a46ec46983f91eb210047cb804f005a01e2402c02d0b5a03843478fb900ed10667ac84011f2e201420c4493a2420dd220cc00321b6161c7ac804f07f210047cb802d21c616b446980770f8a1f0c15b913f0fa222bc03585ef03c61a24874841d1fb201fc061820301ee0d5c12a43f98006436c80e83f920a2161c24943f99eb20e9400190db0772434c1d890c5076e42b47698ed10b52443402383f907fa0e2c24784190a0d124e2008f970006436c7ac83b921a60ec48628faf005a234c02780731eb2000c86d83b7215a0ec486283b921a60e942008f97005a234c7698ed10f8a1f0c89f910302ca453c8ac84932397105c256449387fa124c1c285a523473fbc14290e4a29f000c86d90e31eb20194031914ea2b33d6400190db076243141dc90d3074a) (ReplayFast.packedGroup 6 0x141427d81ad1c9601944024559887213cc282840b1d0214046f580c11c6601ac6e684fb01d245d40f180111b4e037c1da804d0ab206a40d68e4b100b238c21945598b2600fc8b081628a030304719806b1b9a10e4091811f01d603a40f1855900c6140406b8e810406087c10c803f0b263b2c72585b91b4e06b4028910502c515660358dcd01d6030471984390ab2369c0308e4b035a3a5c6d383af1c36412473245598a0a13ec091811f01ae087c216450180d637340228363087203ac07480c11c660484091811f00c6035c0149205043e086411682271d96392c0e48eb9035e1a3c4ec40e98a0a13cc09180af0152011420540c180d6373421c8505024213cc09180430182453407440c1818210e428284fb085e01ac6e68043024603ac0fb80a8880302d421740e9881607dc05840c180c6369c025806b1b9a10e406081f701d103066f580df1c3610040608e4b039a3ae42d988a31cc910060608e4b00d6373402183a50802012c6d383af07720ed474b8eb91d02386c03191cd1bd6380406f802f0a0206a495181031cc914062ce82eb05f20a440bd440180d63734021814f0242048c8a6802906ca3a041d38e96818310e428284fb0182018420040e9808614142798123016248ac20540c180d63734021814f0872141409084fb024600a41b2842f00d637340918043087213cc2828121229a102c074917480d710e40608deb00d615642808e4b038e155a2acc06b1b4e10e428284f3011610441d283b5221a3a02280cda711ea01ac6d380e1018237ac21c850509e6022c20881210246140475c8559229a07348f68e808ab301440bf8063256d14066d380e1005a014403b87c5225601ac21c850509e6022c20890131d02443408cc4cf0ab101ae6d3802d01c2030408c8e330a023ae41dc81bb0b0e2bac7258051100a01ac03b4aeb818237ac091811f00c208648df4557843201844718dc48a0303046f585012266392a280ce330aae3a042808da7035a2baa280c59b06c6369c21c850509e6022c20884fb05f214041d283af24a60e2424b8e9705fa004400b85c50f6a12547d54aeb9b4e014401680e1018237ac03b87c31ffa2bac0768a7695d70f0c8a38e968aaf369c01680e1018237ac1da83cd10ba44cc3e58e4b00a206b403b40c18182369a200c065085d030605a84390a0a13ec2198e650aae00b406e807f0116494c06081a9038e072c2008e331d721f1489f88331c01030610d804d1b3e3a5c70d835d0181155e725855711eb06c473245579c96013406e807f011623d4765925308022bac2ab5253887214142798411074a0ebc1dc83b51d2e3ae4740859b24a6125c00891630d4e12e48f0455780fe01347258e1b029200b420087c5257a22c42ab87a901f2380295ec29b1cc923d610485b911e94aee2978128a49b173c1d14de58b0206d42f74dc58a0a13ec6cf842c9b6f17ac89090129b3f01949264d859042212a6c0cd851b02036c06e8d9e9b03360406f8dc49b0b36146db80e11bc94ae608f8144a47b0ebc91e52b79c96386c74b8e651d5216fc1d788a2a56b165c3094e75875a0ecc73a52b386ca10b2956c72d056539f61d38e7c9f5f1b9c36947cf8a5e3eba1e5c3cb2559026e3e7809aa20b44140c552b18f8a01ca957c3cb07fe4ab624a8384a55715cc33443f9805a0fe2954c61f22c94a9e2d083cb07fe0e22952c1b700f148160908123240930b614e8c2ca547013c03952a18b321d84307529f87de0edc1ba529d86ea457c03b529b8a521fca94cc5c703454a5e25782b2a52b0d9421b4879864a0d1a327c51d063621e2322c6450c9e15f2418c83110914a4e1b1836708154a4632686430af94a3e37686fd0af943c62938ed30a9614fa316c63d0c5a43c2946c56d0ac21c22945c65308253b4e1968ed2a513150c07192878fba2262942c07101cd1fce09481ef8fe614fa0f5c1ef05b207aa941d0f321ee0ccc92f81290cda02d421b449f8a66127c21b528188b6475a93fc3390f41427e84f8f47075642d293ec3b507663d5a93dd0a71e760ee48555279818e0e8421850f1a1e217ba8d2d1a5051948ee184923aa4ef169c0be4f9f8a1a44d47cf52758ca6102a67bc1910569337e93a8cf70586337a93ac2c90576344a939c59d02f9491647c8786905b1b6c18886350ede23ac476882d10424912938c34d0f0d49be411820aa4db17440d0526b890203f2934c159059617948175267862e44b2932c061033d498e0e9818104194986338925f866614bc3c4525d84ea20ea92dc311173149662d18178a38b15b48e252578a2a1dca928c6d10905493e37a828e904f209c10852498b4605da413c7fb104d491e0c0820aa48b05640f482e10511490e3388784a483074c47288ed104620843de820d03d206bc349523f82ee169c2d187829da7149c769523b83a607b2918c5151f3d489e3359090a44b1bd43bf408987c60314044522382fe4632910c199230119463d8886c8c8f1944323857ca1a714ac869521d864e1e1a8f9c2c711cd3ee618786e30ee12316463869709c63ee446250db863a436a8f2c2c70689478e13391dd82ce0a328e8c6710f11473e1338290a39313dc20851bb8b420e2a8d1d1110ee1463638782b4a2f714bc781515b868a45668848772a29f14643bf50db8a32436a898c5cd03411d2638b87871e3a)) (q (ReplayFast.packedGroup 6 0x43ec42290f30616348c11f820525ca0a4c0ab84c516ea3c1c63881811a9e31c41608071037d348e11f84d7040b3e94422882f10464b44185876d0f3a4bdc7e692652006418c6918205248e2dd438b93009a47211c87d884521e61e24847878509b61a9c153877121121cfc691521fa43e0a4a989c63503a607a266bc825042530366068cd6a6233e9442288230422074c59c530fa4de2ce2986c0b5025d4c2e09792eb81a24baa976c34321f2049a37bc6f725d94bfe417882303020b0497f5309969e02ec58341c580e217a40e2530781b20512982c25b10750aa617082050551034e1978128819f034c067530382e20a4a961c0bb065e4b0a97ed2fd17754bde98192f718ed4c0e16682c11a454c065ba8b2103024bfe82882e104154bf61618b74a5f71adc100526f86463e940e9926f10894be63818290a5ef0b0c62152f59d960512963c51b258d4bce87c8348a5e3133c5d452ef86460c945f052ed86320a42606c0bb18194bae0668028a52b0d9c94a52e985ee0ba41484a6184d61b4a52fca5f14c215f2973c63519314b9636a86f90ee2144c5d452e38a2a2e7a970c77325bf4afc47852dd87c2188a96dc269005103a6279850501d2104296ccbbb1cfa2ea2907d115241e0c0a96bc32506422fd296ac04323f54b4619192d0a5a743ec9188b38a5a30c8465852cf817604a2607ccd90176303a966c5650ac21cda965d22b05294ace1b392b2a48f336463b8d230646491a368c6d10af94b2605a9206a58f0de420552b78a364ada962c1dd07b94b0e2968128a583115c7fa489f861648c444f88f105ba4afe3df8348a57b07743115229808648a295bc37923ed4abe086852d024d4a2e1338faaa4af18cc92b52598afa4814929c19b056148ae17b8200a43f055c0f552058e4e1cac2be51ed8cf219f42be51d184ce487a8e0c533086546fe23086c28cf719ec33f857c9fef0cc47fb4749865a1d22700c75f1c01017e1d6805e9bcb16cc6f2448d8a16123242ac05910a945062c99140a00b0eb48025199876646628d6c3a9238146a637c91ce9d730cc48e84e2b87b63ae26c8c5ad1c551f9e2c187e68a03364428043c780a60f1a8d0c51f251520b6165882ca1170c64845416180760582882c05123410f3601b83cc84cb053413241d78296075a3d6c14b0f590f661af83d890530d7c414481d86be20727acc52f22093c1e1968f069d0314c47ac4e7986363a02202c5171cf103d607a8404952f00fc54b4fb98a263ee20e4c5c503910e4601e8390911301744445175a2223fca765c5371d9545b6023922a91af019446b516b808e45aa8b0c50d088215028a6c8f1228f1efc7d2510586661e1a81ec31b0dfe0a427d5c19123013c1e2958f069eb30f6c22c84329e270c241a1462d8c6e18b276ac52f21ee43cc093829f0f0d3b2e19f80d5025d12c62e784b107453af6293853e9d7346a42064ea98a520434253854509ba07ba404c809024d0a8e87987890f0a1394151883a9d4b0b041a54801825220040724e978a7e3a4e2a587869d1f0cf41574e818dea1df273ec30b1f2d39e61ed8459082139d607187d70fb243dc4398f590251399632f87809cc31f040944e4b88b63fd2203c3fb080e141a723c065078212bc46b4e338b3e4aa2717c0310b0e2292715c581207911e628d83db08f1228e2e188a29c4f0cc41084e1b895e1cd2700c7751bd715343cc47e78b5e1cfc2f8405f80be1f9a6f3c5a1255d3736789818a9b93115c3834dc5853606326d1c6f30efd365e15991129b2339d474783a91cf123a602f88e89b1b00848b648e98b7e23a247ac58506e90efe1df88f495d744d43b948f587fe4432451c75b0c2907fe02181fe900b4a3c1484591808e041a026c04d00d515660308558880b07f420280ae8aaf38046cb88f51b4501360d4850505d613cc17c804d0b22168c08381f90086011c0bb840d05222bac451855710092bae35983cb0ec246b2451caeb1b4636440d98d96900b141402685910352041c00884fb1009164602681a90a0a13ec20c85571146365c47a85911b45228e02681a90832155c28284fb114616446f548a3809a06a420c85570a0a13ec45185918b220f2421744199c3636346c881ab1b2d013607b804d023e153c0a283571b65013635c81a91c4e168c08381f9008600440bb81a904a6080c12c82eb05f20a447158aeb0832238c02683571ce101360de8dc91bce3af406d807f009a37141d283c510aa3a4a6e2c50509f6371421b4aeb95d63732715c3d10ec2185a713c1a91c020f442c88e1b9c3606dc0d88e269c3738f40d68e2a9c03228c6f5ce61037638aa451c1bd1145373673081b51c7937160d482f305f206f40d88e471b4f174c8948065252e0e8a575c1bd0362391a47ac1b9037a3632451cda3036e38ba280c5011d49164635985c725691566091811f0432035a0ffc5a303fe05e2280ce7d1d250f2e35985970cc9041e0fc925881831644142810680d701ac754811f01ee0302081c5a5079503062a7814506ae3b5203dc4950e1101ae732807b06c601ac6e680450ab223d47258da7114614046f5804d01be030471980311c363804081807291eb0484091815100ca00a203dc07b0ab3140427d8505087210ba03dc0c11c663a042c9855901b2369c1da88a31c0201ec73248a3835214040608e330872) (q (ReplayFast.packedGroup 6 0x4d14083824319a605445fa826716424d3c1ab82b30ba2068c010806102e51bde77a8ef903723bea0b9c2670632303437b861102e6166414746f7981a099c18c86f70ea6353c14781f726934d246f74c0d84ce0c649ad8d4f0dee43ac9b18303181a303c0f885e51eae42240db904e8def099c37b535b8aae07dc9b193499b66036c6ea50eb9ce63b240de8db49817174403081a297eb4d146698d9f020e090c0d0913124da49942e3934926a64d6c5f0cbf5093e2f825fad36317ea303405d849f0ce2302c39090eaa693334c9a29348a6c73bfc7eb81bd1f99334e99e8cd2a6c319b4218532fa65e3e22969c18120c5334e9698cd326b62dd45a7818120c64d7e1628bbaa6bb170c399535b86ae041a9acc5e30d314d5e5fa8cb0a0e3120c2834cd3a69e041c121835725a613145f08bf519a63fec831829f20e23c8c0de875b20d137766ef8ddd06054b4e9a28b2099a706045fa4be19962334c5f08d218a5a0ccc783810d25a52fd66908bf526ab0cbc87a5353984e31d46218bcf065243d29a8c33121a54d3e0998106a69b4bac1348302a61714dc985534ba0c63c8c0db9028a693499490346f78dee48129a3c17105194d1611d8107820e2e129a1c70f0f15335e05d82a10ce2335c3fc5341866a0aba99ec267055d041e1a08106a1eb19c415090f524bd4c7612d8294a62f14ac75c510b867e442a97fcf19035e3d5a97bc66d25014b2698b8d24a4770c2c3b84f8390421fe2413c1c7044918b6338882684c713943c34205908a0d2a083c107040a491c99d83270692098c422826721ee208c5dc8b4f16720a8433881d3160e08340bf8e8e84c74cec1938349108a208c5dc8b4f16722dd433881d30545081692381072676081419380d90692211c40f931d015e2d3c964933f03522e7c59c80932476189497b83270692211c40f8b9f012648ec4be897916ea21148798bbb25fa1c5c7c48dbd267a4bfc3c286bd087e098c33a862d1f054b26193933b0692211487b82a11046099c9648b38a67f0364127531d820e4cec1938349108a208c87b8205267e099c98e533f8636194c28f87830daa4c643c6933b064e0d2442487b917762dd497e87170e954cee1848b38a63b2d3c59c82a12593074c9648b06820f491c10281070dea4c8c102810726224c5606c8256a623195497bc78d1cf140763369314840f14bc58341bf969e19c45dc4107840a1d9c0838207040a0c6c0838267051a059c14886fd0dda1d9c06c931c820f06fc11381bf040a1d9c06c92f725720d2c42487b9045a1e840a2833f2216041c14986d517722dd45dd901d1641041e18d8171020e0a2c3be41bf837e08fc5ba92fd064e0d2c42290f3169e2eec5dc92438e2e490a97fc82f21e62eec41d871705530aa43c241bfa676081406c825716ea2d3c97b834b108a20bc18d8327164206fc146825b262241420dfc15725ee0d2c4258819164206040df92ff01be07dc99ecf890d823e0299dc20501b2095c97b808b0caa48ac5ba8b4f0696055c425881925fe036c5908181037d4bfe422832716424bfc5dd533984164cde0bf82b4a66b14cc46b5333a2da0a4a998c66d0f1548ae18c922b05194cbe06d8f2ea15b48ec184881f21594a1621f92849ceb11142888e74a65b3c4c6c2923aa6573f349329062840f0364103532997760b3459053278eee443c9474205840a2ef23f2d10f0fc94c960b6828ca647059c149532185ee0a3298fc17f016a082a98ec145023e3a3c19e8303056617440ee8d8d03454c6e7898b38a633194c3c0531798f2060466d5315816a4a02988c71717754bfe38b92fea61f309c05d8bcea6030e6421852d3a1ea049a44bc8971eb1422e29b868121154b4627684fd08254b3e7478144a1c709a4871524781b24bd28e4c157052542b64238348a1170354940502d82aa4b6a781d0fb2159081606c8205028939be27591c8840b3b2c1024207a57240b2102c20501b209545a78327040a0c2c1a48845108e43ec87980d9040e39bc8458f030289422e84582569e070c2c1938349108a43cc42390fb1cde4c0c0aa82ef04d20c9c1a4884521e62dd44bf8f0717624bac0594e6f8daa4b943b88bbb09b63c0c5ba4205840a39bc92352c9867a3a3c0bf92c90415491e5a7832706160d2442290f705422c1c1858327069221148798267067a3a3c0bf82b30e1e1e1c291812f016a4c3a737cb4f040e08126a7c76b03ba0c0a103c32306160d24422884721ee43cc87d8d4f2612081a6a7c267067a3a3c159870f0ba21e1c29184db025e1dc406886d52116068a102c205169d348e2999280840b4b441858349108a43dc1028b07054314bc9674205840a4b441858349108e2dd442292d3054202d429b882316722e7c0e992810cda0a8e151820c854308149688b7505420c2c1a4884521e63c1c2628bb085434b44185834916ea211441788230eda1e745dd82c326221c5c73782a91076082c150900298e30bbc1728290909f3b544274205840a4c1a103d2bb160d08165a78fa5108e43ec10280b506324b44185820725ca0a4417780b316ea3e9442290f31e0e2ec2103c30b1f4a211c87d823f108a43cc18c876d0f3a4bdc7378c7105260a3436a825b0ee220ec26d82070f1131c6425881902ae07dc7c480dd01b64214356908f041206fc5904205969e3e944258819108e) (ReplayFast.packedGroup 6 0x336c198880499af4d5c5a7818126123772402ccdb2592304466b8d7c8fbb008c00b80aa8e933e0479480db1f8d1c0618481e882e710dc1cc8470820f05cc083449386360a420c3c31b003220120b9c187045e05ca1fac025003202a20b9c173030e124c18d833707ea1f74133939b0e920a4437e87750e02192499e815103363da26eac52f0666049a380d38b0cca37543804f6992fe4a3a76ac3570f011f7613381888e93124c1fa818706ae0c6c13383370ece499c279821526790fd61ab83f48ddf0c6c37f851d0f050fd61fa81332736124c18d87dd0a3e1dfc36a8b07177614bc5ba8bb916421bbc2f287489ceb0ccc76a48cb86664aea3eec17301b202bc9c58f8907ea1bbe590935f16e90fd69cd8133030e0cdc249831b0dea1e4414882f704ce0fd40b984930f220c6c37a877f0a3e4e2c06c80af0c9e1bbc7c291c902e63dcc8b68f7f1ed2121c5d446ef830e0cdc09984930f221f740b9849306361bd43bf851f27160a4413382f70ddd1f760b98c1d00e2135c64b43f582e6124c18d86f50efe147c9c580d9015e3bac0b9849306361bd43bf851f27160fd4377c4ef09d639e40c387dd11f61fe45ba8b07065a14bc95d8127016a0a7c99886ee8fbb1894410921e87eb124c18d86f50efe147c28484ef09d639e4312864f02e6061c5ed8ca1193a326419984451cea039c05a87d70fb21f7437790f310e6232c33683f4a73708dc0c353998a36104c27e8498a6f70c44422882f17094dc605a86eea69f1664381856d0c211bbe9bd822489272ef49a784928d0b06cc791449381b205142498313160e1a140b981870676099c59c933d04361bba342c2670522061c19d81730d0a2ce26b4c63f1ad1372619083428927041c9b88187046e08bc09984931b922ef2978c59d0b320a4a249cbbd09262dd4590807117264bc48798f0709822ec29b8c107273604cc0c3822f046e0d5c6e48d2518f24dc46bf4dc982e62dd45838bbb06561c5c297917b0f9e23dc47e90f3016a43ec3fd8127021a2ec42998b39273248c41cc8dc9173d4e6e5de8187046e2dd40998b07065608bc1ab84d709264e6476a8f2ea733230c5dc8b21172618d42f3844b0d354bc618888e5177218d49788772a72f15cc2b58736a6ff17dc9bf539591361e22972c28d26c605e28ecc5a30cc51c063b591d88ddf0a441888267030e1b545dd897b12fe2c1c99e8897033623949188f970ede2e7c5d486250e021bbc2be81df07b91a16188826725ca225c47246838d061a142be539385f611e2978c51325e14e46879925ea71f064499e42a5865a14bc7ac82a5024d4e360218292a71745f459c46198d96186438153899106128a9c3c4810a0d4e161a6938386120d229c0c29126c63eb4381506b886610c41f0906aa55b0cf49564189a6c606241464897a1e6225a9b1c28d0b4e0a427c3c70f09653bee1f086689df321cc43d83f109ce1222462c3db08b610cc33c8ef885c70b8c150462d817618b415042e38ff60b8a0c3c107169e4d8c0c387951df5061e9b1818706361dfc28f8b9f1f0e2ee4284877d0c4a2d3c0b98b39012623127c3d363030e0c6c3be817316721dfc28f8b9f01260364057897f12f6092435086b90d662c84148826b04ce4a445ba93810eca2eec38b82c51f0d4e0627784eb0b9e10b29bac51f0ca61e0a9b1d363020d0a8e198882305454d8e5a7833106262ef40b98b390622074c0c38133160e046c15087f50f76096c148523388b648ca417c32706910aa619490f3105e0aa441d535b83a6079a7e5cff508163f1602280829df704cc77d4187830e041a271c4e323562dd254bc3e9152d3f0e198867104213f0628d840a9f67178c34d4f639b3e10c278fc53725013c6e1248b20894f1c6423a810d094d3c3e2e88732830f04cc0c347ab8f5601e20c3c1870e493bee9ba8b06830f09240c3449382e62ce20c3c133030e0c4c909818709262d3c932835716ea2c840c0934a9def3c6c78781b91e3d124e0c39309169e2dd459084930342171c1ab9362892706042498ef69df3116c219867d0afa19142d2840a892706047df81b71f65061e09981870b4e05cc0bc8011069e0a2c9ad933c830f03642d3817302f2004c00880d70086067c0c380d904a63bec5a7930916ea06047df8f630d7e3f020c3c0d902e6169c0bc80430026004406b802b22da03640cf82530d12124c35c86b3169e4c245ba8f631f86061c0c08fc91eca3f148cc8fc689271cf406c819f04a61a245a7930916ea1d847e18fcb1f923d9477c8fc51f7e16042d983b70bd60fbc249530f81c23be27e1cb211f8306047e181bd1ded3d8e7b18fc101c23bda77dcc43179e4c3c77d8c76a6ff17443b2537d88ea20262968808918b1114198867111894dee8948436a48714bc3a44695867a0512271c32924850fd637a8e790c4a1a541fa85d709c64d0c3b253798b9a1a1a9bbc3190dfa196c3be5375865e43d45dc53738b8e18429b8c2c51e5d4dbe1cd843082e705cc083472597722d3c9aa8b068dd311fc39286e914c1191e323936da5ba15f29b4c3db19a505ce1a79369260e3b2c0b9536b89fe03f279ec3a91e794da61148172a6cf099c9add35b03454d9627584ef086d4d6e2e882b2a68b0f6c21b52ff8a0610da8a0c1b922813bee38b87ce99a70e64606c53308592fd697f8f2282e7))))) (q (q (q (ReplayFast.packedGroup 6 0x43ec3b78fbf903e1eec13c81e89afb074c188881f0f7609d49894d699ad235b465286371af935a66b4863325cd35a66b48ca09ccb0c747324fbba1f237226b9c31d0605227e2108ff48f0b168c33044e58046007c06b44e38dbe35ca087c10f164106fe275904282270c9c9ca410f8226089c087411382262c8208bc3071c4d044e089810f01b208ec0a2411396422d3c0998fbb170a06fc44f810716c60c1c1a4884521e62dd45dd825d05761c5c15484e52439001e08b8007022506fe5a781330662043c7dd810716c62e145dd83071c4e211411f90f3177206fc3c2870f09c60ad405a817f1f7d3f1e379904a9f773eec5a74fbf860e0d244228823037e083a7ddc10f047e04cc1988107170a13145b18307069221148798bb9262e2ec278dc421240d397626b88d69b4714746d14e27864e3846164834699b3194c3bd410f81b2336408781449b2b43dc87988cb24be02d46ca4de186c60d9c1fa91a08faf147c3eb4ddd8e1e19b488c4d958cda0892087cecb021d33de39586ce99b3043c1178b208c5b1894933410f9672043c06c862d02891f5e32c86f10ef51b3e28f87810efe192432c92188c5b3c6c0878b07169e2ee40e9832f0c590a8e0ca82b4842717142be410f967204cc1518b4f170a0c8c0e9810716c60c34109810f16ea097415d86cf108a20ec66c8323265a189406c8dbd015e147c1ed845b0816397402280831bc2037c6ca410f8646041c5b18b210426043c1648bbb0fae3366045917d105b147c3298e4a8faf182419e81d3020e2d8c1869207016a20b407187d70fb2208c40f820b03ce05fc0ab81ce905b036421c84d7172610fc5cf811d8a3e194c1ed8fca821f0cf414c832303a6041c5b1830d024a3c4c42288471046481c05a8211041620b433a811d1c22016c087919511612f8617382b291d71bcc3bd42a3820e0a8c5b148c7a1e63ae2151c133061a2d3c5c281bf03a60cc41a4884510460a8c1088b75016a46aa44fc331065a32c2410d0f919ad205e0c8911884272ef41098b21102e09241198b07170a0c9459c8b4f054243dc9bd481784262c8406c8145045e1c92109cbbd02662c84083881716c62e141098bbb05920d2c422884721e643ec41092d8905b074c191820b0f7605fc12d8e8e90432e1419390d31bb9084e5c28b39020e2d8c41082bb16ea2e140838b63061e227c9bd882f173e43cc411884721f63ee45d4882d064e0cf40e98213240e2ec405a852b0416488c90e4821970a041c5b1834b064e336442390fb1f722ea44108b751e0e12e45d8482196722e141938cd9104208cc5a74821820e2d8c1a5884721f63ee45d4889f173e0c9c29b8213176214ac90e87890e1e19b494080b5266e49ba40bc1331a162ce45c28bb90c6a205c5dd82c90db60d2c8848ff2902f2c840998821102d20b67658b4e902f342c5c28b7505760c3c6e48817108d20865dc8b391a160c3c5c28635105e4dec42390f321f61dcc26d921d1d721c3c67b8b4e8d9f0c8478941c38266070a0e8c0430b3a05ea0e1cbbd1f7e389c367833504522c1c685830f17722ce431a882d02b214bc1998bbb104207ac0f481d10386232c3fa8817a1f62f820e1c0b501b60374463866d044a05fc5f088eb102e070c2f38fba904320844768be19f722f827dfc2371c4d3eee26b8b929f0b14ac3c54213823e3e12107c21305ba083a713c1331c4d3e169c992ac9f0320b45dc4e278e4a2ef41218133020e2d8c5a7897d12f22ce49848b07065e046c0e98159061e0a843fa87f9103e1eec41281e703d2098412f8e270416023c046863b0c5619d40c186509eff06dc7dd470b96c60b2c5dd46cf96421c2c06c81451d962ef436781070e161f341828b63169e2dd45c283290686211442390f321f63ee45d48f071bbb12ec5d8470b86a61b3e590870b01b2051476586ce99b323fc87987bf26f64c6c6494cd786564aba367cbbd0e161b3c5ba81070f9a342c1878b4f06522e141a3884721f63ee43ce8be189a22ea2385c3570d9f2c8436780d9028a3b2c5f046cf977a1b3c385813316ea342c58390911a421b6c5d88ccf898a2eea5f0cb75169e06045f081070f9a418c3e681a1033e171c2b0801102f640cc7978c0f837642225f6c04724592f865de8b7517c21b3c385813301b2094c68590910db62fb40c0932b181e418a5f6c6db0dc6333a5f0cb751bba04cc66b8bed04861b6c3718ccf0302418c889926d034249945f04ccf999e134466c4c0f981e4dfc0d04bed8266041c654818117da02ec9954ddd8d9e424466bc107057a04cc6548bed0486335a367cb2116ea041c3678ed11a160af459c81592065342e0838b628e172dd40838ddc8d9f036436781451d961c2a402c5990e091c2e59081070d9e1c2c08387cd169e4b4c5ba470b834215b42b0870b09a21c123e6c7cd19ca0b1c68547cd857a0b0467646cf845204cc3678b2103a2090c4029357169e0cc40c08b07023602ec66b820b061e09743e646cf869e090c3674cd7820e4d5467f46cf99ae4d4c9ab8b4f0d9e0604932934a8d9f041c9ab8b4f03021b3c0cf8f7f01763efc6eec2bd16c51b3e9ab8107003a1b3c6ee911324da06845f0d1310b8e2f8266bc10701b248dc00980150022035c3678cd69bbb06047bf80bb1bb93dfe5f682bd20c53da69a4830299af067c66b9352900b) (ReplayFast.packedGroup 6 0x5c49a6930b205a4daa1bec37d048605b21bec16d06320df429c879d0caa2a441ed845b0a3e4dd49d284110dfa43f6022838a987b149c2a04a918a7205140b6822d047e1b0435e85390f3a195439c8319016a14dc068812b25664d34965828d26ce48ac71c8267011630f45484cc78a1a142c6994c919a6243c46824bfd8a1a142c663416d82da0df43cb86b70d7a1b048a980b50a6e035406680d12566093c26287590ebe0a4c14b81c7205a0ad414890fd060a2ff499293b097fb150c44c87bf111a43cc5fe93b50a8622643df93b925112ff64178bfd1e0e324252ac50f0a1629529d7c30b105d4eb626283a2a753168c33450fda1fa073c0418a95081d46b602991ac82db14e49d4816d023a4eb20b6d3af0f2a0c6c3b3837d27524b0429c80af028a14dc36092b302da051408f812b222a4c2c26c93bb89024cda9dcc09316922dfc9dbc32327054ed653a8a6d27670c2441753b194f210ec53b53afa75214e49d6c2490f39047622d811ca6cf4d9c9324adf8a1a142c56f53a9a7521e5412780d522a54eae199929aa75314e41ab879ca64b11242218b8ca58344341c285a5052534fe2cc859d051d327e28f93a51f8a1042212c59b07150df61be823f09ae1092305c50f0a1634fa212c46106fa182c21284c30a7209243ce831b07a6305405a92c106f64c949658267193d4b0604192c0a74f04a487c9382a7430c2459e442589ae10929c6c32725bd4c868938770884b0e64212837d0d6e092423083c10a721e749d280b526424b2c64fc5270a7e223444c90f30f7e4e3419690f11e0e2e249c18c9ea71b149c29f88990f7e2ff4193938316594c863ce831b04ce0a340e392cea59714342858b9a86fb135c1be51a5808e4b2a1bed1a504860df23e4c71716e510a658590f115f50df68d2831906fa11842148c150a721e7432a87830dfa1af41e9838d07b61f24216531b8a1a142c52351a586fa118429c91a4a5830c6c9d0878325821bf41c651a586ae1e740a2831b0a6e033406892e5256640b21bec42908c20df418c81710d7a4c841e9437d8a7210a423086bd07a60df4023931b06261e548d2531b828a03541274eed9dda3d241f78f32a5b7005c00c8c1b86364a3c3c14c1589d64c6a214c4d708511dde60a8c1b1a422f12214c6b707320e6c0318429084a0d9429c8776a0e30fbc58d4a91953a43c45484e978a4e3a5a3bbc357028a1e7439c811f02560354066831b222a093c9a6877725b640b40ee928f05291dde18d9115002a4e9c02481fb271a1ddc83853a786360114965820103ba4a3a989c75f052530f69898c6721e230f29c0d3a327014e9628f840aa74709a483852ab8aca4aaa9d0c64d0ca60e32838c2fb04d641c28d2d1a505254e7e0a78151039d4e76886829282db05b4024539b8712005c2be5395814600a29c9c50f164d30861978c20a7170c941a4537f8a1e14345d24ae58a1e143457240d78026004406b5321808a4c8497d4d2b888634aa9bdc50f0a162eba9afd3570e1a2bca973c5a107090b1616292e715e54d5e184830b167d07be29481ef024d409e5348f1581262c0277bc5250a7d38e671c90211e2a06bc0dd8ef6a04338e40de81b31ded3c5678881b5204138e678a8e39035606dc77b4f15a05e409c0d88f14a69b047c18c911503e205c49a652cb863201149655353874615b4241533784d203f2998c50f24754b6e88a92db06054cbe884834aa65b49b424f532b8ada1584381531b89de10b296fc30b25be48ea98ac5e90e9d4c4e2219288a61339f41859110a5f314a41928e60a5cf0b341608bf697fb2b1c64592e71a0d2f26197929a858b2f245fe82c517e53306224844319814b9e2218093251141461949050a5b322643df834a840b0c9409490f704091fce29483250fe54b4e27e84368d970a4436592c9a6c64be295dc8430a8535062928fa89a6b350464892311a69488e29284a2a2a30f6c052845d22a13ece21e8fb291370c9c44d90d291d71474475478b8a5e43cc411878b24460832931c67124c54abe0e9820ca55b45b49249191081d18b6279862d009949be1cf84b2a45b11742fa52199d72446c92b51a1827a043c53f517da2361dca82fc25d1fe51c160cc82b489c7169c38241c38386138c68141c38db6070a685c4e51a1615f27e4c57d003205f27dac0db1f291f363e68c43186a0aec6274f81a65e3f327bfd08504fa3fb2368d10f0da2141a71cd05f035a3caa685cd8d004a035a37bc6f7037a3dfa67ecfb51f9206ec37b4cf784e20c0a32dc65b0de21df2400c11b160d1c9688488e68e1743fc10742bd8df20a42087c10f01b2051476591a1262a043e087822902661c92150c0bb1001096619882a0821f043c8d080d906820962087c10f1a15070e36c8cfc821f070c5c291a11672043c0838159057a0c5c90f870b20650af60878bbb1f022ef20e1cb8516724684087810702b2070c18b921f19ee40cc15e8b7499ef043c0ac8107062e487c71c876701b20cd41299115243245f44bf8cf6a43f3b44924877ca4330c5c19a87671c723ddc88a80af07ea33da0e1c1c3021d33de18b8cf70d9e066c15a51c9862e368a8d0c1a9021d0aa60ea808d03d9098e8798263055146561838348a2ab0c2c3b950438b9e45527f9c1d3061a1eea7e5c0b5086105ce29981732381377605a8ddc8edf)) (q (ReplayFast.packedGroup 6 0xd543754fa1a0964d7c53646fb8a1629ec25d86fa993f0c5c3ca93188df74dac2858a7b23922a0c53e87150df64c4c26d845b1502327c75c8f592759327e1aa84268df7142c53d936b2626142437d8a6d2096197c24a91f68df7142c53d931326d64aec53a92db06aa136c9b786250ca62a0464f86fb0ece18943298a81193e11e453e81e3062e2a0c7fb871514de08bc5358fa10bca1bfc86691cf0e69327e0268a6b045e3fdc53746fba5b62a0c989936b26de194c2858a7b0ece11e453e86fb091e21448f084070b8214dc64f46fb94fa4b6c541931326d6078c9b786530a1629ec28492bb14ea0c5c37d85f5264e457430788d50b82155464fc4310e2a327a9b7d36b257629d418b850b14f64c4c28491f7092a1e0a95dd313276a4b6c54183550a1629ec9b5936f14da412c37f8a71060e0b2495d8344a76b0c8c19293ad94de3b2c534536f86aa4d7e95d9382a5b74dac989850b14f61bcc8258a6d239229d41848355064e0d2495dd2bb109947263c891c8a2bb142c2678a7a9f4329c45368a6b1c4f4ab4700c15900d11bae2a183f71c4d109e2a5854286ab109c1aa84390a1629ec481890726d64c4c28484cf14ee111c540865323ee0dfc7008a690dd63e842998a7d0e2a2a0c7d3c78d11d53e861ed915d0859380629b915d0aa91bae48189070f9e3d6405a88ff08621efc8f686eb26ea412c18b93b4884f142c53d936b2626109c3298a81088e133c53b4c9f816a1f3c534442786aa10e42858a7b26d64c4c28483db23ee0de453b8447150219f421684310aaa14cc05a8c9f14d229f473287cf0f1a1c5454143558872142c53d936b2626109c70085c507360e7c53b8a7d088e2a0432986c326be1bbc1aa878d060a29c453a92db1505380621384390a1629ec481890726d64c4c28484cf14ee111c54086531c9647dc1bf8e0120961bac3234e0187b6327c9938cfc884f4c4c1ed84390a1629ec9b58903120e14242e5842722ba2a042238a7706f23e9c8fb86590c9215f47d0847b1c0145761ed87670ca619e48fb8fa106fe4dd48f682e705d61b448ae535f8ca61bbc5389319106e1e54972ca8314ea4b8e18392db8592226a941c64907b91bee32c86fb0f05483619990d2a34b0c1c7084cfda34a10c237bc6f719f9411e1988e969c0312641e08408894f14b425346b58d6a3802717c1bb1c5d196e18e865a9d53143c9714d35806201a2638c52f2505180e2fe860298a31c647544aeb8a1e2baa196c32d19551ebe29387af0a7d31368788b7a97f30c443b84bf38b9e21620b6c6ab02d928f61338291058b0b94159416d82da03b41624797a4622cba162c16d08ce06fc11c824b0862367c12286bd0d6e0b143c687970ebe1d6426884c526f628f494091f70a6e45b49e48e3922964d7c9e14a3d89a24dec26284311b3e04c429382b50a7e2234447889921ee43cc87d87bf17e64f6c51e4bf397e64d5c3864bf396d6335c69a4a3d97f23c1c5f94a1f947a287c69089a68eef135c9d642c582da119c29c93dd0f3a1adc1258239048a0b1428f80f31c950b16162877701da10c46cf84af05691dde16285390eee1e72612c151208d1dde377853901da10c40df8d9f279e1bb49b782fd8e620ad2162c5390f3a03b409881bf279e1bf421883650dde4b2c906831b0a724dbc63892e525b60f8417e91c10a4614fc446889921e61efc9f082c527be30943bb832f270631449a88c4ca7c322643df834b27854f7e9e18ea5059a2de287ec59b21f94f7609e816ca7b74d5c41753d9878213629b7c43126de0e7c26c416d86ae05b29ebc4f9085d4f5629493910a7d4f4e24a8290979302ec5e45391a72222329e1cb6b1706348457e539d91ae10c2069c0bb01a530966128d21183d05b629c816d02894db605d8b10a69b13e42818432a5a7053c0aa828c89eb13d496953278036004405452fb8ba615f2903c325270531c60aa8c70a34b47041d14c7185ee09ac9b6416d8d5605b49038c709e4f3c941d48f26a0fb41dc1d5907ca0d746941c346478afa07743234c7182da14dc940929518e20c6429c93270d6e1b0412184330f3a13bc81693cf09b21bf4376906b0fba4bea993c16d0a6e4a04638853908c24dbc21984ef0a060f841f18133063214dc08f879d0caa4f0c96d80ab25f531c629c8c71264e134434f934ca64f4c9c2688c70a64f04cc0b6853725024c9c63885390f3a1bbc37f851d0d6a10cc27e939d09314f462b083a2a64f31c40b68539099a04cc23085370f3a1bbc37f851d0d3e10cc21884fd07821262638c16d0a724c9c90381330f3a1dd4638532782da481c0b6853706ae1aac360843307c2140c27792950d7a047c29c879d06364f3c37e86ed27a24c9c835936f09b14f4608f939f222a0cfc12753cf86361e0a7eccfd911f93a4e7498540a79b0c8c6a053cb8a4e4872903c75f18e331c490353c985de0b9414753c7a35644c29e2c527064e0c247ce53c386364c9c3c153c18a4e0c9c7ce53bfa5b2150a0b6c6ab02d94ef619387b2a7730d949d8536780c24d9a9d8c4f90a0610b29b5c50f150905b60b684d10a724dac0b652fb829e054c97d536b8d6e0d5c377879ca69b1bbc099879ca627143453c502d8caa1bba548ca9503ee103a1bec91b087624620b6c37d0f2e14e40a2812b06fa05b436093130a6e4acc06880cd029e) (ReplayFast.packedGroup 6 0xfe47078e4d053e160434588d91a4e0e941db8e4109a22a521fcc2d110ce19b43a185af0e521c3c0d4805122de204c88182b7115237cc450827307f2154c74143f990ce07340d493f50baa45ac0fb8dcf005a0fe403983b901b63aac20e8dec85a31d0c2d7872903521a2411f82d10be617b41dc83b70762160445288ad1cf61b0474648ad945245aa452ce451c82390c1df8e4c85a31d0c45488ad115e440c6ed82b722de383c027829f05a2154c139916b1c811c8e002872905f60bd415781a9114a08fc39188a79c9e1aac72b4723914e1d0c2d7805122de22d488183a5076e0ec445485ed0afe1c8c514c27311411c8e3b58769029e1c8c8b58fc90b963a12452c8a710ce28a42c08e1d114a3932514c7430b5e17b4454910311b20ee48b78a291c9d23663a188d9195b014441c48d99c1e0a7c69384d71a21229e3a185af0d12219c4538e4d1c1e393c2c08691009e28a42f888a9115e3ff415b88890aa62362514c3b7076223664438e42914f1a2443387430b5e014403e91031152229470f8e1d23861a441db83b1110e385a433c76b0ece219a452c05100fa440c4548813056e1d0c2d788a104e6229441c807907f2470c2bf802b02fa07e40fb8dce914b1d0c450827300a201f440982b70aa60e941dc83b10e46221c7428a95092a381446c8ed8910f172c9fa93f88e471c3c27c84ff096639dc54a8485092a1c8a394c1cd1b4a364c6c585b30e861ca444388711b56172c6ce84a1114d221e0d491b3220622a402d87430b6622d42f683a50b0a160c6cd8dad092a2a52438c76b0ece1a243458da910cf07e48ec4729835246cc88188a90b661dac3b4814f27ea366c2c29035231217b41d98d9d1b420d942be85a31b521a2c1c9c41b1b5500160e682fb05ea0abc0d48769000a0e4c0178db087271da41c98e53005f173c017439380a20b4c2e78ec51c46409440982b70aa63a241c983a5152a12544384553876e46d2169c05106ca1dac3b4814f27ea15f42bf85a705a6154c0178e231dbe1d146e245538ed2154a169c76905a6154e0178ec485a71da41db8e89005f12bc39d4005839a0bec17a82af03521da401793f5000a338c51493f10e764fcc24d88a7031b0ec41db8e76800b154c3b48729000a36946c98db11b360a6c39985850e7a0632002c729000a0b4a394c7691c32388c70b8e1527e61cec399849b0e7a0e548de9188800b0a6c0028887204a3a52002c7691022204c3f682b7000a01e424d80330e763a22169c7691c92390c7298e410e661614019873d114900be2a981cd05f60bd415781a90b560b4c7248d931c86394c1d8802f0f860adc7fe88af072a474c24d8e510eaa1cd2017c3b100f200bc6fa42d38aa607340d482d30b923b146d88e231d3e0ec48128813056e0e4e03c802f1c110b4e2d58553039a0bec17a82af03521754169829b1b16386470b83b107261cd48208cac8727385c1d885610b561da43b3849b0e520e544308867225622bc8e98e210e0612542428e150b0a477a169c5ab039a06a4458881310ce0b4c24d8e9d1c2e0e4c6fd4e9d83520e5445383b11c320e4c6ff48a78352362c1c98d8885a706a42d588b1220622a44088ddb0ac207343b587670e6a1cf49fb82d30406089c1198663114e41246d28dab1b5237ce2c0868b0bd9229e2d581a9114e36948e18da8914f15842d588a71be60b42169c7350e7a06a42d588b1220622a440982b71022376c3f68561039a32b41698689047e3a748248da523120eb42f68d9b1b42160402392a71b5141260d483b105a24fc4139916a9d3b06a42f98da505a201e46f9c273005605f2656cd8b1c320ec48e98e250ea23882169c2d3074a4122169c7350e7a1d9c6568df31b563afc1d8800505a649c468a4df38e6a19c46f98d10995b1cd46568df38eb23b241d88db49a3f3a341d58db499c736c474f83ab1d1128a66c98e4307563902510ca210e2a28a2445ce3f1c26396c4458e6c91a31da42e1875b0e6521c670488d91dbd1c8e9f987231c1e390c6fa8e51053e12841408ce28e471d0c14e87231c4237cc70b858305021b1c46891728e471d0c812881110e21c8c2508e9d11b237ea391c29d0ece0e4c68f8ce30e461b5c70353fb9ce61d0c77353f9883639ea9fbc7591d454fd63b58769029e0d8c2d4857ca7e716c42d98e42a7e33a5473f83ab1b494fbe2c285831d0d4fb6220863315d546262c283a923114fae2d985f09b9b16cc6e651e1864e143c8f053e98a163af29f3c6710f654f9619285291f394f8e188863515d54f861618dc8a28b0f6c8a253df85f20bcc157534ba69606c40d58f18a7bb1acc7fa53db83ee4b528b3c5bf22cd49c6193852b24e24eba9e7c2e505ce4f0e46b82aea76b14a42a0854b1eb14eb69d68adb08762b829d6c449088635329b7c5271d252b66223844d15b14dae03490d704fe4212989d08d20a606ac83652db81ee03cc20752bb862e1df28bac3070c6a45d28f0c30b1d7a3a5c447889921f61efc91d8741068d236e46d923aa2b30c2c31a915927053e8637a93ce8df71a5c375c7bd11250d56989936b0a1629ec1aa86fb14ea0c9c3758a830de63e828aec6531f4d1bae37d8a750a1629ec9b58767262614e439e86eb0ca6197c3d08a6d0c9e4ae41848a710592226c23c8a7c8dd71bec53a850b14f64dac3778a71060e))) (q (q (ReplayFast.packedGroup 6 0x36a237cc0ef1d921b963b386408d771d7c2ed416b8e1e05ac9fd46b185f60a42352c4e31d7519062a685dd86ae1e7a2edc7671bd503be1e880ee85a306c48b740ef81de1afc2ed854f08e103be07784f9071e00142ce85dd25fd07462fd857c80170e9416881d1221a002c320855b1a3d190632083af075639ea320cda1074e366a005c3a503a2443400582d11b3a39dc1da8e910bc33a8c2adc54d0ab517762e086a48bb716a4002850309e2138c9ed841283a30b4400583a503a22a542d4854f114a156e3b3855a8b53001428184f1081a07fc205455b8ec61aec3cc41d185a20e9400282ed05f616a430b855b03a24f4c1688005074a16a430b855b03fe002c28184f108161aec452455b800a140c278855b22da103435884128b530b4400284f109fe16a45f6919c8b530bb417d82bc8ab7140c27886570d7e1042168c55b00160e9400282ed05f60b449f8455b80160e94002818d17da2a542ad818d831a36741d48d9a8abb455c6d083b11d21062e73f83a71d4d002e00585a9187e062c73f83a50ab916a60c583a5077216441df81bd036a39640a785a9145238fa2c8c4350abb2a540028bed0ab70bb417d93d2886b1cf43b484350fa63a2221ac7431cb10efe00282ed05f60efc168c2d117d90efe0028e7b077e3a1c2ad8e412252235c14c841b093612bc7428e890b5a10d436392108ab716cc20d8e85086a22a4881910519c510d66f983f989c63a0a1dfc365071e00143b58503060213e417a84f105f6053c2d38a2920860fe41588e591c820a74623875f1d19063e9f78e830d6a3a320a4c29d188d002e0c58c3f074a00146d28d9b22da2fb48868a95001617842c085830bb617746d48dad0cae1be463d400b8316366c9fa85cb1b5613e41b2814f09e21dac28183010b52410c6d883a5152a121488683e5000a2fb4139916d03c630fc6d281490ab615740058da10d1e12546d6873f0dca233c45b8641077d002e0a4818b1b364fd42e58dab09f20d940a784f10ed6140c18085a9208636c45148d93074a16ac61f8da5031e22cc21a8871220622ac6c5800b11621c5c2f64149829e062c6cd85a91452364c9fa85cb1b5613e41b284f10ed6140c18090431b6230fc6d28149074a2a5424293f50b5600145f68273092a36b439f86c70dca23343d3861b077f16446d4418fa7ea172c6d5910d07ca00148b681e3187e36941df8da910e2217a0c5c14f0ed21dac1b2818f0afa172c2d58a2911420ecc1db8da11b2636ac20e8d870412015c43884e31b52186c33b88c1102a062c6c5c1b31b3134c63608db4831f22841d983b7074a3684006c5a70b4616141ad82f505f61074006804b00ca362c6c98da91b5a361c2d9841b1b56186c104818f1b62157e157802e831f052436382a70abe20540c7400d8ac20e8c24d841b083a169c2d1858506b636a46d68d871b5612bc6c58db100aa1cfc363800d053e3662450cc3f1142369261fc14f0b3a084a450c3b500663a9c1d288119cc600143b482f50ece0bec70c804f1b4e392415781b1053600bc762916f10260adc039881111421cf43a087151d8231042d384bb0e0522860d88767000a312462388a109a209cc61f92370dc63b02017c769005d00160e380049a231aa47514ce9809e154a671c41d1bc5337e01991fc94531dac3b4836525f523a63b485d10e611f4e2e787d291b316141db91de916b44849f548678d42219a456c7591d910afe66f8d0519d20afc69848a59a3e3a8a109c76b0ed20d94109488b808607dc394c0eb22ed138e35c886687f31dac281830109f213c47448e7706ca410a167c743236245ba0bec02d01c201da0b5c7670e7a37aa02fc76b0d0e080c474400583520bd417d82af039a00146cc8e3f1cc601442d9816b1cda0b3c02f8e5907f216143b491850be21a2439e886711e605f473343f9915e0adc2a9405f9b32073473182cf00a21dac281830109f213c40a783630b52410c72d904127ea172473484f9029e0d8c278876b0a060c042d490431cb6011c6cc81cd1cc60b3c2d981a90ed21d9c02f8e6b07f2059c0fc84e31cce1cf48e1405f8b66160c02f85ef1cbe1a2c9538e6687f345ac176876705f61d5424a86ca859f0edc1d88e591cb6173c9fa416b800a366471f80511c26073473181a905da0bec8d98813056e05ac16783a5076e39648b582d1a7a62a52167d1b91bed05ae0e680051cc638fc0d48e132366440c45485b31b3207e40b58e670772476a0b5c1cd000a398c71f81a91c2646cc88188a9101a44ac2d98d9903f207dc7338dbf02d6396416783a507622a5472d8495110e39ac734873f1be50b3e2c08e3f1c2646cc88188a90e1e16cc44585ef110e05f63458e6882d700b42c0929e80f30fbc1ba4005839a06a43b58769029e0014387872905a23924028916f101a204c15b88a51cfe0d6c019807900e64fc41da83651d4e0b3c139881102fa05ac1fc857c82fb16f40a4927702fa3b042bf85a30d8e3aec8f7861b08363afa408c0431b96036c20e8de8859f45bc4088ddb053a1d9c45082cf0e7a0d0476486c10f3522960d481cd1c9245bc40982b70e1e1da43b385a927ea0fe48b5827311421cf43a08ec10e47125438143f9839a392402881a903ee372c016807301b603846f48ea7083a10842ea42d1800a1ca417d82f5055e1d0c39182d110ce) (ReplayFast.packedGroup 6 0xac2ce8e7b0b5200f41f692291b8103be1c78e8d0d464ec203cc07913b6074463d40798c0e17e44ee857c807b1cf43b587690ece2744430857d097a163c746402b800216a41ae800b000a1dac3b48767029e00ac01e80ef0b1607fc2ce807907d2314c63489d1139e0dd42be88530b5617ec2e085c30bf2319c632868d0c4e3b6c38887a680f307fc2ce80ef0b1600ac01e80010b52002c002814f00f20f1c242837710ba1f2c9018da0878f1da43b387610e0501e63b5876909e21d9c27f84991d5e01e4243854d18de274c319857d0bf231aa0ffc0ef005600f400085a900160014278876709fe07fc2d38499078e16c42648eaf090e31bc62f8633232d13268fe91210b750f1e7538ec107d2121c62f41ff81de162c015803d000216a41ae800b000a1dac3b48767029e0f1c0ff8ea707d231a44e889cf06ea3194313857d10a61a342d591031d7e1e9c8b285c91c923b1438e917283ff0f1c07780010b5200140ff83e90d2231920ffc5b101de162c015803d000216a41ae800b000a1dac3b48767029e48a40ff8dc70d160fbc01c8ead18d227444e788532256189c2be88ab0f4e17248c487111d650f1e077802b007a000400580050d120f1c91481fe878f03bc00085a9071e002c0028ea707d20f4c62941ff8b1616c42f788ab225647f401c8dc681df00ac00085a900161dac3b4876701de3aac2d186610d120f1c75385b1232e12142438eaf0e061d7c75b40ef805600042d4800b000a1324266868f0d5a16dc2438c5513a607fc0778eba83ff00143b587690ece053c0ff85a31b9615f42fc86608d5b00141f58b1a8d1f00042d484c9099a00ac00285b10d5a0fac8cc8c5f0d1e121c76c88671d9d1ab60158001099213342eb838f001600142db848707a63152266c7690ece169c381873d0ebe1d8476490051dae00140ff8dd6899300ac00085a9071e002c002876b0a061da427c84f109fe053c24c85a70d5a22b445084c918a6133463344c989f2140c1c7842d029e13e43b485030ed60014005838f0b4e22b4450842f04461ad426684c9115d1ad600282f505f61ad4639870f0e420ac462348af939a315c8f6919a915b12dc25a89cd18a6315c2be844118b219f421648a18b4e0e3c002876b0a061da427c82f505f61ad4387871513ae1c5c62082b122ca10b2430c71518c11ad62d3876b0ece1ad4372c1f90cd11ad675d8aed00051ab6242876b0ece16c48cb86890cc23b5c3af83570f3516ee2d88691230916de0028ecf03fe37422c7c5f90f31153663489d118be15f436c85fb18cd01e63b38c5518ba1b6462d87631d6d00e601c8078878f1abc75b418f8cc21a749d840ef8b3a00149148dce80eb0e3c9d8402b805600046fe818f0b52002c00284f109fe12642d380ef00ea37fa0c7c00507d20fac70181ff1b7103be3b08c5318ce12dc6308aed0e2a382203ac76b0ece16c403a8db923321a2434886611c0501d60029228805700042d48dfd00561da43b380750e061d7c7064075800237f41c7800b000a1dac3b482ed0ece0bec0a78e07052216ec0bd8019008615f46c483d31b7248f42e08e048057001417684f10ece0bec27f85a30b4e4d8c7018e0709320fa462f8c690dc630c2000c0750002002c01580ef1b6a39cc2d891d311523ff41e38e8c81df00ac07790ea805701d4015854d0b1e1cf43ac8e89031e46b46d8458f8ece1b043cc418f9cda06f46d84075805603bc76288ad005603bc7628e7f00021da417a82fb031e15842d187310e663aec24d8e19055e369403a8ebf072b1ab41fc4075806601742c7800b0b6e0e54430886922561f2c1ba807507ca0fbc06c8dcb03ee02ba0c7c02b01de3b140008e631cfe1b54002876b0ed20bb427882fb09fe053c14884991bfe05ec1408487003230cc2be8da50ba206c47244001805603bc0008e631d823b140c786b51c9206c46d246b58ece169c3b488a08be31b0435d418f800203bc76085a7031e3aec0028e7f0a0613c49148dcb082641c20c7c6b51d91000600085850b02063a000c5f1115622a4457912b1ffa0adc0008e871b5a0f1e2d883c680033ff4015800b119a00046fc8d9b00a646e2000c5a700161da43b386e50e0612141bb8001238d1b963af87551dcd17c62d8800b0ed21d9c37285a7119a17bc2f886890e7a176c38184851d1a383401e837710ba1f2c6da80530aa523362d385b10056002c3b48767114a39b472c8df70eaa00f4381848506ee214c7fe88cd11d2384c24d805d0729233671f81b51b3122960de81b31b26169c3b487671b6222863aa8703097623a2372c00b1cd61b940de8dac8dcb17bc2f886890e7a176c77145bb98ba31543718c2e805716ec01586c101de3b222ddc6e5005616ec45081bd1a6122863608e728b77002c2dd8689230a22a47fe86c1078e36d2372ce8d0d8200ae372802a9113135c2ed48719c921c3c17a82fb1cc60ac40d8829d18890fe63b5821b26f105ae2c2858107f100ae0b580ef1d923b7474684e31dae1614005876b005615843438421043637c472b8059107239ca015c00b000a00ac9148dd707de23d4438885280570014015803902f21be60fb8dd682d71be4372816b0d16138c76b416b81de1be43728005111205ac8758c7a91131cf437c86e50b76002c74685850bd622a4438cffd111238923e9ce67037a)) (q (ReplayFast.packedGroup 6 0xc21c85a903fe000461f8003087216a40b5800d0066000c401885d0f960b4c0158059001900ae0068003087216a40de80751ccd000600184390b52000401580751d3100ae0008e7700563a540018439001a0f4c2d4800b000a0fa462981bd1cb500ae00680011cee00cc00184390b52002c002814f0b3a00ac74c858b07d20dd442b88b706b6078c1c98e9b03a21a2480887631d450e4e346885e86b7000473b800300563a641f4800d0066002c2c5837510a6440c2ce80050ed61da40a791fb003215f42e185c71d3e390c1688e5a83a31dac3b485c10afa29343518ea28057000461f8003087216a40e886af1d4500360068001005500360008d9d000610e42d4800d00ea36a2169c003087211420ffc0751d0505ae03a8eba81df238c01cc2192699003600683650006002c002876b0ed2053c6d28dab1b36172c2be85a71b5a00e407791e7115644ac1c88d8881df36942d98d9300f3019447140398e8a3662006c003001600143468da51b3616b40068d832332404c42b886f0072361c6c58d930432367a01cc68d00f10036001866d087216a4445934c80070004001800d1b4a00ae61f8d9c801b000c0158001001a3a5400085e0801b000c61f8e7f005630fc01983c51021000e000800d000639dc4438e8480070034015800300020e4c6ce4003801a00ac00080391d36000c0008e5b037a3a6c6888ea3001600144448c58800700cc00185810002002c3b58689072a390c9f980511cb620e474f85c924aa1a1a02fc1b500a2373201cc00d0056000c2c0841b078a175c005800505ea0bec73481bd0072369c1578e1f1c9e30ec14f82d28073174c2e78e4f195a3b6a006c02b01de16b4001868b0b02002c0028767001a05ac89583c500be06f462e8c590d8207fc019803911ea18fc37c8c1683ff16441df405f80061604005800505da0bec72c803900be36fa0b5c5ad0d16186c2c0800b000a22ac45c85ef1bca06f40b58e3e801b000c2c0800b1b32003445585ef0bd61d143a188a51b5900366cd80030b02002c002912b0072360c006922882d747ac6cf40ef8006000473b8d9d0b5a1a2c2c0800b000a0bb417d8e5b037a4614455912b0072370c02fc1f703124642006c3c50019000e000800309c63a62001cc3f0d4a106c005800505ea0bec271816b1d063b341ad805f078a03bc76781ff000612bc9e1802e83ff272c2d687e70d8e22a43d38ed70cde1b0462c40ef89c617c476b405f89c61f4a02ccce91c3900ae2d4802b00ea3aaa015c02b1cf600047488c3f1d4e1614005805f1d5e01640778ead03fe3642077ce5f00023a4461f8ea700be3abc02c802b1cf61614005876b0b9603bc1e386890d0e07dc10d8dc71c8a22d401c43c780023a4461f8ea71cbe03bc02f8eaf00b239ec00585f3115644ac1c88dfc83ff22ac895803903ee371a02fc0011d2230fc75383651cf61dac2818769060213e4278814f0b4e28a4821857d0b56172c756868b1d6639142c28e5f03660b3c6d0402b9cf600047488c3f1d4e16142d4800b000a1d9c0a7802b1b8e0f1c75583ef007244ac455805f1d5e169c0ff8a2918d2306472286351bca368202fce7b0b0a00e489588ab07de0d6c02c8e5f1b223ab42e583f901de017a1fcc76701de31a21e3c76b0ece4ea202fc7691d6e017c75984af0eb21cc202fc7e70d8e16bc454805f183226f431487a680bf18ac31f89cf0f4d01663a28e5e80570014021817923220bb417d936280030004015805900be3a9c0ffce5f01df06f46d0405f80020e3c9d8805900020e3c02f86a31d6d017e3b585c10a0613e41e3405980020e3c3b5850309f207fc02c85c10d4e0f1a02cc1ff00b203bc1f4802b000216a41c780050a0613e403a805f097a3aea077c1ff00b200042d484010992074475d858b00160fe472480ef111613346e544c9880200042d4838f001613241e98d4c899307fc20083f9000216a40e8802b0d2212f672681b51b51100625e81ff005600042d4838f000a140c27c805f099210042a6888b1b7606d46c1454d9bbe06d46c34401871e140c27c840089930e3c28184f91b96010c0fb8729085d12f634481ff00b200041c7800b000a140c27c84bd0d56017c2648ebb1c92162c266c7e90071132627c8503000a0e3c00081ff00be016400590130992214c7fe873d00161da472b916709363f849fd44c98b6216146db44bd800211462d4807483a31dac3b38784831f0cc42878e9680b300042d4838f0ed61d9c02c8e7f0b3a07440c78e8283a3016473f80011cf60e3c3b5850309f20744344868d1d0a17041e3c687043f087c21741d183a207fe1c780012761074602c8e7f0b3a000473d85a90ed61da40a785c10afa07446e083ed0d4e29320e8c00500b24f6c73f40ef871e140c9eb407987da037422840758ed61d9c2d186e480b300ac72c81bd1b3500f602c91c68057000401585a90ed61d9c01e8e830b46198403a869f1d1900f6000802b1cf616a400580050ece00f462e8c530c7e0fb460b81f71b8100f601e8001071e0f4a02fc223085d00f601580010b52002c002876b0ed21d9c0a7859d00be03bc01e8e890b8615f44f089d10c66276a02fc38f0ed61da44e6857d0b824ec201ec59d000200ac73d800b000a1dac3b4814f01de00f403c868d1d0a17041fc805f1c8100f60a780050002) (q (ReplayFast.packedGroup 6 0x1eee0c587bb0d0219b4286843b17be1eba3ddc5bb031619b434087d313561eec4ce47d38b7619b419987af0f97143428588108d5319b4354818b0b76246c34089110f770cc428687ae8d53110c2dd896686fb0df4221844914711a8e099892e8b77062c35185b70d5216ea351c18b0d4619b44ca850f0f660c9c1988957046e2502280cf3b0a023d12351c36706c610e4351840b0a12062c3368681097a250239fd17d24bd1a8e21c818b0b6e189432b818b0cda265449d85270a1e0c4434087731282239419890e88d231a4435190e10e824222351c73f0e8a424a348d09121da1d0c86f450187523d5a1c8c9870c6e259a1bbc37714ce27ec31b8a4e843f0c8c1a4418b930e15bc2ba8687083e0d941b3821f031615bc2ba8687083e1eec336839112fd132637d8542872311342a1888d21e6497c497418b899215bc2ba8687083e1eec336836506ce062c1c880cb085e14c44bf84d10d3e1f2a1c8c66d0aea15bc343841f0992062c3dd890b0a5e13544bf839111fa210c26b84d10d22376448e418b8f7615bc2b3836506c61a8c485892524be14bc47c88fd1102210c3e9897f0a62145c25f84cb09a6247c48e860f12321c5423a85010bc6128c0c5910e8fa7150c29f86910a16133c48e46a38f760d941b380cb085e14c44bf892f0666497c3d788fd0d3e210c26786a30a8513262b785750d0e107c1b283670992087e298821e8be71c5c51044c9899225fc2f9856f0aea1a1c20f87bb0cda1f2e9ea892e899315bc2ba8687083e19b43f485230a6213244bf87bb0fa5133693e927a899313341d285750ade1fa4298897f09d6107c343856710a61e44307813d099217ea266c5750ade1fa4298897f0a4613ac343841f0f7619b4266813d0fcd13364bf88390f4225fc2f884d7099a1f2a41cc85310711f4e2f887d290a715d42b392670452199241cc7d30a1a142c51c8811899e291a3e9c53f111a43cc3d7925f0fa5200e18d92248fd315bc2ba8687083e0d941b3821e8fcf13244bf87290289107e2a7841f12fe10e4336836506ce150c44690f30a4e31c43c4831f1e3624ba394c1330e5106360c693f08fa70c9c4d247cba77a28ba3ddc36506ce14dc06a842e8f0b147c33147298be21ecc199892e89931324491844314991c761b283690965132622084c88df30c2c92b46e586163ea235ac2bb060e3eec66b46b192764f8c4ca46af83c233da356c50f0d4b0c2c38646a3888e257a34fc50b12dd1a4634889230892290a348c44d088e2462347d3ad08822b62345c95f0bf70d941b185fb213e0ea4313c3b11e6517ee1b28363212a074485a45f990ea224a2ddc5bb1cca37822f9c50f0a1a293a2f8c50d12cd0a8619782a08bdf1a1c21845eb863a19543be45e1863a3fba2ddc46d0b6f147c1c945a38b4641f479545af8f2a193a2d4d10910f1169e18991ce8b473c9c1d883b720e516461b183690dfe147424c458f8f42043a2c5c30b2345160618791111f71153685383ef1f29138e4b389950aea159c00c8363004a02c4334893b246218fc47790af1f32210c1f58542899b28e42208a428993113448d44bd86621eba14ac1ff098e257a142c285221e0d8c74583691c161264243896e850b0bec1768001052a000471d83631d1a0da47068499050911461938e96886b0d9c1b48ee11dc6141a200c94f1e0e25da1fcc88f21f63ee21e3c2c706950efe1608dc8872b110c2a0439386ce0d8c93a4391a4be242a1bcd11b1cf90dde1bb8a4d0c7e27e21bbc6330c6a27ca142c487050a28621bac923124e18d4487435b8a2e4a4a169c531256507fe0ff836506ce0da406485510a8e15241d38ea11d46141a0ffc3630aa2151c2a48e8d1d16443a0e8c3b71e7905ae133811986324772077c14b029a1eea064c54f0aa2151c2a48eb51d6e443a03cc36506ce14dc064842e80ef242c22189aa80eb15842b5866480bf013c01892a480b301fc06d885480731bfc8e7402b862218d42878772801b00345e885e317a500362f385e91825002e0058c771af6179c6a9400b801631d42f18c56801717942f48d50800b00fc1bb4003888635ba000c00b09ae00040058003000a2fb4281830105da13e42788767001a0de49c0400d80020464005c2ed00022a5424a80050d622fb2001c001098612ec54a4001800a000c21c80010016367c03280ee801700ac0008c3f001a000c00580391cfe3924019858b07d201441ba885d0f96016403b81b11cc501660008c3f001a000c21c85a901be03846f4888b1b9500e6015800d000610e42d4800b000a1dac3488581007239042d981b500a2379402f88a90406440c458805907da3704914888b0ac2378c8828e850d0e1aac74640598532000400184390b52002c0028c53005e10d47448c670e4213046304039800600ac348800d0016337c89588ab1bca00e40de8e3e8073002c006802b00061a4466f912b115637941f484390b52001463291850b5a229a015c001187e0d940068003087216a4005876b0ed2053c01582d31d063aec01983eb1b9e00e476685cb0afa169c76780591c9a06d4028888b1bda037c03b87c522560e44701405985a6000401c8ecd000a01e201cc2d30006000402c8e4d000a367c336843900710166169800300563a0c1f58dcf000230fc75d800d006610e42d4800b036a48bc4458dec8057) (ReplayFast.packedGroup 6 0x63626b818d111a06440c5897f0a4e134451d83758a1614fa0c6c4d707ea138c0c5897f21ee0dd41938527025202d40c884d11476142c29f88990f7e063448c82590ab6282411689ee87eb138c0c5897f21e64f2c38784c5064e100429387890322135c50f8a4309a219c451d8a090a1648d450b8393860e3ea21bac1910802135c4d34191880224bc0c5897f0ade064427183270a4e107c0c884d1031625fc293853f0a86142498d8a5508720e4a0c8c56f09a213142ba83750322261c27183270802062c4bf8543111a43cc2dd822b0ce225020c8c4e3031625fc268856f098a15d41ba8543111a43cc9e588990f7e0644390920713ed0dd60c5897f09c601e41b284390d3e148a0c8c4e3064e4e0c271818b12fe150c44690f327961c3c268856f0aea43dc1938527025202d403c836513ea27e44f4850b08624d941fa93e7056a11744fd89e303220dd44e089e7060e47922bac4e3064e062c4bf8401135a26dc285844727ce3af44ce88990f7e4e0c11589988adf062c20080190289156e9d984e28a4710c405a87f2883f223487b8129016a0632200c401083e132c4bf441f8802047c271841f131e47844ca87670a3a443c29a897725c616444a4441f89a210062718135083e0c9c4bf869f1d7a3a5c44688990e1e43cc3df8401067a467c8ca8948883f04d44bf869f09c60d941b4853509661c3c20f888d21e64f2a078c4e3064e03c2278c7152439138e00c895688d30c9c29384358a1e1b9220fc07906ca0d9c29f85430a4610e42164413889a150a1fac3250dc90dd62ba85671f42200c3c68664803304f400c890682871e44732401982660064114894106ea050a1e5c335233d0ea62938eb8872314cc38e437d889a0dde19893e6831b01e41b2818c86eb090c00c42e38a4e0e52169cfd91da508867e5929a831b119c21841798f2239e2064c533096501de38a93b4804b143c5fc402197ea06b40dd9068803301dc21c80c9031625fc1b38363027a063409983f500320084284850f0be2263c4978935132a327c89289870c4a1794026869b0666443c461853321e6434c4bb4021827a241c35180770872062c4bf85290a82223487b802104b2250411b89868043062c4bf8077087204f400c81330d1208841fa818d06ce0d8c293854111261ef449a898f127643143129125072100660c68025130e24d403b813d0266008401283f50032159c0c68179125e062c4bf91c90d3e10e4293854111261ef444690f70f22241c1b38363119602d426b84711f024494312869b004f06f40dc8f18804b00843c88317026604f403b82370ade15d42bc85671a1601e41b293650d7244b2010c18b0032159c0c6817900ee10e40138021004a0b4c11b86bf184a38e449a42d392fe261c29386b0844324bc4c385290d610636124813d045e01dc21c818b12fe04cc110818d12160cbc48842218442063448893e712450a5608d833305c508861aa818d9282050e4c39355125d03c60a18e9680ef04f403c836300ee0d941fa88e0815b032c2184077831625fc03b80ad027a0df2056c0770ade159c1b2836301e2063411090b721420a54309824d015a0eac7a4429586c603c411090a106ca42dc03b8f49048e0eac0564221831a15d41e5418d80ee1a2a056ca3913de006401280ad1f1a2462078c07700f21894078818d052a17ec11042958f2a1b0a0c6c0f100ee17ec2ed40f18c4a01dc2b7856701e20ddc309860f039a1e440c6806881e3189403b856f0ace092435e861501e207fe3b092ba81e300642b3824902f201a401080f103fd08864f78a390c6e290a0c6c01906c6009486a80b10a9a0b4c7ca40778aea159c0c6866500ee01e41b28357044215d42b3866506ee43520c6c36506c60f4c2ba83cb031a1e5403c836504433054933418d831625fc1b2836307a61af427140f1846e1af41108f4f035a419203bc13d06ca01e421880b506ce10b429b818b12fe01dc0c5897f0be24eaa064c4f909e215bc14a80f107a2156c35f92a1019103c621a841f016a0a5421c84f10ece062c4bf836506ce0d8c078818d06ea11a42098e991d063aec04583a90b6d11a62ba85670d72198a1bac29508ae10d20c6c41f052a03c421a80b5087213c43b3818b12fe0d9c1b186250826022c0c6846925120dd20c6c36706c610d427886250826022c20f829501e202d421c818b12fe0d940c685b7a512246221ac2950ece15d42b3836506c619a421a85b70d7e11840c685db947227bc31f8a448b6f1b0476b44358aea1d9c2b3866900020d941b183771d3238d47418ed70ab61aec2ed8ebb1cce3b3c39e827f2281107e27c807925290d6e3db877285a707944f9429580f24ee2142c3ad07723cc20c5c0790a9e0b4a0a1c5f314421c8452d40c9850a10d203cc1430316032403c897f08d60d6c32b836306ce145c20683f50c4a107c2db866d12ae26544979357064e14bc3c488f721f61dcc289829512dd050e03c897f0192145c0c5846b06b6195c1b18367081a050c1fa441f80f204e44bf40c9883e03222ddd25f0f1214ac4d8441f80f204fc4bf41ff93a2278431f89c0819301e44bf80c9083e07fc2698918883f01e44bf8967087e134c4af40c980f203244bf40798cda16ec03c85f1277a255c03c85bb0cda1ca203cc41f0d5201e42dd866d0f7626ac19985f10f5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc3b3819900fa39141dc8d9280fb06343af81490e7a025c3b385b3028e1a242f688a9220601f473690251c4501f604b91b31c261d9c0a386890b66052400082fb05da0a3c04b85d7059e073c03e8dad04fe363a0d2c50f0a4e3a5c29f82d72641067602f8065012e175c01780010ece073c62e819d18ae11a41ab8c4a833b154401741938a1e149c1ad4065805e1d9c032850309f206640a386ab085906362a883570e71051e2a885dc80cb0bec46b84af05ea174c15991131b4e01943b38777045e08cc3cd4031806247fa04bc001028e025c7164147800206e40d98e28812f06e40d78e3e80fb36c40008d8f1b320bd417d8d93056206ac616405f80be00bc35e83570319017e00c80011c62398c017876b05fe1da417a82fb1b4a06dc018805f039e3924028819d028e025c76282b1053a01f44e3880d227e085c76081a50afa172c75f81931d4e1b044388671183e10741124193876a39fc3af8192834b1d9c62480011c6200c42bf85a50b3e058c73f8ebb076a18d475386c11889025e72480011c6200c473181b70ed20bd417d85cf1c320abc14d87330e7a1d4404b8ec0833b00bc02f8e490002073c7318e311b4a06dc17a82fb1c320abc925405f803200047188da50062398c0db876b0ed21d9c0a88e19009e067402f87c50f8644ac89f8ffd0332085c7538ec1034a28a42be8e950b5645a20d2c0011c6216942cf8e7f152e3aea0cecda50ece051c0ce8e7f076a06920cec1511452398c70c804f000238c401881b705ea0bec2d28ec1042e201c15b8073033a3a9c06f8de91c8e08646cb41478ece06640a341a583323a9a0bec3cd22be05f20cec76703331b043204197a01e0d120c9c7690ece169439141498002161c2c18e36828f15747538da5075e3a52017cdb50326065c0ce8ec9028e00bc0008e2f1c75051e0008e3b033a3b240c981971b6a05240a38e2f1d4505260ce8ee71d9239cc0008e3b1b6a395c168880d227e20cc70641479dce05240a385d30eed05260ce8ec90326065c6da80011c7638bc7518199032e39cc0008e3b1b6a06dc72b81cf029106660a88199033a3b240c981971b6a39cc51485a51c4a3a3414f83b71a2506660c981971ce6000471d82ed05f63b8c147827f033106760c9819d11a23b9a0cec0190326051c73980011c7636d40db80310ed60bec27f819d0ec23b8c10b87ff22060b4472b81510b8e180c0d2419d9ce610540c9819700020bb417d8401051e0666673829f1c49065e739873d032e0fd4773874108023b8a0cbc73d1ce600043b482ed0ece0bec764874527f63b8c39985610721064e20f81931d46235c17a82fb252d064e00c841f02a21dac3b481931d92171c2be81cb032d064e73980011c7636d40db80310762161c712805f0f8a44fc1b48164828f0bd417d8147055e051c73980011c7636d40db80310ed61da427c82f500c2064c032819d033237c40978ea31b1a065c76483b10b62308c3f18bca832f39cc0008e3b1b6a06dc17682fb0b32166c69f8ee31a3e09fc61741479ce6000471d8db5036e1dac3b484f909fe051c0328ea31c4a106c77384b3053e12846208d0f032e347c1d88d8d0b363b2220dc0651d4636d40008e3b0ed21744399875b0e7a38bc7644147828e3b9c20d802f805e3a8a20dce571ce6000471d8db5036e16fc20d881309c5106e72b85bf028e3b9c73980011c7636d40db803110b6106c77182170ffe440c271d2391c49106e3b387550c3247341fa84851d1a236476441479ce6000471d8db5036e00c472b804b00fa203489f82171dc6204c15b829d1c4a017c039841b1d460e840a3441ba39a347a0a3ce251cae012c0008e3b0062051c17f84f905ea018c6f8812f01be3adc20d8edd044a08244ff8bdd195e042405b87b0883f0bd417d82ae880300043b482ed0ece0bec2004415800238ec3b4876704e609fc771876110091006146880487eb1da49ae4391851a460a1b4c0011c7609f470643678ac21cc21b2cfa521f209621b1c44d1f3906461cf849e831b1d9c3b1879a831705640f5409f8032027c9ca40c9967218dc5dc4079864a07ba00cc01900f21c3c1c8407980f200642718327031625fc200836506d212ec4d6850b1d2e1c3c0644019803206340c5897f0802138c0c889b913624b8c8f0899f1376164426c4191832201e63e780b5031625fc2718527243a23f4421807906ca150c21c843086b30b3496c419192ee063438a898e80330d9403c801908c210c405a836719a6138c193818b12fe133c34f8e970fe60fd2078c2cd069500660c887fb11fa0064078818b12fe142c0c6852709c601e41b3845719a6133c52884f114a5064600c819101e201e41b288cb016a115c2184191831625fc2858401099e26b2078c18b0f9625fa00cc4e3031625fc29381910872150444690f3279622643df888f21f64ef400c818d0f4201e42b3836506ce15e426784c307a203c41fa87f3016a0d645288a5b14b239f49038671086e4d9452e89f7141a13e427d831d0676076420a877e86b3138c0c5897f0fe60c9c0f7805502364f2c2da8019031a1e84293836506b20d8c278871b0212128424e890114ca42748618f45242a19bc2c28033010219421fac18d08020fd20c8c18d09c60c9c0c5897f0802130c74b81910fe60fd64dc87151361064603c83651f95) (ReplayFast.packedGroup 6 0x117423c9209024604841d0809f00520e047fc46bb87b611748e046a98892113462c469f8d3e2c7c25d850b16391a7e2868b1b0a162c7426893930d3e194c64f93930dde2c5c59292e316251a7e2688b23164a1a2e22686838a8619164468603a1e648322dbc4b70c05058e1928c2081371d9c6b94037806e026c0b144b5861224da22fc155029e493a17ec59303310ae6338818120dd098e8809260825b054c0a7869e80f71a2c03d8a02809b013406c876705720c74096911525720d5c11d84b4825b0d3c18f82b9063a15dc2b88153029e0bf419f833d025a04ac13185b70d0e1a0c22f82010c4a260c49f86138a4e3fda22fc2fd02560cfc09685b705720c7402680d90fba147c32f845f273e095a2dbc2b9063a03640a9814f0caa08042db86ab0d8203648eb87dc84c70134519810714360c1c5078a2305760d0c422825d05720c7406c8153029e098c38b8a630c2619543c685b70401184e0268a23020e286c12e8a33060e283c15d8343108a098c38b8a6321e63c1c52b82b9063a03642bb85710d0e043c35484ef0b97147c0b945bb81764be2279d3e7136913961838362896b18b449942b981b2005c01180a90571117e3c087830eba1e8219cc61109ae184a15cc0d905720ce422f882d1d96095222fc2fd06731d9c18b834f06ae44543168339045e24ca19cc34f06ae1d9c18b91150572036464f82530672139418b851f0efe36049cf84570ae24a8215cc0d90ece15dc2b482b906ae0c5c19c834f222a13cc93386650d7208dc2728d8085fb013498342b98572258c49b82fd0612254a17ec44312a614349e042b992f6013602685b280f70cbc4d1404d81b215442db804d21b60ae47c485bb26320c6c26a85190ad215ec329846b081e01ec3bd42b989aa0bf422f82b885fb15440a881550b0a117c26a85190ad215ec3bf8709096a0bf222fc31b25a50ae63228a2705762872026c0d90aa213542b88569026a0ae4732804d1266089c27289831316172c49f8963017611147ea845f0c1e256c2f18fd6809b14642a882b9063a1dfc36a8153029e03642db82010c4a0d0426a876702aa06a4026825706060cec4c1898b0b96252c2f282cd24850ae606c83410d760ae412a46bb81b215442db85190aee15a400b831b0c9e44b4332913709a60e2a15cc641064e0d2442290f309aa262c2e5815102aa3d64387871712960cec15c45f38bc617ca358c94b12e63484495457d82a2054c2be4339823e1d9c19c46a98aee15c410186870ad215ec3c78a3314be041c3388a1b060e0d24422884b21e61ef498b8a570d521a5c312875f0f051aa621c844b088a28fc9b48a488d4711349f3469f8cbe0802345ca03122e28d487a89a28d0710e48eb8443089a292a1a8c2e502a6053c1a891e88cd324fc338898286a304c4312822b047a0d44334868b0d0604fc3d0468b863e053c4ec89c3132e14bc75c88ff0f7e0d249d7830713be27143ba93c88d071d8c0a8814f1c7119a60a8814f1406272451a89a30a5e19c475c88fb0f7a1a4c2eb8e388c8f054418a8357069e395c72a9114868f0b041a3464585920b0c50a45f1917219da2d4c9910b521354234897a8b53191c4a5898b0586264419085a9261225aa2d4c9911316191c4a5830b029e16a409285cb27c225ec423850f21f64cc488f86d5052625122d4c5f1131626444958645128a16a425a897a8c8b17c44c58647129626440a782930daa19a4322897a8be3191c4a5898b058615c42bd89730e6e1c6434185f112551a0e323894b13160b0c2b8857b0e6e25cc38c9093068204942e5879c8c8b0b0c19084b50c8919a6185933111e21efc9f04647932219a44c5868312561a2c4a285a912f605440aa9181127e0d94323468b82a205540a7933d05ca0a322d4c50f06160b242d4911e8d0705440aa8e8e8cf7449c77b466993220544431897302a20ad438792708ca3497c4d44647827e240a322c96b26122642320c3070612279230cc5270f11180e01784788bf70c8c7d445f3868e237c3a645f1821a40022f6c3110c6a111c57545dd8f121a342a0433986720c5c88a45db932218d449b45d385760d2a2e5c135125516fe0a88155268116ee49b809312c516de00b8023015239943ee45b38282254a2cfce7322290bf62b881510af60bf22c8c84509b6463a2c3c7a12259161617282ae8afb0cec112457989de188a273c01b002202aa1f8c3f109ce122a069c32525e6034a2bac1df250515be22e8ff48acf11242a1455d8c7e13fa2adc52506e9154e22185428a4714a406944ff86164b82271c5270a161edc7dc445586361dfa227c6db0592236a0bec3b502f9107e087892088370eb42278877238d01462c28051036a154c45f93ea833300cc1da80512539026603f80db013100c62b582670ada15840cc40058b2600c48af8004882b187c2e5805e8803103c8b5806887eb14bc19990f721e6232c3c480b50cda3a0200cc01927350f3600c86468723006460d436980321b3a1adc0190d050bfe00c88c485db00648f642d780324c2a067c019019d0b3e00c92ea851f006490741af80324aa20cec0191c65066600c9258831b006433d4149803248120a3c0192521025e00c864480fb00649474065803245c202fc0190af900a600c8028807b0eb422a803c805f00bc02f87590319017e0ce805f00ca)) (q (ReplayFast.packedGroup 6 0x53c14e841f00320fb41f48f8a80333f6c7ad8f99215e015c0be4017803e005c2b4801907120e34263807b009a04b411e824712f604c4058401f92c60066026812d01e603dc00c8ff50a3e013412381aa80330134096823d0ad215dc03d86630ece03dc0768231006e008c2b88017003e02641c58019074636cc23c409982aa00de2bb85710bdd0066026812d047a18941ed83e5003208c412380ed01ee026c2b8801f140e27b45168cfd03a61c8c1918309069219b40168845104602641084019809a04b411880ed01ee01ec2bb85710ad2007c2bd83a5006e00641ed868719f900de026812d047a03b407980f70046026c03d80d90aee15a401b92db02a71e142fa40378aee15a40a786650276054c8578fcf20763e2c2c681e507da01fc01b4153829e0ed478c8ef305720fac4f8413b9f2a01a47ea90a721aa01fc2c981e50a9a00da09cd27b099a433c1db8f4e825b026c499402386ae013407980230272147c1ed804d08ba026c03d856f025a2724118813b025a013404d89c90272008c28f856f08ba17d403d80ed0ae215dc10e82f3009a0f6c22e801f067104b6026802308ba04e428f85f50ade0f6c03d85770ae2007c096815305e608742cf8339867233f40aac3c3273d054e026812d046204e4011851f0ade11741ed807b027703b43b38779222a13ec2bb85710d0e10ca096c139009a008c28f856f0ef204b43b3809b00f615c42b4815102a615ec0aa8251137e0c241938349108a04ec1478d95023e265a09dc09b009a032c1938023027204b44df830906922114879845d0aee15c410e833f067604ec35d89c71a422752096c0a5025904e60d5809b009a091c499402386ae008c0d540b18a1a254c25a898308824f94495402380f6026c20c80230162013409c8953096a20ba09cc84521e6260c49f83a9027225ea058c09b01620132011c09b009a008c058c2311265008e03d809b06a210642be87a10cd2117c05880230c82254a058c9a9146227c4328834d240d008e4bd85770ae21a1c1288023002e02c402684f909e603dc8688441130513e60268151029e03dc7c784410876073c3068a4089e725ec286895307da0c9c49f93e509e510661a8804d02a6053c18e91e886a301342bb85690cca08f449943398aee15c42188707043a13e429887f12229026e02680f7009a03b403d8339035201342bb85710ad20d5c04d825106a20b9419f821d067606fc09f879f0f4210643c186650d761ac220cc151029e1d7471c435180f60ce40268357026204fc3d084c50f4205440aa814f1c721d5c15886b081370ce4026807b06ae10640a9815506a2026c0d5457d827e013220cc151029e10620d6d34b20c640cc0d68f2e867315a403d81a90ae2053c0a883390041107e0a8857c80f701ec079804c80f7107c2ed85a90b3e01342338151029e01ec010856f0d4e06fa20fc023009a091400b80b1047224fc2ed85a90b3e0134233823902a2053c03d80210fce1a9c20f85bf035a06dc83145db8d7a053c2d481511c7116fe0a8814f1f7a40a414e8209141516ce28a84fe8b53013412589328b3f03b4026457da0da41947be81e507da27c220fc151029e41bc82a81ad1eb90d4e18892310c7e3ec215ccef303ca3d6a14ec0691eee0fb4829407b82a2053c3e2402180422fd481481b5209d013603d804d046e201209dc3db1d0215f48e089b3134226bc39093ca809b1d0409d807b02a2054c3f282b91306013448b8909069e08a46ca890d11ca00aa026c2b9027614e40a2813b0fca260c14e804d00f615dc2b48151029e0d5c11486631266176c98942b98266201214ec07b044e08bc4f5829b8a4e1f8a09dc7e90b52107a03dc35300f60d5c09d8141083d04ee09d807b04760d5c1a085770ae20d4c34385b30c8e16fc287859f0d460a7414d919302660ae44da459f86ae39c42cf46a3922a27f41be8a2480f701341a9807b0f3e107c351846913211a8e1a985bf146a245c50183310a1e1a8a03dc04d06a601ea2dfc5b30276013451b8a13145608ec323818113bd16ce2df85a902a2055496745a9809a16a42d9407b826a16a403d47e782a2053c5fa8f231dfe1a9c1048f5c86a704ec3f2824312a504ee481893f027615ec2b485770ae2342c4028357069e0d4c3f380bb12551f9e6f78df1222906ae2d4895282771f940d58953027625ea0d5c1ab0e8301344c841ab8fca1f9c08f81510fd220141a783530b3e445449b8e570e82149c0d589330fc609244c148058fca254a3f4c7e506ae254a3f3c133122d1f9602685a88b3f0d5c1a783530b3d1f8e22693e28fbb143c89a8fb8857305444d089970572266a3e9c50f09fd1f2e879918d1eb11f163598e38809b013448143698f220c5c1b447c38a3e1e0a3c7c78f23e11e9607c80550f49003e02a807f001d030607c80c08f771c9c13782b288f711ec8a2479b81f20a7c08a478b86224cbc3b94591864a4e0c2c891588eef2c347dc8b028ec719b435d46c5837a1b12278c52709e11d6e08f910a8eb306f467441d1876607423a8c223278d117e18d845e825b0c74096474d866a452a01cc31b00711d1632592c48e83000471d473986621e2a39bc30d1f7d1ca63b387e48e470c8c856471da5ce41aa1e6c2ed07990be617c93a28e1307e454843298652498a0c3c017030d1b3e04992848247) (ReplayFast.packedGroup 6 0x1bca0ecc1d9063a1bd498191cf05260a440b382ef04d20304112912903f24d947d047379efe01a2394c63102be07aa392c15d02be1c622ddc62f169a16ec58246f38bb22d320f6c0930c6e07b2317c50d173918a65ce850d0c711766293858a8b271764317869a899b35e468e436586ca2eda251c32709990e5629190f7111a14a4286839486cb164c0a0859306ca2e0c314830b026a0c9c2518b048c53080c09a8971160a18a45ce43659706164c53e813506ca2d322c9cbb108d2164a368c65d0e05164e3688b8317621bcc11481330a4e143c3448203160a2cdc4b885930a7d1bce5d88a7d04521bca391c81d0c8d1bce29386f28e33181c32346f397661f8c59b46d1970604cc5d88b4d0a1e29f45e48b048d9b1f245da435b8632047c133833d1a9e0d6a362c5e505961d3a342c1bd0d0918e631c8bb28d630c442bd46a3973a024c59b467b8a521f04291463997620df45a646298a5e0c940cc8515061613fc96f83490c7218a442290f3243a497c2da86c70cf51a3628991548cf719dc45d865085b70b6c3d2400f85b6003a334c2db0f55194616d883e8c8f0b6c436464185b647ba310c2db1081183616d87a68c0f0b6c3d845ef85b61ea21b2c3651609177624791448bb710148dd913689c343ec8aa84e1201916fe18583230686211c8ac863503a645d4270c4e10e6d16ce28693c48b53097482845a7861e4fb22c9c2db0622223444790f321f6164c92f459f85b60c44199850f0a821ecc446888f21e643ec2c9cf5917f21dcc36385b50b1218ac44e44918a3e412c1ed865f0a0e1b349688ff5092216948a4801509051636336844726b1162e19390ef1d71160e7329045209515f63db911e8af73e5c89383748aef0c8c7ce439b8caa14dc3b3811f2096147c41683db08b64e947d685a50922029c07b814f07160e6c2aa4571860e1c32152c333023643dc87982a51075084610893ae8ad30c74732838525ce16943be454d8b4a0e1229ec6f505fd13ee2fb807c89f309bc7d744f3811618942b744b5864e4e1475c43eb811620b21e6c2e925b90da6310912c86c30e641ed845718190d7e22b92c686bb18d43c542fd8daa169a16fc72524610b6e16f897506d225f416d850b097625b2091c0cb02450b6e16d895506d225f4293836106be485408d835c85b70da44be852706c20d7c193921505b63ea216fc2df12aa0bf41aec13312590bf61ae836912fa149408d83eb242d0b7e1b4897d0a4a0b7c1ae82fc85bf0d741b4897d05be21341c6c8431d790b7e496835d06d225f419382df09e61c3c4a6833d233e46544a3435d89f224141b4897d06c20d741e69223110a1efc29e84fb071a25521e6c4fb12aa0da44be850b12da0f3425a84d1131912d627d895509f224141b4897d0a1e264c285896d0e32253401c8947059212d429ec131125912d61b4897d09f62554286850b130a25b44b2850f132612d443c884d1086150c22384cf12b913ee27c813d120913e61b4897d0a1e264c27c89550a1a259464f8985089a0d841ae84fb24462204448854289f70da44be850b12da143c4c991c90e2a263227cc36912fa0f344c2841311321efc285896d0a1a25942878993096a20ba1e6c36912fa143c4c9850b12da14344b2849b22ba0f344c6438d86d225f4285896d0a1a25942878993096a14941c68325129a00e44a38e11131a1bcc8259383127113ce295836106ba1c849c48f06899b11349af44c786123ea217ec36106be046c90a42df8a4a0d841ae922305fa220416f9244896b0c1c1848947092624e2252c50f0cf6447a23ed14508fa02c21f5c36106be14ac27442fd86c20d7417e436987d60da21e6c3cd12e9128e1fa880e89271bfc825447981da048a04cc6e70131117e28984fe88670f6c23585170ca61e4c41693a50ef6107e022910685fb0bf443f44198db60b2428a858a870f0e1c1c2801127a110561c292e70b4a1dea1f5c3eb09aa26321f5c3cd097e25d21e6c32706c20d7429587152712434a1e1c63309fd0e4636c92de871b0d841ae810d094a22143fe8cd687131c64195810d10110da60a0895485db0bb4441920c86b7099c9b18097233d065e19381d30612065a1a8d0891eae06c4834433f867e42ac1d590c2867f0edc1d8909c86731ddc57c42ff84ce124a17ec35f06c220f2179c45911b90bb626e84db0e2a128a16bc64900990b3e03188d485734f2499e41c3838634046b886e31afd0a762c186c4843b0ffc973421385de445a108c84d1086211487983270a4e143c2ee87d283570c2c9e041998c6616ca0c6c53108b214f20aac4392781005e00b83688247005c0914153802e1052018c0170061027e00b809e82a3005c109414f802e0f320a4c0170721051e00b86d08277005c1ad412d802e0bfa07bc01705d9033e00b82d68183005c06740b1802e0b3a04dc0170e51026600b818c812f005c0a4407d802e051a03dc017012d017e00b807c809b005c02f4029802e00a201dc607071500de28f8cd8804700ec060401f860e4f0200cc1d31f85005e02685770ad201ec04d802301ee03cc076812d048e08f411880170032054c3324019809a03640a8814f081e04ec00f8a4b146227c4505830906460d244228823006e41b400c9052806f074c318868d041a00dc0f28f19033240ea01bcf771de60bf47c5401f881e))) (q (q (ReplayFast.packedGroup 6 0x114400f870f064e2d045b3871727822d5c16c91ab263e0ad20b0c161111e3af215fc6551f4d0a76221867a82d343dc87981399196407492f40098976130c29c81450256131400483551d9604e47328a7702c2211c4478543088e2b045778ab715a60c8c8d24161a1f61d6c32e8a8482733b2c0928009098a04ac1aa85390d1e11c402e8543073e223c87d8fed01ca03f43ab8569214e04e424392a121ad04ae26285390f4103f6573837715690396558837715b5002629c8145098a16c429c84c3005e00240728e650cd64dec2018ecb023e0f6c29981690e1e12ac0b0850701fa0ff4325833f0b86185c30785650f521ccc0e5812b0c8e02c207ec7070aaa435c8428fed1e9e42f405885c9053a03f4867826d10a20afc1d590a682d339949bd85330966120405880cf268a1c1c18f866d08721eca072c3db0a661e8c93f851f0242033a004c4c3098a0024387811f005e14cc2d883db0956141c284851f02c219ac29c87a3014e100c76580e507fa01240b48617067e192a072c5550b9203920b0c449089a35646ab8cf5089e34ba072c0a721ae42147f68f4f217a0a7438490cf10a20122004c539098a16c42998403096611fc1c1928d20961e8c27680a71d96130c24d840d07fe02d42108009009205a430b85d50d220cfc0bf8d5707ea3312004c4390a8622643df889310d61f6c29c87a3251a16ac0f1836b152a095c0729289035200242de816105460eec15f41619fe2432482c8397201605821ddc5ab0da6175c2e383bb072e219443487ed102a0b447f1879b1ff51b4e34886d3053e34349d78d288da740541d8901a8b7b42441a5877887ff029c2999345235616f47c085c107fe0cfc15f440d8ac20f6c208840d0aaa06bc54a85c1085600840e786a888073b2c08f85b107b6130c01784c50a660e8425484af095a147c335840300ca19ac29c87a101fa0bbc136812f2226107421584490e8910ae86b908520ca43647f688951e9d100e26184af07b6047c01784ad09520e7c76584c50856159436991c50c1e09bc201841d0e121e122d8c4c30a721a3c0a284c5034f049400387a100bb130c23884c50936406485e805d1fda3d3c07c81110fda21941cb91b70b5616c41d590cf10a2429a003cecb024a130c23884c503c6126c1cf83a1095e1e8480c90d9000e3fb47a7908520ca013c3cd91132416069c6cf87eb056603340d4913f04da00a40b0816900d11ea62999345235623ca325d37b196a3a5a201c0a70b7a100c0df442b814e0e7c325842b0b790e0e276864b014e16f4968889f07051d162268b9480cb02c403245bd9d9616f4059442b8c96029c20e842b081e0e0e3a28383009916f617282f1040205a412b412182424e1a02dc443089a2e82003c05b0b7a0a9c00387ef102622c40d482568143149c65a8e9280cb019405080288f4f2a548dd82008f4b0c1c2bb465d8cba2afc91d47578f4619ac86b8abf0ead1e2e2948e6081b73e4c7a680db1fa51e1688981cf04ad1e0e06d8f908007113400147798ef233bc6a486e31a791de68c58cf10db233aa3bbc44d088634e23aec327111a213c44c475b95a22b5c7dc8aba8eaf1974578474fa1e22b1c8f08acc8cbb2b0c7dc8ae88c971974325804c80cb019401446858d0a0d423a0c6f520951c2e96486cb08fe12ca379ccc7195643c465f4627a13e074431390948d470c9c196c3310659140629c84710d1e0f7a073c543250e039a19fc33f0a010f7e7a78fb51fa9019603283de8cf31124695464784da0aba31cc50b0a1a30022fcc4c308e116ee16c820c888b2b8c2208aee87eb19c438583a8844f089c1218082844f089c1b28e650c5e020c53e8539045218e2113c35701070d940418519044e436c3c983f50ca61dec23580e90a62392c0968fc523ed0fd61b28083044e436c057879314fa119426986a3173a2e4421f8f94844f2ecc53e8083088a2e0c2dd84d5176a2c142fc83f5108a089a2fccb4d26aa2c122c9c6df0e9d11165d98b9d0de629f40418b830cf20c9c5da8971088a080c09a8b050236089c422884b21ee43cc3de88cb1baa3d642c980b5017202dc38786cd0e221c5c91a81d916c2497c389866d0cde205c3238651163e1fbc86281150c6e17e2113d20706962cdc16682268de713540414679976629f40418b4d26aa04d45824629803a0e8a2fcc7ad04be20ea2ddc1350107020c5d844a39f060962096c3db1f5a04b20aac5f7237d03562fc83f28107051425180d502aa2e0c293832706ca194c28f845b1c9614dc8fb804501064a04336867d0cf21e240a488ff03b24afa251c0d506ca05545c18a7d045a149c1cd84a30a162d345828ba701a640b40ec44a3969a18a45824227844e2c7a0aacb8314fa05543178b9d08864f1459b415581aa2e0c1b28a7d045a18bc0aa85bb0946149c2a093c1111a076487993cb0e1e4744366462981761fca2ddc5bb0947110c5ce41558caa1e34988865b0bd6076437380f7029e17dc0aa86c2844b099c3ad91ab067a4d9c74740d597622ecc1b28a7d170603542518b3681ab113418e822501aa147c732865f0f4220dc7d081d92782142c5d341d9860e2d8206ac44d0c5e149c9e093bd0a820c1c336888d11322d8487987bf27960d2c3878629160a03548d581d90d9918a673a923516e508963148e6520961e8437a8b61060e) (ReplayFast.packedGroup 6 0x411480068003130c0008007014e399429984bb26f604cc12184c505c6185c18a800d01ae02840308087010a367c6059179034610e43d3932b067e033a006ce650a6612ec9bd81330486185c0508d9f0e0e4d1421c866d238a45fc47185cd001a1c0c008838b067e0334121802f0266185c18a834f0642473c0bd8557055a033e34881f081434dec30b81908067185c146400d8d520d44050800d0d321bac2a14001800e090c262823b0002130c30b4001800e04cc00080b5014e090c11d8539006614cc14685f9010d00ce01983f5022100060038001048608ec26280cf0c2e0e641e88430819f001c12180010a7205cc281850509de029c11d8315026608040fb81fd24ce033c2018d9f03e5080600382430a7217e400382430002029c21883990a0107ce0fb81f300420334156849e83eb009c7ab40b38c3e170434e86868003001c12184c50476000421084c30c2e1a3c0998223014e02ca0f8ccc50cf62ffa0eec0b9016e181a059d065219e42140d98363001a130c1a84001800e04cc121823b0cda13148bf91f9000207dc27388e3000e090c11d80a7004202ca000c1f5098a001c11d82430266077433680a7062a02cc000917f23f20d3c14681f11ed102ce01983630a4e02cc9c8854083eb1314003823b048645fc8fc91c5026607743368315040218940d78007048608ec053802100660d8c29380a10df615020f8c0cd1b3e0aac1fe41dd800e090c11d80a7098a0c540ee81f503e214cc9bc813322fe1a1c8fc839f0b92100c1b4912c8807008406743ff8dbe30221fec0cd093e467c471917f11a50fd6286869f17990da627684b2810f367c1118061010d0d8e34f8af286a3308c33d8bca801b003433d8c2b0bc630a2196c50f16a90c8617b81dd05661cbc02642e38476001a0c8c191051b0d443428f2f036a418a0c8c6a903224db405940cf8066033a0c8c6a92726044605983330f15033e9bf80b30cf62c42066d11324ca44c499640b3978e0ddc5e840a786ae001a050cc290cf62f42039c44d0886332a019c44d08863192004c30f1715001e25d8539028a00cc00384c515aa0d5400480cd21e22b1a024c6d91711001e29c92f50a72051406780491cca4dec262803300120334003844909863242003c007019e00240668e6526f61314019832d0f6619b40538d22809314e40a28007019e002406692cb0a66131401984c300e619e402485eb02221bb438787330b8602841cf833e809319e4039802f023e4b2c29c852116fa1bcc823804923961afc19f4049a032429c842829f0165001e0198a75098a033c0048539028a012429c8145024a033c0198777000d05c62208376825714e497a40cf801205b409540b39a12341c1b68d0480cb0c841918aac8067002429c8033098a12ec0a28049001205b40198539001212ec0a284c50f42012673293bb0a6a0c6405380b305de1c2c14683a102e20192019c4bb0066131429c81450a6a01241aa8009019a05b41938e970e1e033c088d3770bd6178437684ed24de053a067c3550e9e2a0a039c3850b4a1c72019c5390bf2131429c8145024a0124004849b09861a3c96087a11e9e42147f69019214e013c01980f902221fb43e3875900e6433c0d48616809312ec02440cd8632099c19e926b268e033a02ec44d0c25012629c81450092131417188990f7e223c87d888d21e6002402e822d07364dec1fa405d8092131417188990f7e22348798ecb00b9029e06680d106324eec0148171014e4c0c146922b04d6197c368405d8a721e84732836306d1012629c814509863b2c96584c505c62234879800900922d4c87893cb16861c3c8e8404980ba0024171888d21e6223c87d88990f7e13149658ecb07ea195499283190646149c3c493cb0cda1c3c9dd8049032202cc17782f125ba017c14843f5a7961c3c1fa8b53169639f45aa43f59f4a2f0c87881a7a3a22dea02ec4c5264a14e40d34007800e0172024c0b5016205c4944808b258201221b1c21106c50da65e08fa516a10d8e1d48b5485c7002429c82e306c60da49bd92cb209639941b086fd0dda1e8433e814e86d30da49f483f48293147c0a443f5960614a429f436986d20d8c2a1844d27d22eb45d5839b23c22eba1b4c54308864fa45cd436389820b8e171850b0ace2e3a171c5430a7e110c224852906d22bfc1718543089a11241fa839b17310b8e171830b0a86113422483f5171e2e5c1168f97229a2d1a171c539028a0b8c1b1855306d10d8e004874117322ebc22485271bb10b8e1b182e306d10d8e18585350012149c193854106c611241fa908b168e3e949c6884527761b5487993030f1202c497b43f58ace2e521b4c5671719026e1b4809a8777143c5c543978a162e021c1c381014e103a16cc78d1cc905861ed845b0859002625d91530986002416c839b26f613140b084c500120b641cd866b08b614e43ce83970ef20e0c5be43978a721e74335836b072e0b2484886df0db62eba1cbd37b072e138c6ad8449003d0e5e2348d748707112486b436b96d247845b342d98a72051426282d914ea4b2c75e88990f7e29c408b8a8285b3130c004822d2596131429982d90cf2150c446888f21e621ec5ac8b8117122d145be8b7f1da61b7c823836d16d61224387847309660ad411f8d9e85b3002411692cb098a4c942a1888d1046)) (q (ReplayFast.packedGroup 6 0x3d420ddcf2d0376421a2e3d031209a06f478b41b5a10e3cb40da906086a7355464b8cc31a9613e4696403d807a01a20a9ccbd1a8a05360e98352819f340c6438cf919520334676403da05e00f48154007800e091400380bf027a003a05fc0a50cbe147c2b74007967204c40a68007193e2e1405f814d000e147c3298fa102a6033c0cc4153864e0c240a680bf000e147c3298fa1160e2eec2e48153169e4edc2e388448b930c9c0a680bf0636001c9ba86d50a3e194c7d08bbb17621c5486988f911fe1ee43df874b276e4ca49458b4e81470434390937c812b18f404a403b8ca61e3428f877b0dce45743eb846d105a47dc07b80a300761b0a003c13d170a04f40038b9e817f02fc59c458585ce161205fc13d017d033e0678b74817f2d8c05f814d033308e45a740bf82620cc40cc80bf1709171e2998168817f2004583851f03a60c341a48845108e43dc879883b103e03bc465925f04c2097c05f80bd0cea19cc39284f283332e7c0cc8b8486530ca487f926088170f6c28f845d0815170e03a92008b57099c69f861126e6170c3a64595a59a4e5c332414d827a05345c2458786ae468227ec4fd276d05365dc814d167115d618d8fa10b0d13ce38084f303cd0d1619383448a030f6c2ca425d8e1e48d20a6c25d0a5e05341928341001e4e0c42290f721e604a43c4826d816a1d8a0a6c1250682053405a85aa829b140419281250682003c28f8bb10a5e05349c1833b108a117487990d30f121e1c5dd866d0e1e15d488c82b30e0a1eec0cd826d013e38ac026459582420dc2280d33b09010dc6299845d0d761c1c02883a106e11206297858b169d0dc604f8ff4829319640a4420783a64edc6c287008333001c122800e800f003c11c800682a7099c91a8fab0e1e2c840a98f58812b025438c4007800e2d3a0a9c34d0ad1001e007800702a62ce45ba8b630636033c3c684c5040e368c26b8bb117522e4c960872106da0dc4160819886e341ec82d824b24d9033e5dd92fd0e2e033c42290f31eb209720a9cb39000e054a14cc1591885054e098880102a5001e003825d82622c1a003c00f04ba2ce408d829906460c240e9897916c614bc01c8ba9000e14f45dd824b16424ca42b49003108a211c879883b0f123d6407d86750ce61c4413286210c7a1b742ef837102b61652003c039175214bc18483230f1a2eec23384811762001c59093290ad2211487987891eb219b4387927909860ad45c992c125321402003c26703a64edc42287cb0e72225c0ca866d000d120619190ef26a1097659c8481199e0b24067825d109112065d892e31776134424082c7033112065d88ba90a2211d424045bd80d20fb481844818a5e074c183811b06460d0c422884709d2207c1258b2102b207a41f381e684bb1ee426184bb17262ea42c985e90331081e0c0819984962c820a9c25d16e9003e5cf8b85001e2ee41938199177903263368152801f2e142de8207177208ac5908131160e14bc4bc8203064e036499d80c916720d244228847109643dc879881f10561ef46ea812924be3d64336870f0902171c91a8b63058e0a1c007818a89034ca45dd889b1f662ec40a98b92840f04c41038bb9063a04c458385c90a5e2c845a7858b04c60c1c1608b6309022dd22e4d32904c62d3a2dec2310b79171e262814c8b7b04c411e82068b630c748f14207969e2ee499d82070b15060e0c181850e3115760e9855c83b717bc958408983b60222003c31b05de0bc41488775000d05365838bb116722dd441092068297052c0a6883a8b572e145838bb116720c9429693a68b4b3cd40db90368b430db47c54379864e0de48694569859a0d122aec35324ba23922abc6710e7d0d1e19183468aab05647bb45218dda01f228ac2cd2611140e6cf80b526c113e628a84f884bb0aec12e81968a030db42f4907689fb0a9442244ab866212aa27cc3230ab912ce0398ab2895719c492044818dea473a170c78d0c9d0a1e18381590e020b84143447f8e423a5a23dcf0717ba4d445fb4473a6a22d12231c715208d07c60f893e0889f0c24599400f806a003a222c791100510868938f96881b16842d292ba8807110c7cf43fd94e6024c59643f5a40e2caa1bbc30915e90da63de90c482a7032c0a94187830e00a21a8c44108862ada190c43b08862a8a18ac33120bd0b8e9bf91c925950b7e1cc82d5a1e614cc6388f5909fa3e1a169ca6f01262ca2156cba1088e2e32001c003088901468e2805085571da423d42278002089a11dc72709f100c619d803084030c9497641f783720b520f9c3090e1907c61a68ed283570ccc1cc853321ee43cc09480b5260233cc33693430965017e18d805f0efd06462868b4882f70dcc1b88718801f03e400741738c661f4a0a9c463260104463cb8b8a81fb0b0c769834d019f0c2447340cd86160b7a053c52705a5028628781aa80a345fc0a94009a6ae00246414033876e0142003d2dd00bd00060038229000e090c25d800105c6029c01984c51b3e001c1aa83150a66033426180a1019e099c3854033814e0004003835502660b8c26280fd098600ca07eca9b151e018454340e58266486a067c355150229dc22380fd06ee2ae42718aaa8143399429c85690d1e11c485390bd1e9e0eac07240878a1a05c2042c6710979018633893d4801b2b7c8e48ae48003) (q (ReplayFast.packedGroup 6 0x4fa45af84bb09e2020a0c2c07300ca0daa039c0730233019408c8a8306820004041852506aa14fc0b3c88d21e613c208cc3230a4e0d547d4830914d901ce0c2807300ca00043b38539034e07540b392cb044e0c8c0da82270362099c08c822482cf00e437f81fb00b64efc16682c30526059c58a41fb844e149400181990a8222645bc87bf1d4a4c8c59241d58a6e1d9c08f851f0cbe39941ed84910dde49fc17c81fa834f089c3b38323205a0e6c96581a7036206d677b888d21e6434a0d8d2cb06462e8c22181b116f1069e11f8224830b01cc0328185034e06d4965832303aa3a5c878870f23a22cb20eac3230612149c7d441b9a5962e6c0dc8b34836b069c01c864f0dde1adc02d8543277e226416187bf276e2cb20d3d3a1043e21344218553174506662868ba2830b01cc09c834104a905b629c81538f42193a09cc31b02da4c62082c50b175901ce0328073150a4784541407380ca01cc11381b503320c8c2428bc321a61c5447e88ff1d2e210c3df937f0a86104c10f83db087211240828bc080e70194234832326ae0d2442290f300e60d942788bc280e70c8c29384bb02c501960a98139044e01cc0c28aab26221d041ad835515660194556835103610616039813902a629c4988874106aa2a040b88a7880e704e41138153030a2d04988874106b601cc0c8832703622d0a0c2c18503aa0c741be805d0a16189441b8b5e830b089c0c28b65063a195415f878d05b21df45af92cb0cb62d7436a86e70ab611d407b814f111e17dc43d86c3091211841b68b5a830b0c8c11393110e820d6c5d0805b16ee14340d84139830a04e45378a6d034e4eda09cc18502a604e42268b29278a142c2688b4a827304e40eac341029906160a98341030a0754555853d098a0d540328aad08fe020a0eac18506820d5453684c506124f3404141b18e424dba0c2c153030a06c45a041b988864f120d8cb51165203ac26b819119824f120c2c153030a0d040d881b901050706421855a83732cac9db884d1086156c2688b5e836312e41918b2b16be0c24293850b1f3a11242608b5a830b0d0426280830362142428588030f1a06120d8c525064606c42638b3a83631494191853d01d6135c99285411f3a223418490f31e0e2cb20a9c153036206e411341bb89a24dea0dcc525064e13449bd81b9061635020dcca85089a150444688c716a906c60d8821116a906c69ab85d8834f211487983a882a7054c5378b55064e149c28792df0fa64ebc0508589108a112487987892796186c2da86c70cee135c45c8a050c81054e0a98227034e06c20dac3230616143c6a041b18a4a0c8c21a8b68834f054c1138525064610d42688199a6f6411c3878721034d054e0a984691509054e0a98b690142112426b8b5a830b13445d54163a6ae4dec7d44153898a0d942939357043e21148798f0727961c3c8e885fb0a1e2dea0a6c6890a720df402e85090c4a15d209cc44d0a4e0df47fb858b0a1618941828309106e321209bc20b016a3c7a082d35722722ebc32b92c681d71e3428f8802819f4c1444b4053a1ca027a01ec46d2559003e0da800f170900d6187876e801f2d8c0038bbd0262003c01a823d04620c1c9778349108e200401e8b39169e35f45dc403d97722ce42df8b4e806b00d4115800f060e2ee42408b06806b00f40078bb9064e2c1c01a8b38807b0b1c5904035860e0d24423811b01de43ec7dc882b103e211487b835d0b2218d426d8b2109c20a1c0c5812903aa00d416d80f90fbe0412007cb6302622e141258b21000e09146448239001e0b1c1a28845108e43dc879881f007a329466d8c1102b2074c27984eb027100f61228b39058e0c9c2c08007048a32241a2884b1032211c40f88451046003c236868907ca03640ac819903a64d6c270808b0c4a18ac31d8401007a014c9198c0680a7046c0778ff304c2114c4378650807b061410685ad0381003e003803d00a6003c1208235048e307463c8c3518c6309c63a830d243214bc09b8bce80a700f40038053001e090411a8ca5190e326463f8ca1061e4864297813717b5003e01e800e80a700f400381e30cce35a4007823500a6033c6818cf9195233fc18884ab2461033e00381e31ad2199c0ac835720a5014e0d4881b106a06c201ec1310472092c1268245000e00f435e86b3106a014c63c8c1d186a318c5e78c2702c6161c18792310c7e046c0e988e524ba414a029c245049600f441a86a70d7a1afc11c81ad22663d8a01ec239049609341228007007a014c63c8c1d186a318c5e78c2702c60c3c918811b0ab9014e0298157037206dc8108f571b3e1e7435b81bb0d8206dc0dc8f3f1eae055c7a384d706a60e9c2d2875f09a23d4c3e8827f1dde0794643405382a60b1c6818c8719f20534654403d8472092c1268245000e033c2c385c700a600f4360828d103640ca01ec245049608e4003824d019e161c2e38053007a45ac0bb817510361584146879d000e004426284d70746168c1a94053864e001c0ac8ca5083216042688c9c807b092c11c8e391b3e1a2406c9033205e3c44034803d20561adc37b805301d63dcc2de841a8833329464c84191945171e649815902a7324c0a98d368b0f31e460e8c4f18c6033461341b5849a161a0d8c1b5036206cc0de8f208363419c0d88f508377171c0dd81b70372) (ReplayFast.packedGroup 6 0x12d459b41538a1e142c6044121898a017a04fc6350622155a030c44d0cf5017e0308bb300be01845c1809f018f1ab45db409f80f2018429c809f02a62e9a04fc50b0109018603c805f04aa018404f80c7178247845df40c78d5a2f0c063937f0109031e09080c726f5048635685290fe614fc05a889309861aec3de858d1731027e04f8b86818f16dc1808478813f01e45c5850f0109018602f807904aa018404f8529018e12ec965853f11321efc9db8bbf167603c411e8b22818f14e40b580b502321fcc062c50b1755027e03c809f09764b2c042409f8a3e0c6c3b385290a7214cc0b5845d07b602d406380c5023204843f98205013e00a42858105058617d4023921316e101860308b8682d714cc3b3851f0a01018603c805f00c201e425d839702e22dfa030c53902320e5c030405f80ba2c1402e807904aa017c57e8b09064605ac5808173161905ae1918b0b161a143c8ac87d307222bd431280a3a2a22c0a02fc05d00f2095458484bb00be18e4042405fa77614e428f845d07b61e842ba83710c4a192406380c500be027c014839f0bea30341bd866d0992111c57f409180ba2bf203ccb4100cb019402e8091027a2bdc0b5850f014601e4113416b81462bdc1a9816b027a089a0b5c50b00f30ccc69080788147028c0b58af70a5204f43448a6f165224f42cf8449030905ae051835b027a05aa1a8c35109650d6e0518bd717c6149c3f1813d1511028e57b8b55098a14f41a98b4d16860ccc051435396aa47245a5418589ae2d1a048c18501220d4a1acc50f0a52100c199811b08ea064c74b929b242a18ec315871b0e3e02dc391435380ba2bda0c2c06500ba06145aa4345864a137a0c2caf7098a2d3429e80c39a422d0a032cb53018604f402e806515ee143c0c282270c8a3bda0c2c05d00ca030c5948af70a52143c29f83130a1e223444790f321f62fe436a91cf22f62d0a0b5c52916522d443f18a6e818701740328af70123143c3528b4480cb01740328af716aa030c2d7809116a5030e09e8b5301862d345a8868b14dd030e25d81670ece14a429c853f111a43dc0618cdd27aa0ccc74b88cb1baa19b438780b505aa0f2c1cc91131966331473a82a7088e417471e91cb082e04f42e540c3897602460b3833321e201e674b870f07962d0a032c06500ba01e457b8b550a7205ac0c28cd5012214342858ccd02323342048ca11064a14a408d86890a7e1fcc0f7888f00aa0424086887310f632cc01c8cd11d2e1ebc23a871f0e364854040861d0cee22e446088290bde19043ea817b0186122422180910b120fca0c2c539030a064408c8166830b05ac19281b5169905ae29c8cbf1976180c4468ef70ab6143465c8119196d01e6032805d15ee12ec5a28079048a0c9425d81670a5214fc44c87bf27062ca203cc167000201e20b3c50b169501e629483530a7d019602e818515ee2d5412a8529168a059c0c8807900ca2d340868b53032214fc44c87bf01e22d0c0b58b1082cf01945a68b53047a124c5a58b1106b2156a032cb4d068a2d3401c806502ce2d2a1a2c065108a43dc66b8b4284ab01748a941a787ee481a0c2c05d15ee2d545a98185034e14a425d8bfd0a7e22643df8255068a03c411e8b10868b14a429f888d066643c474b8cab0e1e0b5415a85b11b3d09562948bfd0a7e22643df80651689069e0008254830b14e425d805d034e05141a28b530a5206141a9c8990f7e01921a2c397066609b217cc30927c909b69ea826d25350b6e185857a858f0c24285870c80cb481c594405d80ba01940998b4485572d44594829b16a909fe28f844480bb04cc02e806516b108d65b48b2b0fc62d92112c5371b3e1d440b041b1899e2df20c7cb8717162cbc5c08b830056449c2ad414d86220a6c7cb8baa81632cb414d8b7680bb04c40328133029a29d45c4852700ba2dfc28684430162000411a8b828163110c2868527165e074c16380a716d501760a68b890a72017400081b117122e0c38a818f1715017653a8539165e02c45c5851f027201742ba40b187b614dc198811f0a1e08941888b8708b609fc5c090e30b6e01ec5c180b121a60e0447b8f031f81053653a82ab05b60be40a68b8685f32dfc53a878d2622134473c880309ae2cbc0578b81227a2df404985a085b71bd418d80eb0f86017602e8b8685572e2c155800117060d6c5b58f0711fa210c268855b17010aae1988527165e074c1638b6b05560b662628b82858f0cc413391ab23a23a3c05a870f02fe1e1c87f820a8557143c23f42878e2a2de213fc5270af50176312805c846b3f649a840b181623c7a112c63500b9083638a8721159507ee5408a85005629b20eac3310752434c5df4065826201920e0c2c319c1061639e83410a7206141ba8b4b02330c6c08c407b8cfa0f6c15580f700f60dfc7e041a78a3e197c2ba416783822132039c30926b5019603980651681046637f864f26ea1e82032c07300ca04640d3822716a60d0429c81b10322059a0d8c51f0cbe0e6c2ba41a796a60d045948309064e0d24422884d21e6210c86993e9010612ec5a5411980e604640c2d1e116a904660328b5300e704640c2806500e62d9c0d38001044e06c45ae850d02cf059c77b41b18a6e1d9c08f8539073639942488b6524fe022c226930d2511069e1a08b2b276e211442690f31086))))) (q (q (q (ReplayFast.packedGroup 6 0x223c87d8049051607ec09e920717150a2e9bd85290a7e223c87d8049062200ac0fd813d0e1a2e1a058c13d045e010a024c0b1051614a49bd853f111a43dc06c804906663a5c6ea870f246a2cb4086818f898a0d92058c28b0a524dec29f88990f7e223c87d888d21ee036490380b1046e2e2c0888b8112a20c445bf88cb06b21a0422d83db016a47041b240b1851614a49bd853f11321efc903888d21ee03641478365031e335c19b80b104ce225a147c0d9098a0122145c0d905150a36396923485173b2c5868af502e208dc10cc46915f90126021822f26f60864294853f111e226487d87bf0516481c0248b8a851714a45979357167e2cd42bd8b3c84333b2c2938b0316162c3416d8afc842b150c29f844d018907d62ad8b3483bb143c59f41bd8a520a6a0d6c4bb06c906260ee81d680932cbc5fc8049170105362928cd7021a1fdc100888118a24e8207ac32b021a0e2426e81ee8123147c03a405986c60d52013c02703ea3cba013c027181e40ca013c1b7004e413a021c0431d9614e402c921b0c9d016629c8ecb028a010c20d809100b2185c97883d107920f3c9b9901106ae06b496a8c1511c2170c93340598312010c29c8ecb028a024418d876700b213641ab862d051a086410a9129043609ac787849e80b3106c0c480430a723b2c0a2809106361d9c10183a509861cd41ab862d051a086410a912904364d94218877f24ce10e4145862501ea150c02c8893004e1ef487083990d361332048c1890a4e2c741ba888d21e62c947698b148087062420d8ecb0a721e6402184bb099e105c1b285270c2e024414682192252086c19f91390a7e4d9427a84990daa0dc2021c5391d96450c20d87990312053402184c30c2e0a3410c91290436106424f4043883606240a6937b0a721e6439a84d90a4e14fc44781bd25e218441e883cf26e615ac9958391035a198c2158043081e016c1ad41bd874a1cd41b2814d0a721e64101828d043244a410d83990862115c0578059037a0e820a6d37b0a4e14fc44790fb029a29aa048c525272614fc446888f21ee43ec0488cd71629062620d8ecb0a72099c210831b242606248b6826706361d9c17f86ed26c60cec0a29235230216ac2e8828f0ab20d5c42c93491b663a2c763862d09863f7a210cecb0a72099c8a192352302473c36585d10976216220dc23702551066365826b1e1d105e24a93328827143c5e144038a16156c23a91d488031b0435c877c87b31ebc74b8ddd2535020608d853f111a43dc44783330f5e3a5c4658dd501de186c2da871b093a194490a808107b1046664f811887e711342238adc87c74a2c58743e19a422dc21b4c36911250f2e5db8cd716f505262b0856302910d7e1ed835e81232f440488bc480b33cbc7e6907f00b23e221d0cf611e8a12847864399a1c2430c250901a80b3016484740b181622dea1b8c371111d0e4614691fb03590dee80c84a121790dc687d837b17f20dfa0a6cb27164a0534587421984320a321aec35d1705031e292844d1fb24c5a02fc371018e017c03c805d072204f464f8a7d0c5e2c1414e8b9c86e301e40638370872304f41b2437197660ea404288fd0a16210c5d38543099e111c5c840c780be031c09e837086ff2cb48788b3c86f731345e1437180ba01e41b884c50a1a0a741bbca83208e43c438783cb14e50dc6262850d1616411c878870f07962bea1add0fb03f5031e02f813d06b601e4063805f06e20dec9bf837714f219ec25b932486ef0dc41bb437b8b5e0dde9658bc914f10dc625d84c5193e4dec000852906d72f2414dca85053629ea1adc05f027a031c03c84bb06b6142c1aa935517550d6e0428bc915010a6e53686b115050996542806117810956197852902524a6c3fd850b11fa49845d5420586220992063c05f00f20174063418794d22bd4581852708920c442108dd8818f13145808187040a12ec0638b0a840b327c5864187897604840b1417196120a6c5344163810a2c22063c52704aa2bd4188857b160502460158bd480bf0244041805f00f201740638163160a091459b852906461434263416381222e0a063c091018e2e72048c4c5012104e65998b6f03a613f2048c091027201e402f805d02c609548a9850d0a5214fc44c87bf02e203c49d0870c82e314a4286853f11321efc9db824b161d058e048813900f2031c02f8163048a12ec965844f0e19058e2948001089e034c53c41398976031c03c809100be04e46638b7f04aa14a429f888f21f61e5a09ccb89198e2dfc5c5829d14ea0cbc29493bb253614fc05a888d08ce0b5426190f10f5e0e841cf8b6b0cda33f413383e107c6061a048c05d00f2017c0638091097604e41228527097618e4191816a827318e40b840c782c6081402f835b0272031a1aecbb723c22ed21adc163170509960e9832f0a52046c29f81ef21e23a5c3d78193111a1c4c38886730c7620ec31080fb04c905a6224867a82c7081402f807902d204e425d8255065e14a40b14169840a017c25d81390a6614a4305853f02d22232102c05f00ba01e458284bb04090c062878b0c840b081412ac245044d081609c8afd0a4e0c8c0b1417186460004293816b86ee3ea2090c50b1605017e0908bb3024201e402f862f02e22e7202fc12100be01e402e8b05170605ac06341858a1e2eda0b5c5290e82) (ReplayFast.packedGroup 6 0x9cc015805f0a4a14fc44790fb111a43cc05880490086017403290471e0e1c3c586802515f61b5451e40b1808609cc03a802b00ba019406081628093010c13980f48087012403a81bb00860124139802b00ca017c05885250a7e223c44c90fb0f7e4edc5c58111062204360c9863b010102c601580b1066a099c139805f0a4a05bc29f40b184e600ac032832f00be2f240f7810d027a29ca021c04301620124139802b00ca0cbc02f8525165e4d5c7d440b184ce09cc03a802b00be0c4c15e81f5066a099c0b74043809209cc015806500be010c197852503de14fc0868899191e451c645404384e600ac032832f00be04f4021404980ea09cc015805f0a4a019402480b10a12142c401878d0232052401c8397096a03120a4c07504e600ac02f84d107c1046659a80391a422cb2058c04900ea09cc0158065065e017c05882e1029214f438783e126fa11440868b6a816302c402482730056017c08c806482f33ae46b041198a4a14fc44c87bf276e02145c340b184e600ac0328075016203060a4870f208d02c6139802b00ca021459d4049827a01d413f82e30dea0c6c139802b00ca017c8e7804880eb01d4139802b00ba2c2c139802b00be019402e80b100ea0c0423140b18182143405886ef0c4a01d4139802b00ba14e45858b01099e046457f8b09088e178c2a1816d8dd61a6a07ac02b00ba2bd2060c2730056017403a80b10072017c292853f111a43cc23d407581ea01d406082730056019402f83bb082605e40ee40f584e600ac02f85250a7e22643df806500ea030407a93b7171625441028b8881eb2cfc7d28b2e80eb09cc060802b00be019403a8413027a0d5496187fb11fa4d4203ac13d00e9030613980b102da1bbc31280390dfe0c6c0158065065e046c02f849b018203d40e993b70612081c422883b02ae4c7207acb2d01ea2cf20b6c13d04e602c42d780390056019402f816d06aa4b0c3fd88fd03a905b6197849b179207bc0428ac8816309cc015805d00be1494058816d16062c2c57a86b1161905b6058937b02da09cc0158065065e02c402f81b517861ab45c4416d827a02c49bd827300560194058805f0a4a0daa09dc8990f7e4edc57e40b184e600ac02f805d016201945818b0b0ab605b444640b184e600ac02f8065016204ec2858397020a2cd40bcd3b7108a05b68799350827709cc015805f0162019419785250a7e22643df813b276e05360da8b88827709cc015805f00ca0cbc0da8b3c80e74edc6c28072816304f4139802b00ca01d49658355193e02ec12a407584e600ac0328bc906ed012619781ef179204345394043979207bc0868aa080570124268802b00923b2c0218af516160c2403a91e1161901d6585803903e22bea021c02b1d96010c09e8afc808700ac765807500860d9457e802b1d960c045868b0b0e2a10a417e81a480b72c3458487e314d100ae02484d100b608e402480b102760c94015803926ae48d4267870f029a143c209939322722f0416685f2829b0124015813b016201d401c81f303ba2cf459b8b0f01e20fdc77b402b82760c9403a816d029a4e0c422884721ee43ec1e5802b0a1e456466b8bb2829b04ec03a814c82db012402d813d02d9053659e8b2d166e0b0c0a6413b80ea012402d813d027600e41dd81791dee2e0a0bcc13b04ce0cec0b7c897111904ee03a805b027a03065c48b6b01ea2e0a058c23100b70124268805a80eb12ec024405b9d9614e402d402b96f600ac5bb405b81620512021c0490dfe010c14b903d05264ba4177826b04d205bc09d80c1104d0126765805b15ea14a402d8049166a0dd444690f300ea14f45968f0701d7131459b407580b62cd428583331d2e09741bf405b9d96016c09080751d9608dc0b58afc80eb3b2c02d812100ea2bf4765816a80eb016c765812100923b2c584813d14d211342a188930f7a01d419b813d1d962c2c02190f1271e2bea02dc04900b605e410880eb02924b2c38784508423016c0bc8325061208445d681f116e2099c19d928b112e2c7442285688423016c1638179809208dc0bc84c50a7a2e0c6908b6a82f308dc1cb821082930c6c3c686f50efe13b43be876514c213ea02dc52900920c6c02d8309064a05e437a853d058e2eac5b893830eba34844229161174e0b545cd86e9073e052416b87c282f30c941638bad270621148798ed31eb209745b8405b8092016c5d58b81027a02c40bc85090889016e024831b0a16086437a828b170e04f4222833704fe0ccc54084eb09de08bc02d82910f661e2c17b82670cda4dc2145c50b02f204f428583331d2e1c3c91a8b6b1a420b620bcc5291d9614e4145844d0a82224c3de814500eb1bd418d81790f2209fc31280750d360a442eb826704d61d94262873a85171bd4294831b14ea111419b827f09d613bc1178a790522458417b8267111a36548948c708433142c058821197120ccc74b90f10e1e48d45b5404984320124108823914d908461458219009229b459d813d04222cba145cb3f04330124765828b161a29a409e821882d7149c193816a851701249bd85290a7e223c87d828f06222fe43b992310b120a2c09e870d0a5214fc44690f716fe0ccc3d788cb010219b405a86bb17050a2e9bd804905160a3c18882370e1a29d2147ca85027a07cc5c5428ba6f614a429f88990f7e)) (q (ReplayFast.packedGroup 6 0x464004803b012a02f428685710a1a00945ad8b2b08760be205ec467089e2ccc5a48139276e2114879925f0cda12ec21888d70f95025608c80a1001202540a48aff15ea2bdc21d813b187902560508b0080e72e948f08ba2801300ec267803d007604640d284bb0a52046c193851b004a00240c280bd06ba07645da8b3716c225c407e882d022e0b240e98b730116014c42282010226065c039804b012a19d4339826102be19043f540bd804a05bc294811b0612074c9db8845108e43dc879814b1076207c2a2812924be4f2c9a880fb0d9213cc08580bd0cea19cc3928b66830b064c03c4009807a00ec08c81a509760c9c236851b07ca00948ae8009036206e408d8025176e061459b8b61229a074c9db8771108a211c41d881f04f213ca0dccd210e1a143c0ee8b7b03a64edc42287390f9619b49ce41b18a522ca45a68b550a1e04320d2c119007a00ec091c51b0142009457c8af515ee0c1c0e993b7108e207c279815904962bca08cc239007b00f4091803b170e2d141d488fd108606c42a1403d82462e1c08c8529007a2dfc01d8b2f034a13445c441a58a1a00ac0d2403d8076048c5c3803d0363111c0d8403d8246009422e823100790466091811882db14345d04123824600ec01281b902da14345ae81bb0a86133c156416d82da06e6050816b82d605262868b00824700ec06c80250a36048c0a4811b0a520c940dc8b5113022cec5b281d306124e0c422884721ee20ec40f85450252097c02a80bd09e6057413b815904ea076c78041b9864a06e418381bb0692150c422844721e649845a384b709a2064e5a692e316a50526050812302d6136c57a80b115ed048e01d819302da05242878bc10ece00945b2812317664b8c0d3c4d1177d05260dc81a70376150c223814883770c1c1a241a78372069c2a1832527062114223843921e64f2c92f870f0cda475c35d8431099e2e4435a933522322db20dcc325004a0fd4422884d21e6210c2a1844716b612dc2688b6121a62d9a0b6c5290a7e22643df857102d9064e01d80a10326133c57f41938142064c2238b08832702842a188990f7e4ecc57a411981422bf201ecb2f007a2d6204ac11b054a20ec12f81148077046401d92cb014200945bf8b59165e254457e830d023614a429f888f103e064c5a281d3065e07bc94d8055017a12f47f986750ce6098412f872503d202540f34193847200ec96580a102322bf45c38193035702145a24193823200ec965852916fe2cbc0c981a584622c5a0c9c4410c6e14fc44987bd00562e2434d84d70bce2df20b6c325004a4e0c595411982da00ec9658571023105b601d92cb02d500f67138b16807702840b6803d072e149c29f888d21e6064c57e925f066619b41cb8b8109c61aec5c58b83007605320c9c02516b100f601e816d0232048429c85710a164dec59a8193108a4edc11c81668327194c21c90f324be19b401d86bb08624f64205416b814205aa0b6c03d014205b40c98afd06660e5c5c3826d088e2e0c5be81b509ae2e220c9c1210a5210e42b8850b018a2cd42239207171e21140d584d7174e4b8c0824121814204840b5416d804a2d6408cc0a1004a2d7c59582c715f100f608c819302da00941258b2f08da00f47008b1682db150c44c87bf060e4e2c2a188990f7e02840b68af5276e08c457b4119814211740d2839715fa150c44690f324be19b41998b8704da10c49308b83168a1a0c08c8b891cba0f620d2c1930a8622643df80a1060e4e2c09093c515e9064e0128b590a8622643df80a1004a0fd457c416d878e2bca09bcfa3150502860998137014204c425d8082814304cc050816d026e0694267932482db05b40508b330a1a04cc0128b2b003e2cba0b6c13302da0284012819303722dfc5c4850d0e2a411c7658b4483734b8c0cc93c483272d742d98b58814306e40dd8193026e02842248149899e2cc2050c025165604dc0a492e3167a45740508b3e837304cc0dd819303e206e4224813703624b8c0b684cf172d07c60b6819303e2150c44690f32116058a0f8c32726bd06ee09981a5826204dc01284d1034906e6845805c832704cc0988137004a13440d28193089a06e476585430a96058a0dcc02502de0c9c29283092706162c42290f321a63b2c5a941a5a5ca29c20c9cb65177e4b8c5c3416f96564b8c59e416d89a204da0b1c473171103f659b80fd1769054e6ae92e31ac505260998b2e826f0524098802516be2cd453d830d0a4e04dc29a8133170206e41939383108a212c87987db0c3219b47658b4b0b162eac22d91d706c202d45c78449278a038c1f5937a826f052409b8133170104de0a48ba70a4e04c453d8b35004a2d7c0dc832702224e0c5b8884521e6208c9e586190e1e19b415a817f1d962d2c75c81d3026e2eaa0a4cecb0292054c09991ab168a2cbc05a81d30a4e0cc4285853f208e223438788232671054e0a4815302662dac28590f1098a2e220a9c1491d9604c4099850b16d6020c351847e8293149c765805d064e142c1c941199e0e2daa088cf07069a174a07acbc1089a2a12060cbc116aa031c5424075861215a2024c721050d010e0b68dd8805718dc22083690a750096012850b0a12010c03a82730056017c292805d00ca0124268815280931114401878d009202c657e84b5161101262688bd8804b) (q (ReplayFast.packedGroup 6 0x61c585407f8a16112408680090142009402d852902d208d43ee853b17862d545e088910bc61ee42c982cb00df08bc593405b82e22c32020c03d0026043405081bd14d100f6009850b021a0024050804114ee00f464f8aff008708dc048403d804a02845ad8a770012142c5cb8aff172a1b7c294844d0a76223c43d80fb089a14a429d888f1056223487990f700fe0cdc4ac830d11963d6492f80a7016e02e42da87110cde2db43928897045e096c01e8b1880830024009810d0142010c3ca8c9f015e03e406381190242112428585290a76223c43d888d21ee224c08d8013021a0024050802500b60c3406a849b0666232c6ea80ef016e02e407d80a7022a1fac2f7815d02020dbc0378040824302bc09b85a11745046678a85a11601016e02d8113846e01e207ccc9f0f2a10341c240c7804a00245388795062e2a0c1248a6b243e01b60ac82cb2065010e063850b0892004c00480a1004a03e408d852902d214ec446888f112643dc43d8113061a035424d83331196375407780b70172010c5df8b5101f6029c08a87eb045e17bc591815d020201b41b78041811e0102021c4490a1614a429d888d21e6497c7ac85b521ee232c05c830d111e046c19980ef1baa126c449886b02d20024337804302322d4a021c50b0a76223c43d80fb014e1c442f1811500861fac31886408233112416a838f006608bc5924113889214a429d889310d62234879816916ca2d9c03c920d16c208bc16a8b1302170e3c01940f995f211242858b0b1612149c04285e30a762bdc44887b9045e164c1658af2818f0024009810d004a142c293853f11221ee45388a83150202142f18a6f0b2608bc1658a6a81232d1c992867a80ff01845a340138026043403f8091031d030e5b48a7116b6250c57c844901150246086801300fe156c44790fb0012142c08680a1004a0ce40488019150a03065e480b1846e2d52048cb6914e2250c188835880ff131400482490a16002464f823700fe028428585270a7e224c3ed8091023602c45e48b1116921b3c5a340b1861a29f45358a6f14f211d40ac80b08123224c3ed8aff15e62c043678a6880ff0284012807900b729c457c829d16b9009e1fe8b6e80270024285810d0142004c013807f0a4e14fc02d888d111e224c87d886b1f7207ec5e083f304ca2e6415582d5071e08bc019852701f901fe0138013021a0d94292850b0012028400c8b0d0ab62234447889321ee43ec435833301823a5c6ea81fb17322f0407a84a1006608bc07e403380e2179c1de4027898a00243c8831700261cf40868341014214e4013822f006601fc0e780c30de21b9c063878108e21a3c0488068818f235c0ce80c7067e0e2c10e80d70861031e53b8b9515fe4d545a340c38a721dfc061851f0d1d030e3bf936b0a3e11c2048d0cf1fda07dc842407f8f2214e42fe8761002e11c4347936a806700243c88317045e1cf405080250a7245ac0e381cd00fe1e04238868f1e9e429c8328033219d01fe0ab8625061a142c293853f111a223c40f81e903a62d3457b87cb0185009e0048791062e004c08680250a72487c12980270f0211c43478736804f002418b8791098a009c3b092b501221dfa013c62500120c5c3c8810d004a487c00980a1004e0c3428585270a7e2c7c446888f112643dc879881f0f7a29ac5918af312621aa4154869719ae0ccc6ea8f590e3e1c6c3378b1507b2042c250810911ae1c9481f4013821a004c262802506ca1494016c23514e1004e28580090f22043405080250a72044c0d4822f00f2004c238868f015e2be480c8f4f1f2a3fb4197867b2536013c016807f01f2244c0ed4013821a044c0048791062e147c00b877f0eaa0a8c0048791062e147c3bf810d0226005c2fe856b0ada1e041a7822f00f2131439e802f0142009400981cf222617340638119065e0882009d16b038e49dc009801503c209c41818ec71b663a2c0198e54818f2a2c5f780c717d504660128de7067e2d6a089c0090f220c5c0128539243e044c238868f00d23d3c84281b71625044e28f877f0ec2009c589410d827a002207ecb23164e17b458c40b183a6223444784e9103e07a41f3935a800b1434294853f11261ef4447881f061a110c049863703da062c05881eb0d36039c16e83b7000a07ba07dc6df08ee03fc24640d58a721362065c5290af902c622080d522c1022e29487e30cf6167a033c87310f60fc2029c32317c900f6165828880770b2c0e2401987f2156a004c0090142454a004c03b00322dfc28680a115fa002405a93aa80330064050803b15fa00945ac8b2f001202d446587f5103e43ec0658b45007a092c58b403d83a60c340ac935b03d2022c312882d24662e2c7dc8b808033028401d8afd165e00245c380b511961fe441280cb00322d1201dc03d014205ac0509153007600f62948009016a0c9409490f7108a00948ca83f48077002401d80cb0246048201dc5270142002457a80b101962bda004c0a10a720514029803d001200ec5bf850d066613445c481b509762e0a029c0a100122bf201ec0a1007600f4004811915fa11b4293802516b22cbc5a2830d065e12ec5c18d2116d603ec5c48163036a23ec1dd82ed104a20b41c780530862019c336817f255d03ee1f2915d17160eec08640bd89a22cf204ac4d11745002601d84cf007a) (ReplayFast.packedGroup 6 0xae04e8088801313bc04d4005823e11f2001c02d0142001401d810d00122bd4294803d00062cfc0128b2b14da110c2a0888f21f6447c05e4009805a00ec5994003805a0024002803b007a02848e4810d15ea0ccc0208003009e12dc11b80430055013e1908aa508923252001c333007a1a3c00184b7008706d459b4041805a002400280a115ea472425d8b370d062cf201ec50d166500ee01680a1004a2bd459585290076077459f80410afa2cf201dc02d001200140508af52392327c59e8b3b021a29b422684bb0d062cda019cb5300ee2d32016c005099e04340028025005a1db40198b5b00822e5c25281ac806700b4287876d021a00cc29480a1004a010429f888f21f600ec22480c3223e2624045403b94e2447c541402d805a04340198009007629dc5cc8c9f171a1434021403b805a00ec124800880770104012810d007a2da45428bc3164e11242a181591126206401d403d805a04340048025193e00f4224804f16262d74038809301cd013e01e8449000a147400483170f2a1dfc36a8c9f004a487c019804f0a8608dc446889121ee1ee429180171621013e0578b25026e155201ec0090f2a009418b921f14e22a0c0368a6a805b0024016810d006600f45ca8a7726aa08bc5a3403d801200b40868033000a010401e804f150211242a1888d21ee148c1178b50809f111c2a1888d21e614a43418eb9045e12ec5a6403d977e2a0c9aa822f16a500b608680330a5200f40168b950fc629da01ec009000a00940168b5b16322e545cc91c9062e147430b8b97247e49a2016c10d006614a400480050142009429c802d0082185c01e804f00b6016453580fd164614fc22683170a3a178c44987bd0d36189490d912c80b705642f482cb205d013e5df8b250bce05648fa403d8a7245ac9248175232205dc76880110ac24e6425d83a30d1e11c4313402d821a00cc2948009000a00945b2802d088e47245b38543111a43cc25d920d16c100ce01e8009049200ca01ec04f004a028457c805b06022c3488f803d11dd016e08680330012028401283170f2a327c90f80af204e3ddc0ac8af2809f0284585804189a2001201ec0a106020e32019c005099e00240508aff161200cc2238543111a43cc2938eb9045e2bda019c0a1021a016c0048005014200948e483170a3a185c91f8af9161649a45794013a1ee046c19988cb031220ea002c013000a2cd2015caa919360a746404013805600240868013000a08dc2858a6d17922ca2015c033002614a42858005001204340158b3b0a7e22443dc8b3d0dbe1b145368b0f00c208bc594402b800a00aa019c009027a0014285801314da2cec0308b29045e142c1998529161e2cec2268541276a223444990f710d6049c01e803309ae2cc2019c44d006500f625080ea80570094595401785964c52009c0a115ea00160028013001202840128b030056005c01e937b175a2d7c0658bae807b327c9658b9b053a08dc5a54017814200240098005160600ac00b80c5020a11343418ba7098611343418ba726aa2d2c2948b8f042a223444982d510d60e3c019822f1639005e5d5844d00c2150c9da8bad16962234449871510d62e9c11782df05aa2c740858b8e800b004c08680a1000a29ec581937b175e25a4045844909ae2e3a002c013001202843b6802b000a327c11b8b0325962e6c14e8352800b1314004801300560284581802516be14a43b68215111a2eac5d383e126aa00143e583531736066c00b402b8026043453d40138026130c015810d06ca010401e80090142013c03780190a4a0352037c50b01822c32027c525004a01fc00c8a84807b0434015803d0a520104048804f061a142c00480a701ea2f041328bc30a822d5436f88910f721b1403740a78fc615ec5df40918056010401e8529021a0a6a03fcac50d622b0a027c025005900f6015810d0142016a015c02b00260434027807f0012327c05787950a162f2411b8b4905a600f203fc10d005601fc39e80c680ff043400984d71505013e0868013005602440048c9f015e1e541d2850b014201fc78a8dd3014e1b7c2618b0112522c14292847508063db47c48f6f1de648541b980ff0596013c1eb8668814f028426b8b0a8123002464f87950a160284012809114e22f240894091815e00945458f1517ce00f623084431f2900ae0208013014200ac5848529177e0dd444690f3241a0b7c5d9402b804a02840048041007a00ac285844d012214a42a0888d111e207c43d80b101f643cc87b811b089a0c3419993b527aa029c6ea88cb241a052c38887130cde015405b81150fd617bc320808f0e5102c601e850b0122018422685290a8201045a9888d21ee00940508009021a004c01583170a724ed46ea82df176a128490d822f164a056490f903f078a01a2048c03d004a028400480410056142c585809106fa2bda048c44d0dbe149c6ec88910f721b141178af280572d942858af916ce00ac0308078805700ac1178b1280571134294854111261ef418b802b218a2d743128ed4807b0434020807f00262a0c2948375111a43cc01e920d14f901fe08680a114d1010626b8012807b0b7c44640138026028401e8041172e496c57f85290af62e62020c041002600f4285810d0012112403f80910a5205a406a87dd016103560128b690d622d9a048c0a1161a)))) (q (q (ReplayFast.packedGroup 6 0x1600081068007000414c8c8c800300e400280010452000a002c12b0003006401980050002126c2688060800b0064006813300060004042849b0002059c0028001001a01745a2801f00c100160198005007600b40068001014200f402e804316aa2d442878040808700045a2402d80020644016403b807600040b3800d00ba2d14020c527064e139201dc00116a100b62938001001a01745a2832709ca2d4200cc03900fd0016000803914dd0006019800501b20cc4293800d00ba00b400182270002143c00c837d007600943d2938d09fe49c442284390892110c36b86e10c4a1c7c87987890ce6217c459860d12c2256495b896880770014006805d01b2000c1138001094a2e2400c809a800303640018227001a0cc4293805d00020f6c01d83070b1600940888845109a43cc42187870ace156c387804308b60e6c32b823f00820ad468d92c71a29010e0408baa80770004001800d00760e6c5c5403b800600ec01e83bb06fa351a01ec5390b0500ee1cb837d170d000606c80030002089c293800d00ba00ec183858b004a4b8c42688430aa6156c01e8059012a054c00f8d64807b000c0518226807703640018227066200ec5c3803d16fe2e2c28682bf029900f6006803b170e036400182270662149c1cb8091036a22345c490f30f0e3c1c3878b6b067a46ac3dd80d1056a08fc0d18561072e2dfc5c58b810caa1e3423a85eb0daa01ca01dc08716fd00160068537023e000c01e804f00be022c01d845b0cae010c1af83831e3e00bc002403b8072003402e8527061e00ea027c3310072000c1138355036a0034293805d00be0c1c2c58079150100f601c83550006003402e803d0112017c75e88990f7e013c11f8a6a811700e40018227001a017400c8a7a8113003402e830f0072149c01d80a6807b0cc401c8003044e0d540da800d00ba00f403cc03906aa000c541805f150a007e3c686550cb617ac37380f7029e17dc3618439003d017e01c8a74807b00e4293800d00ba029c183803b8b162a02019c133001b00e40064013993e0512006c00d000614e41218144801b00345848013001a2bdc226842707510096183821e802729a4006c00d007600f41978013004a148c3fd88fd21a6069c29190f7111a156c5d540259502004e006803b013a00ec197803d004a0c640098d2106aa06d453991a91505004e01e803b0a523ae447e88430ab629ea006c05f16a201fc009805f001a00cc1f2832d005a1134690833300f214a408d854126de1e2c27287b3111a02dc33790f71baa1274274881d03ae2d545a18b45061e0cd406740338066004c02f800d089a1a0c0018fc716a500ce009805f001a00cc042c07916aa00645a5403382ce000c226833300f214a4272849b168a050c019405f801a004c29187fb11fa4d5402f850f018a0206001822703aa3f1c5e0405f9792004e5378a8106aa0212006c5290236022c006805f00f20d44009876d0a1e0c3c1b28541111e43ec3b887730dc21b5c199936f0f6603bc2da861b010219042d385f080272d240458b4d0aa6223487b8dd506a20ccc286878b0f664dbc2da871b093a02dc05c8079016202240098b54816314342b840138a1a0ccc0da801323922d4a009c02d023614342948553111a48541ea90f71baa0424447887b00f22d2c49e8012811300b42868333036a32fc268811b0a1a14a42a9888d242a0f5487b8dd50212223c43d8079140232e4009c17b0916100c080827b0506004a02fc08b0a461fec47e90f7111a02ec1ca852926aa1f3c6b387150ab635bc2688178801b29bc05880bd00be029c00680850111017e29480bf157a017c57040bf8a1a021c2b88ac0817b2bbc0438ae28163022c53e80b106a21a0a058c355065e022c0da8a7c814f2b4c5678087155d028e0b68ef6813b148c226913a813713445c040918116020c2ad854115a2110c699408b8002000a029c32500a502265d08a8116a20e54584407f844e000a03dc097056901de04b925280e7223c43d848906da053c07b815516f901be28f853700db0474096404980921b32032c2e7058901860c28b4480bf0c1c2c5405ba1ee43cc3e588cb0a06497a02cd37f25960afc0cc404f860e47ca01cc039048a000a01cc13d00722e1c02c83bb009e06aa02cc003009e2d1404380bf16fd00e602c8131161200e402d8bc10a1e15c202dc05902622c2401c80030ae2143405f8ba080b300e418380590a5215c4287805b009e162c5aa405b807201642b883070006013c2868529017e162c5a4405980b2016c098830080b701640018131017e052202cc039009e000c02c813115ee2c3419181730fa64b7c58086250dc6028a02cc039009e0c1c02c84410a4e15dc0988af680b3000c05f8131160100e602c83250072016c3568bc080b72d9400180bf17421434027803d00b606d45df405b809e00f4690853d16ed00e602d803900b2013c03c8003064a017c268807322a208f431287d3164e2f0c166826280bf4dec042403980b200e402dc04f010e01e201cc003017e2d740278079007a0ea469088fd16de210c01c855b173501660988b0915f2013c01e803b0a4a0c8c02c83010dca2c3202cc04f0076000c05f80871601013e11580028087116c03d400989ee0022002c537000901068458224805b078c016403d84e6017a01dc27300c9) (ReplayFast.packedGroup 6 0x47c078819b083a084a08fc0970546093a071c04d0d2a01da05ac1170f1a041c03386f1009a0b9c172831700ef025c03b82b1032a093a033c0990f1a03dc361843911d614f4200878f0ef64aec27584ef0a12135c0408093060a13149e78437016a038c3ec87db109603bc0458039010e00ec193834306da3be41408066822f02643c680f70d86045c200877b05d215e208bc099022e13bc31182f705e21d54159411d826603bc068807f019601c429582a0822f02643c683cd225903de3c68107013217fc2fb8609009a03dc3c681fe820f1b9c11d84ed0ef503de127833b03be188c277877b225a1d4c5f040998d4e1e34350809901ee4aea04cc78d0d42026411f823309aa1db434480030cda03dc0238007098a020c3bd877d0eca13ac17382e50e1e0514747812f02fe02d408b811d041e041a08ed1870085045e41288fb1f0902663b6868909aa000c350878d000e045c127809904361df417392ce822f1db434484d500061e3400385eb0bc21d542758145067a0ad4111812e82230fbc1f68fe681ef1b9c37880f681331bc404c40f18bee1cac33f819b0ba903be01e80ef09aa2e5a077c03d027e29dc0a08b7d01de2e5408b813515fe4d545a3811111fe1efc1a580f105862c649458b6c822303bc5ca803d026a2bfc09f8a7726aa2d1c297814116fa045c90e870f0e2e48d45b640ef807a04d457f814116fa0c940778b9921b602449c1884521e648340884117807a05045be8b5b25c6044625f8b9081df03bc5be8141007903be07784bf007903be5c892710e2a2e5c26a803c81cb03bc09e80e481df03bc121810e81df04f4040406f96ce2eb43718bc280270c2c18880a2800703f40a6805f002601bc0018243029a00140778039060e022a077c14d000a00e402f814d01fa004c0378003000a01fc088822d0086022c07a80d9077e04b442290f704b21c8409d80ca800701fc00181170121000e00287670f2a0c5c11b80b3243e18b41a78003033e068400d801d0ada15ac35740038126036405780031ee2060407a4003800606047bc81b71dd1000e00180ee80df017c0a680fd002601bc64f930680df327c06c839b2116093a009c0fd029a017c0a78013023e03641cd853700de047494086ab006d004e0a680d900be03f4009814f829e053402f8249260d024e06c8092829f053406c805f000a054c01d80f500720aec11f85d3015e024400f88471b7a0c540a741538266022a0a7c2330085053607e80070101024e00f8093014d052e188815b0c7607a20a1c02d028631f20a4c56506cd050e3b6802d18da1b8c61b400d8a2e0f6c006413b802e020a08bd24703c64cfa049c081012600ea08ac5b9235d011e193833100c1007e0498090802f04c425f802b0266131409884bf008e130c25d801f007a020408a813b01160214043803b0072045c1b68511087e1b7c42388491df21ee40498017012208fc03f413b8ece04c429a811f07b6116c1cd851f095a0474217413999f60aec68c401f8f3a007a037c39b00dd04b61838347106216a2091c1230c4e0744142412b895e0f0492641298a5e4862093c4ad26a5048e3138123076a0e9c79f41239e6a0ebc84b4021827e0082089c13f150103b628c8454817b20942dd40b7816e001c05e409181da2bd409a809081db024407684d5167903b60768b2f02262cac09192e3166d048e25f80908227024425f8091166e044c09f8a6c822703b459783250e2a434c69087cf11fe2cb405d87bf165203c41f140ed82820242028c23700a102ce0218357046e044a052c51723ed01461ab810e808f022c015803905920212015c00501010086010800702420c9c07e803b1d520f0c122805e8043008407680b280530c2c8ad4021814a1174014802103f215bc07681be804300a4120822b048a08f40528d9f08ba001c07681bf245a1e7c0e48020805308ac11e8d9f048a029422e8051081e07240148e3900fd00a6015800f08ba0294028856f09da103c8a88709008e0e7499b802880a308ac1228050816709041158245047a029422e80070e0e22f42188e6f1c561e7c8e280b303f206bc010c02100fd03ae07582c100f1048609e808a8237001c07e41198262032a000c00125dd003e000800e800f000400341158002163a005c0010015044e00091a0821f0004087411180021f32086c0011001042e0008d688213000496b4107800231fa082c00119b504060008d7e81ff00046b640fd80022ef207dc0011ad503e60008cb081eb00045ba40ef80023392075c0011a2d039e0008d2481ab00046af40d180022ec2067c0011aed032e0008b06818f000460140c580022fea061c0011a6d03060008d42817f000467c40bd80022a9a05cc001191902de0008ca4816300045ed40a780023262051c001192502860008c26813b000460e409b8002313a04ac00118f102460008b38811700045c24089800225e2043c001175102160008bba8103000453f407f80022c8203cc00118c501ce0008cc880c3000465e405f80022ee202ec00118210166000813f1a89013e3b4876b0099009e06c8026808700045a74041800204fc007403d80022e4a01dc001173d00e60008b62806700cc5f486d917e100ce36d83fe803f000400f402d805a31bc36d8c32805b1b6436f8c38803f070c91340198a264562006c5310a0d)) (q (ReplayFast.packedGroup 6 0x47c21c813f14f2166c2cb80a4807f429c7a7812d219d00ee01f803b023a045c795403fa0ea3ca4096908080773c9408390768073405c08e9008800304fc0004035806a04240898f3a806b3d1408e909c802f005c85c8f4b021e428a015c117025a3d2a012c71521a63c743a3402180d234d401f8f32802f005c84c81131e6d005e08e8020800f001c01c80010055001e1398041002e009402f803d01fa001c04593af108e43ec7dc812e802f001c045808525c6034400b80070289009601a8025010100d61398040804b00d4003808b002e3b2c0688043004a21148799316806b4c1c003c03502660014003808100be032c9aa80b2806b04f402881a901fa00d401d8042806b04cc0158039000a017c07280910c6a032c086832f03a600d447b926080a30014072813d00a20202026cf4f021e42f2023c27d101500ee117807e80633ce40848f428053429485d810f1e9900867a081091e95007e290809680331c543908c468027186c02b85b904121f82007cf532196044c85f4005849a00140a08080800b0504002400b81ba038477a4005816600140e98018800b00140058013026602cc00780190112032c05d832f061e013414a88cb011e0234130825f0fea1fe440f8825029607a4105862b0305006612180908027092403f400f849201fc121800b02b20242005c24d005600e2002c005193e03f2002c13302820014121800b003e0934057921b1eee092411b8243049a02bc005801f00fe00ac40d8175106a035c00780711dd23bac0d98eee801f09340158243015e118426b807700720b2c0424005800a09240a0807e800b050412180050122056401c400b8016090c1248141000a029c03c80bf02b20c340498133009a031a005c1410165000e54681231809000600380fd00b20484009800b000e00840988003001e000400c810b0c7e092c03c851501f5006609081310032003e00181210682004c0038021047208c408586670f4601fc0a6908c8007003c001812104ce004c0058485000e0084014823904624884018828d00be042c06a807f09ae23b407783a30f7a1a6c34984390cda02b2014c059002600a431f803a8053048409880198002117c00540038232002c02980590052000c045811b00be0cbc00c400380b200a402980130496022c3448003008e13e407540478d12000c066803a8053016409280530026002c0238689049608e400180a100c2000403980f90a260b0431f8028808f016409280530016001c02f80470462041403080010031011e00980070042199c085805f00b2014c00580d900b603b4061809b0a260c443b988ed0f7a017426b8099008d017604d805f090a03043d186d90bca439c9a790dc80b7014c07880210026001c085805f00b2002c192805b01fe039c04a82c11e262114425887d0f7a017408084a70bca431406786930192026202ec013000e0084333810b0016121400784d7258201b483c405b824a121400380f700fe0b0407a40538026002c003802101b2091c059824d00be04c4065832f00a602dc053809d017206043389261025202f447d405380a6144c04f405381ce0ca404a4013800e03f4029805f0472010c029805f0472092c12680210262022c009846d06460d2442280910196074c152805b01e90166010809080a7008402c80530c6a04f4051405380a6002c289802102761dcc47290f300b204f4098926101890166029800b0a260084191805880a7002c28980210166014c09880b10c6a031419384fe80a70084005851300a60c9402cd1590121014e059808a808f03bc34d400b8016092c02f8131048e08c400380210086011c02c805d00a64d5c1a4884521e64982023c00b048e022c005824b00be04c411880010042010c04883110692456442284db118d002e0438021025e002c12680f300fe08e401d80470122001c07e923111e21efc0458075010903ce28d800f0042105c079922c8017051c05984cf000e01fc3d1861700164224045814d859a02120a3c203027a03c209dc311012104be268808681df179c077412d876e03ba038c07101dd048e21f80ee823f112c077411d876a03ba08bc3b301dd04561d880ee82270ebc0774111875a03ba087c3ab01dd04261d380ee820f0ee407740e3879e038a004c5050011015e02b811481db016456b409781da025a027c04f028d040e7f481111ed503de00981092222035602f86f902161a3406a40f184a2008412b40e9821e0202071c4cb092d02d6089805e80ef1d2403b930f1ec9026621e80ee812f001c015407d841a29f203dca99153e2a4c1bc8a9c80ef037c06e8eea80cf0f4c033406d86da03ba028c05104a50136251935a806f436c235865301d21e4c01b85190a6201b201ec76d0d1200f426a8002807b1354026803d0c9a190c04b86b30d72472432984c509ae4b9c15a88d700cf048c077404d800e051401e8655000e190c326833d00f61eec03e81950336093a01ec0990f1a01dc033865b020e178427792bd009a17dc36190db0bd6399408184c509ae01ec46b833f007901de04c878d000e11bc3c787610d85019e3c681070132019c64f87d726320b9c17282e907ba01dc02640678f1a026407b86c3087202d489685190102019c059824909ae131408e40678f1a02d48968519022e041c03386f1009a026407b86c301c6) (q (ReplayFast.packedGroup 6 0x164001801b011e01fc0428005000e01ac00793dc800f01fc20a809f0a9a4b0402840058e6a0124014400380fe016400c8003000a1cd40404005800a018c0078059011e006c00e800100a601e404280071b02000c00c88d700fe0ad42c280bb0b9e494402e8507016621642118009239e1b0c03792ab005608fc0fc80710049001e03f8a8280070064007805900ba1714002800101160214029808900c6012c00888d70036023c03f8689150601dc35986a700b6000c0488007009e007c896927315da469c2c281a90016048c01680131f26011c7bd400b815634ea001c08300fe002c01392f10c2a08fc09b8f950006048c6908d18804f1acc03f8069174601bc09180610f0600f2005c07f056a16140a48aed1146473c037800a800b000402c88d50746173c00c807300a6016446a9163000a020c1d185cf0032003c02e88d7003601fc3618039056a005c01d829f00fa34640fc802702463e5200cc05911ae023c03f800f070e2a54000809b105a00441b288d5025601d400bc1cf1c720ad400c400f80b201fc047801b0002011400884e7264e195c00788d7002e01b4212823f1c722c9200bc657152a01b2007c001008a4c9c008808f0036014c019807f002e003c0378293152a00d200bc07f239a4cac033823f234d003e00b8425001d011602c808f00360004029803300fe01140268409152a107c361829322c60146037800f801e014408a81111e9501467a081072171013603f806711ae0e8c2e78092808b0164047805321fa017a01bc07f00d201bc00b403381220264057402d8246040a012c2b902863f7482b901f1f36435c7af90b100aa05f2005c03d039a1acc11f800b00b6014402680df1de1006e0468053010a01640478057003600dc46b8045005a171446a804f0002139c167808b0106009415a80330e2a43b2027c6b30ef500ce39e803305264bc40e6861480671cf455f87790e2a01dc06d8123014d009602c800100360234047805700a600dc01688d509ce1714167804511ae022c041808501121cf40a48e1b11464f3c398826f23020abc3bf91cf063e009455f8779006614b403b82c907be08fc64180d30246329a012c5d7004900b6022801b011a0164047805700a600dc05b88d70002022c041808500f21cf404a85cf0292386c9e7873107464f7c3bf91cf0ae6018c273804f08461b0c77d81f9047e38e403d802d2162437c08b83de808b006c0468059011e015c0298037016e022c000804500b21cf45f98095811a02dc02c88d70e7a024e15a8081809201ca022c08315da1c5486c90b3023a3d8201bc035092e01aa00dc08500f2014c044808b00ae0164000808d011e006c04a8097006a024c212806a803700dc041873d008a4cac1d1801b0022473404d80a90cae0292022c0450bea029432b9327074623542e78690808b00bc46b873d002a4f7c39a87151dc9007e00f80a2802b02040228407237602d400a8011024d02fe011803e817b047408b8f5681770bec17a855e817301e42164031806243347aa8113218102d61fd92e6815b014c0354039815a00e40968107200d024e34080d680d7024c05a806b02263d5a049d0cf217a04547a74087873200c41bd806b822202d202dc06b00ae014c02d406b80ae014c7ad806b023a014c86a406d8102021c8fb406b80d601b405c8093010e02941ed807901021774256804481733aec741859b02a1024e05b8053215d01b603680531eb501b6036810700d602dc02b8eab012612a4006409380d602dc02b8eab008a123c006404581260034022838b0aca15843148482816f023c02c838680db041c02b90a0806301b47a18107217500a60148031023a044c84d40b5a186041c7a240b380b201fc39840b18b820082034c7610cd5004e03483e91f6e408c0099038815b3c2478281171e1500ae7a9802b1e6d02ae09c80a785920702005c06900163dd201ecf671fa2038477e4007807a001a052c0a5000d028e8978006814347c4003409f81c6001a01bc037000d02768a78006801b0034003409b8bb6001a04cc433000d025e0c68006812b0bcc0034093880a001a048d0db000d023e2658006811b134c003408b8282001a044c135000d021e22c8006810b152400340818a2e001a03fc4d5000d01e62a3800680e701cc03c8f4d022e3d5203cc12d023a433203ac00707b6145c00a838100f236bc6d8807480f3001c1ed851700f23b0c762807480f3001c1ed84590a2e041c7588eb300eb049c0064073a1523ce408390a480db044408a8f4c80c3048c776405f91aa00d202bc54f000d008e011805714f1017689b80068043185c010860e80b73d6c86a8113218d016625f800680af02640118a808087185c010911c806b00d4021403da1b600f409b404188ca001a011c11f02462e82010c6010042014c000854f01d1008602986010042000407440218b3616642ce804100d206a4010908320ea3ffc0118fe48043166c2cc859d008201a42bf81a90002072c0108057042e059413e8fea80af1674020859b0042165c05280530c0a06a43ff880722060adc7a7804320ca0b4480c90d925461ed400d801100c602ac1ef40538aa2001a028cf91009b07940484043809a429a011c4870045010602086010c0a010c5d081230169010e2cb859b0872180402080a500bd010600386050132) (ReplayFast.packedGroup 4 0x234001807f011e0164029800100ae001402180090b9e0e8c008800b000e4b341c580a5017d001e001807f00b202340178053000a002402b808f000e235c021800127be003405b80be8017000c03f8059011a00bc0298085000a002404780070016173c1d1801111ae46ec00793df001a2324059400fa59a4e5c330866303fa0172005c5cf0016216404e82eb063a4f3c00685948017173c89680a1279e448a004c08d00ae000c03f8005008602b2002c057011a000c03f802f011e0164005800f016200140048028801f015c03c807300620e1c00a8ec31d62041c6d7400b811601640008083011a023c005800f002e000c02c808f011a022c017805300f2000402b80830016003c01f88d7056a01fc0118017007200ec00c80130e8602f4855401791ae01fc54a80168033235c14f82a7007638f400a40139596047c693400f8016022c02c80010106015c029808d010d002e02b8053011a000c03f80b1000a00d4004c097013d001e258801d24a100162e2802080070234020808500f2014c02c80050006006c047807f000e1acc353800902c210c404f9133006e161415a82670d95002689680a115da0192003c08500a6000c00d808f001e019c00383db08221a8405c400580a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34637 : (runProg 6 (evenMask 217) (s34637,get4 s34637 0) p34637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h63 h64 h76 h78 h80 h88 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R (R Z7351 u75 75) u92 92),(R u1 Z3 1)⟩,⟨Z1146,Z4377,Z1146,Z1146⟩,⟨Z1963,Z5278,Z1963,Z1963⟩,⟨Z2667,(R Z6214 u74 74),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R Z7706 u92 92),(R u1 Z207 1)⟩,⟨Z1323,(R (R Z4764 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2823 103),Z6550,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z479,Z3962,Z479,Z479⟩,⟨(R u93 Z1498 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z5644,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2992,(R (R (R Z6753 u68 68) u74 74) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z941,(R (R Z4173 u14 14) u78 78),Z941,Z941⟩,⟨Z1756,(R (R Z5141 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z5954 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3208,(R Z6984 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,(R Z7490 u92 92),(R u65 Z27 65)⟩,⟨Z1186,Z4492,Z1186,Z1186⟩,⟨(R u103 Z2013 103),Z5329,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2713 113),(R Z6284 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3771,Z7743,Z283⟩,⟨Z1374,Z4801,Z1374,Z1374⟩,⟨Z2209,Z5499,Z2209,Z2209⟩,⟨(R u88 Z2870 88),(R Z6598 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4030,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5083 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2381 u78 78),Z5698,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u63 Z3018 63),(R Z6813 u68 68),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z984,Z4206,Z984,Z984⟩,⟨(R u103 Z1809 103),(R (R Z5161 u14 14) u78 78),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),(R Z6000 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3315 u127 127),(R (R Z7057 u75 75) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨Z61,Z3595,Z7540,Z61⟩,⟨(R u88 Z1241 88),Z4574,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2044,Z5357,Z2044,Z2044⟩,⟨Z2757,Z6412,Z2757,Z2757⟩⟩,⟨⟨(R Z322 u39 39),Z3825,Z7785,(R Z322 u39 39)⟩,⟨Z1418,Z4834,Z1418,Z1418⟩,⟨(R u108 Z2276 108),Z5542,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u88 Z2886 88),Z6664,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4136 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1606,(R (R Z5102 u14 14) u78 78),Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u64 64),Z5741,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3056,(R Z6853 u68 68),Z3056,Z3056⟩⟩,⟨⟨(R Z1011 u24 24),Z4256,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u108 Z1846 108),(R (R Z5188 u14 14) u78 78),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2602 113),Z6064,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3341,Z7099,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z7583 u92 92),(R u65 Z126 65)⟩,⟨(R u29 Z1261 29),Z4696,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2062 103),Z5384,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2781,(R Z6510 u92 92),Z2781,Z2781⟩⟩,⟨⟨Z366,Z3866,(R Z7842 u64 64),Z366⟩,⟨(R u29 Z1477 29),Z4872,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z5589,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2964,(R Z6706 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z904,(R (R Z4153 u14 14) u78 78),Z904,Z904⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5121 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z5798,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u108 Z3092 108),(R (R Z6883 u64 64) u68 68),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z1091,Z4308,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5230,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2644,(R Z6125 u92 92),Z2644,Z2644⟩,⟨Z3413,(R Z7207 u74 74),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3496,(R Z7356 u75 75),(R u1 Z10 1)⟩,⟨Z1167,Z4384,Z1167,Z1167⟩,⟨Z1969,Z5296,Z1969,Z1969⟩,⟨Z2672,(R Z6228 u74 74),Z2672,Z2672⟩⟩,⟨⟨Z244,Z3735,(R (R Z7722 u64 64) u92 92),Z244⟩,⟨Z1329,Z4770,Z1329,Z1329⟩,⟨(R Z2157 u44 44),Z5441,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2840,Z6564,Z2840,Z2840⟩⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,⟨(R u29 Z1502 29),(R (R Z5069 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z5656,Z2329,Z2329⟩,⟨Z2996,(R (R Z6771 u68 68) u75 75),Z2996,Z2996⟩⟩,⟨⟨Z957,(R (R Z4177 u14 14) u78 78),Z957,Z957⟩,⟨Z1761,(R (R Z5145 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R (R Z5964 u68 68) u74 74),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6991 u64 64) u92 92),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R Z7500 u64 64),(R u65 Z34 65)⟩,⟨(R u88 Z1229 88),Z4504,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2021 103),Z5336,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2742,Z6352,Z2742,Z2742⟩⟩,⟨⟨(R Z294 u78 78),Z3793,Z7757,(R Z294 u78 78)⟩,⟨Z1382,Z4810,Z1382,Z1382⟩,⟨(R u108 Z2217 108),Z5516,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2874,Z6610,Z2874,Z2874⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4121 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5088 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z5705,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3033,(R (R Z6831 u68 68) u92 92),Z3033,Z3033⟩⟩,⟨⟨Z989,Z4218,Z989,Z989⟩,⟨Z1821,(R (R Z5173 u14 14) u78 78),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z6012 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3319,(R Z7062 u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3616,Z7544,(R (R Z87 u68 68) u74 74)⟩,⟨(R u88 Z1245 88),Z4602,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2048,Z5361,Z2048,Z2048⟩,⟨Z2768,Z6428,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z335 103),Z3830,(R Z7796 u64 64),(R u103 Z335 103)⟩,⟨Z1426,Z4845,Z1426,Z1426⟩,⟨(R u108 Z2280 108),Z5554,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u49 Z2908 49),(R Z6672 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4140 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5106 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5750,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3074 u64 64),(R Z6858 u68 68),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1019,Z4270,Z1019,Z1019⟩,⟨(R u108 Z1852 108),Z5197,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2612 113),Z6078,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3357,(R Z7122 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z147,Z3651,(R Z7622 u64 64),Z147⟩,⟨(R u93 Z1286 93),(R (R Z4751 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z5388,Z2068,Z2068⟩,⟨Z2785,(R Z6520 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z381 80),Z3875,(R Z7848 u64 64),(R u80 Z381 80)⟩,⟨(R u93 Z1486 93),Z4886,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5598,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2976,(R Z6718 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z921,(R (R Z4161 u14 14) u78 78),Z921,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5125 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z5807,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6906 u74 74) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1117 u24 24),Z4324,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1936,Z5240,Z1936,Z1936⟩,⟨Z2648,Z6148,Z2648,Z2648⟩,⟨Z3422,(R Z7267 u74 74),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7366 u75 75),(R u65 Z19 65)⟩,⟨(R Z1172 u24 24),Z4409,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,Z5305,Z1974,Z1974⟩,⟨Z2676,(R (R Z6249 u75 75) u92 92),Z2676,Z2676⟩⟩,⟨⟨Z260,Z3760,(R (R Z7731 u64 64) u92 92),Z260⟩,⟨(R (R Z1356 u74 74) u92 92),Z4787,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨Z2170,Z5458,Z2170,Z2170⟩,⟨Z2852,Z6572,Z2852,Z2852⟩⟩,⟨⟨(R Z534 u12 12),Z3996,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5074 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z5668,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 Z3000 63),(R (R Z6795 u68 68) u92 92),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z967,(R (R Z4182 u14 14) u78 78),Z967,Z967⟩,⟨(R Z1787 u39 39),(R (R Z5151 u14 14) u78 78),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2531 49),(R Z5978 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3303,Z7013,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7517 u92 92),(R u1 Z38 1)⟩,⟨(R u88 Z1233 88),Z4518,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u103 Z2026 103),Z5343,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2747,Z6380,Z2747,Z2747⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R Z7767 u64 64),(R Z298 u78 78)⟩,⟨(R Z1408 u92 92),Z4816,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2229,Z5527,Z2229,Z2229⟩,⟨Z2878,Z6622,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4125 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5092 u14 14) u78 78),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5714,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3046 u127 127),(R Z6839 u68 68),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z997,Z4232,Z997,Z997⟩,⟨Z1828,(R (R Z5178 u14 14) u78 78),Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R Z6024 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3325,(R Z7066 u75 75),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7559,(R u1 Z91 1)⟩,⟨(R u88 Z1249 88),Z4652,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2053 u39 39),Z5370,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2773,Z6440,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z344 103),Z3849,Z7808,(R u103 Z344 103)⟩,⟨(R Z1437 u12 12),Z4852,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5569,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u113 Z2933 113),Z6682,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4145 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1641 88),(R (R Z5111 u14 14) u78 78),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5779,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3079,(R Z6869 u68 68),Z3079,Z3079⟩⟩,⟨⟨Z1042,Z4280,Z1042,Z1042⟩,⟨(R u108 Z1861 108),Z5204,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2616 113),Z6092,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3382,Z7149,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z160,Z3668,(R Z7632 u64 64),Z160⟩,⟨Z1304,(R (R Z4755 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2082,Z5403,Z2082,Z2082⟩,⟨(R u63 Z2796 63),(R (R Z6530 u64 64) u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u88 Z389 88),Z3879,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1490 93),Z4901,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z5606,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2983,(R Z6728 u68 68),Z2983,Z2983⟩⟩,⟨⟨Z926,(R (R Z4165 u14 14) u78 78),Z926,Z926⟩,⟨Z1729,(R (R Z5131 u14 14) u78 78),Z1729,Z1729⟩,⟨(R u113 Z2514 113),Z5844,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6946,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u88 Z1122 88),Z4334,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1946,Z5245,Z1946,Z1946⟩,⟨Z2652,(R Z6168 u64 64),Z2652,Z2652⟩,⟨Z3430,(R (R Z7292 u64 64) u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R (R Z7376 u64 64) u75 75),(R u65 Z23 65)⟩,⟨(R u88 Z1180 88),Z4444,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2008 103),Z5318,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2680,(R Z6272 u75 75),Z2680,Z2680⟩⟩,⟨⟨(R Z269 u14 14),Z3764,Z7738,(R Z269 u14 14)⟩,⟨Z1360,Z4792,Z1360,Z1360⟩,⟨(R Z2187 u74 74),Z5476,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6584,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z618,Z4012,Z618,Z618⟩,⟨(R u93 Z1531 93),(R (R Z5078 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z5677,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3009,(R (R Z6805 u64 64) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z979,Z4196,Z979,Z979⟩,⟨(R u103 Z1796 103),(R (R Z5155 u14 14) u78 78),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3311 u127 127),(R Z7030 u64 64),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3586,Z7527,(R u1 Z42 1)⟩,⟨(R u88 Z1237 88),Z4556,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2030,Z5350,Z2030,Z2030⟩,⟨Z2751,(R Z6398 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z305,Z3820,Z7773,Z305⟩,⟨(R Z1412 u75 75),Z4824,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 Z2271 108),Z5535,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u88 Z2882 88),Z6654,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4131 u14 14) u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1582 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z5721,Z2435,Z2435⟩,⟨(R Z3050 u127 127),(R Z6846 u68 68),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z1004,Z4244,Z1004,Z1004⟩,⟨Z1837,(R (R Z5183 u14 14) u78 78),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6036 u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3333,Z7087,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R Z7566 u64 64),(R u1 Z101 1)⟩,⟨(R u88 Z1253 88),Z4680,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u103 Z2058 103),Z5378,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2777,(R Z6496 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z353,Z3857,(R Z7817 u64 64),Z353⟩,⟨(R u29 Z1470 29),Z4859,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2289 108),Z5578,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2958,Z6692,Z2958,Z2958⟩⟩,⟨⟨Z894,(R (R Z4149 u14 14) u78 78),Z894,Z894⟩,⟨Z1659,(R (R Z5116 u14 14) u78 78),Z1659,Z1659⟩,⟨(R u49 Z2498 49),Z5784,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u108 Z3084 108),(R Z6876 u68 68),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R u93 Z1070 93),Z4298,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1894 u39 39),Z5215,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2639,(R Z6106 u75 75),Z2639,Z2639⟩,⟨Z3393,Z7165,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3691,(R Z7692 u92 92),(R Z165 u12 12)⟩,⟨Z1316,(R (R Z4759 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z5410,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2816 103),Z6538,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),(R (R Z5060 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z5620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2988,(R (R Z6737 u68 68) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z932,(R (R Z4169 u14 14) u78 78),Z932,Z932⟩,⟨Z1749,(R (R Z5135 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z5857,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3199,(R Z6960 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u88 Z1134 88),Z4356,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1951,Z5262,Z1951,Z1951⟩,⟨Z2660,(R Z6196 u74 74),Z2660,Z2660⟩,⟨Z3464,(R Z7324 u75 75),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R (R (R Z7352 u64 64) u75 75) u92 92),(R u1 Z4 1)⟩,⟨Z1148,Z4378,Z1148,Z1148⟩,⟨Z1964,Z5280,Z1964,Z1964⟩,⟨Z2669,(R Z6216 u74 74),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R Z7709 u92 92),(R u65 Z221 65)⟩,⟨Z1326,(R (R Z4765 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2133,Z5432,Z2133,Z2133⟩,⟨(R u103 Z2829 103),Z6552,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z3978 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1499 93),(R (R Z5066 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z5645,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2993,(R (R Z6766 u68 68) u75 75),Z2993,Z2993⟩⟩,⟨⟨Z942,(R (R Z4174 u14 14) u78 78),Z942,Z942⟩,⟨Z1757,(R (R Z5142 u14 14) u78 78),Z1757,Z1757⟩,⟨(R u49 Z2524 49),(R Z5956 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R Z6986 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7491,(R u65 Z29 65)⟩,⟨Z1193,Z4494,Z1193,Z1193⟩,⟨(R u103 Z2015 103),Z5330,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,(R Z6288 u75 75),Z2731,Z2731⟩⟩,⟨⟨Z286,Z3773,Z7745,Z286⟩,⟨Z1375,Z4803,Z1375,Z1375⟩,⟨(R Z2210 u44 44),Z5500,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2871,(R Z6600 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4036,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5084 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z5699,Z2382,Z2382⟩,⟨Z3023,(R (R Z6817 u64 64) u68 68),Z3023,Z3023⟩⟩,⟨⟨Z985,Z4210,Z985,Z985⟩,⟨Z1815,(R (R Z5162 u14 14) u78 78),Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R Z6006 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3316,(R Z7058 u75 75),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7541,(R u65 Z67 65)⟩,⟨(R u88 Z1242 88),Z4576,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2045,Z5358,Z2045,Z2045⟩,⟨Z2762,Z6416,Z2762,Z2762⟩⟩,⟨⟨(R Z323 u39 39),Z3826,(R Z7786 u64 64),(R Z323 u39 39)⟩,⟨Z1420,Z4835,Z1420,Z1420⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5546,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2887,Z6666,Z2887,Z2887⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4137 u14 14) u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5103 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5744,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3061,(R Z6854 u68 68),Z3061,Z3061⟩⟩,⟨⟨(R Z1012 u24 24),Z4258,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1847,(R (R Z5190 u14 14) u78 78),Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6068,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R (R Z7587 u64 64) u92 92),(R u65 Z127 65)⟩,⟨(R u29 Z1267 29),Z4698,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2063 103),Z5385,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2782,(R Z6512 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3868,Z7844,(R (R Z377 u16 16) u24 24)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4873,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2303 45),Z5592,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2965,(R Z6708 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z906,(R (R Z4154 u14 14) u78 78),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5122 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z5799,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u108 Z3095 108),Z6888,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z1095,Z4316,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5231,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2645,Z6132,Z2645,Z2645⟩,⟨Z3417,(R (R Z7226 u64 64) u74 74),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7362 u75 75),(R u1 Z11 1)⟩,⟨(R Z1169 u24 24),Z4386,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,Z5298,Z1971,Z1971⟩,⟨Z2673,(R (R Z6230 u64 64) u74 74),Z2673,Z2673⟩⟩,⟨⟨Z247,Z3756,(R Z7725 u92 92),Z247⟩,⟨Z1342,Z4771,Z1342,Z1342⟩,⟨(R Z2158 u44 44),Z5443,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2841,(R Z6566 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z530,Z3984,Z530,Z530⟩,⟨(R u29 Z1504 29),(R (R Z5070 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z5658,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2997,(R (R Z6773 u68 68) u75 75),Z2997,Z2997⟩⟩,⟨⟨Z959,(R (R Z4178 u14 14) u78 78),Z959,Z959⟩,⟨Z1762,(R (R Z5146 u14 14) u78 78),Z1762,Z1762⟩,⟨(R u49 Z2528 49),(R (R Z5968 u68 68) u75 75),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7000 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7513 u92 92),Z35⟩,⟨(R u88 Z1230 88),Z4506,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u103 Z2022 103),Z5337,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2743,(R Z6358 u92 92),Z2743,Z2743⟩⟩,⟨⟨(R Z295 u78 78),Z3794,(R Z7758 u64 64),(R Z295 u78 78)⟩,⟨Z1401,Z4813,Z1401,Z1401⟩,⟨(R u108 Z2218 108),Z5521,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u88 Z2875 88),Z6612,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4122 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),(R (R Z5089 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5708,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3034,(R (R Z6833 u68 68) u92 92),Z3034,Z3034⟩⟩,⟨⟨Z991,Z4220,Z991,Z991⟩,⟨Z1822,(R (R Z5174 u14 14) u78 78),Z1822,Z1822⟩,⟨Z2575,(R Z6016 u68 68),Z2575,Z2575⟩,⟨Z3320,(R Z7063 u75 75),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7545 u64 64),Z88⟩,⟨(R u88 Z1246 88),Z4606,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2049,Z5363,Z2049,Z2049⟩,⟨Z2770,Z6430,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z336 103),Z3832,Z7805,(R u103 Z336 103)⟩,⟨Z1428,Z4846,Z1428,Z1428⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5555,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u113 Z2921 113),Z6674,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4142 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5108 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2476 80),Z5756,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6860 u68 68),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u88 Z1022 88),Z4273,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u108 Z1855 108),Z5198,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2613 113),Z6080,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3359,(R Z7123 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z148,Z3656,Z7625,Z148⟩,⟨(R u93 Z1287 93),(R (R Z4752 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,Z5399,Z2070,Z2070⟩,⟨Z2786,(R Z6524 u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u88 Z382 88),Z3876,(R Z7851 u64 64),(R u88 Z382 88)⟩,⟨(R u93 Z1487 93),Z4887,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z5601,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2978,(R (R Z6720 u68 68) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z922,(R (R Z4162 u14 14) u78 78),Z922,Z922⟩,⟨Z1712,(R (R Z5127 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z5808,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6909 u74 74),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1118 u24 24),Z4326,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1937,Z5241,Z1937,Z1937⟩,⟨Z2649,Z6150,Z2649,Z2649⟩,⟨Z3424,(R Z7269 u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7368 u75 75),(R u65 Z20 65)⟩,⟨(R Z1173 u24 24),Z4414,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,Z5307,Z1975,Z1975⟩,⟨Z2677,(R (R Z6252 u75 75) u92 92),Z2677,Z2677⟩⟩,⟨⟨Z263,Z3761,(R (R Z7732 u64 64) u92 92),Z263⟩,⟨(R (R Z1357 u74 74) u92 92),Z4788,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2173 108),Z5459,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6578,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z535 u12 12),Z3997,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1527 93),(R (R Z5075 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z5669,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 Z3004 63),(R Z6798 u68 68),(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨Z970,(R (R Z4183 u14 14) u78 78),Z970,Z970⟩,⟨(R Z1788 u39 39),(R (R Z5152 u14 14) u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),(R Z5980 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3304,Z7014,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R (R Z7521 u64 64) u92 92),(R u1 Z39 1)⟩,⟨(R u88 Z1234 88),Z4534,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u103 Z2027 103),Z5345,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2748,Z6382,Z2748,Z2748⟩⟩,⟨⟨(R Z299 u78 78),Z3810,(R Z7768 u64 64),(R Z299 u78 78)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4817,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R Z2241 u75 75),Z5529,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u88 Z2879 88),Z6624,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4126 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5093 u14 14) u78 78),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5718,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3047 u127 127),(R Z6840 u68 68),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z998,Z4234,Z998,Z998⟩,⟨Z1830,(R (R Z5179 u14 14) u78 78),Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R (R Z6026 u64 64) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z7560 u64 64),(R u1 Z92 1)⟩,⟨(R u88 Z1250 88),Z4664,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R Z2054 u39 39),Z5373,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2774,Z6444,Z2774,Z2774⟩⟩,⟨⟨(R u103 Z345 103),Z3852,Z7810,(R u103 Z345 103)⟩,⟨(R Z1438 u12 12),Z4855,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5572,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2942,Z6684,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4146 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5112 u14 14) u78 78),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2490 49),Z5780,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,(R Z6871 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u29 Z1044 29),Z4288,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u68 68),Z5205,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2617 113),(R Z6097 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3385,Z7150,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3672,(R Z7688 u92 92),(R Z162 u12 12)⟩,⟨Z1307,(R (R Z4756 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2083,Z5405,Z2083,Z2083⟩,⟨(R u63 Z2802 63),(R (R Z6532 u64 64) u92 92),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3880,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1491 93),(R (R Z5057 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z5611,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2984,(R (R Z6730 u64 64) u68 68),Z2984,Z2984⟩⟩,⟨⟨Z927,(R (R Z4166 u14 14) u78 78),Z927,Z927⟩,⟨Z1730,(R (R Z5132 u14 14) u78 78),Z1730,Z1730⟩,⟨(R u113 Z2515 113),Z5845,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6948 u92 92),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u88 Z1124 88),Z4336,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1947,Z5247,Z1947,Z1947⟩,⟨Z2653,(R (R Z6172 u74 74) u75 75),Z2653,Z2653⟩,⟨Z3460,(R Z7311 u75 75),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R (R Z7387 u64 64) u75 75),(R u65 Z24 65)⟩,⟨(R u88 Z1181 88),Z4450,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2009 103),Z5321,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2682 49),(R Z6274 u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,Z3765,Z7739,Z270⟩,⟨Z1368,Z4795,Z1368,Z1368⟩,⟨Z2189,Z5478,Z2189,Z2189⟩,⟨(R (R Z2866 u24 24) u64 64),Z6588,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4016,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5079 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z5691,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u63 Z3011 63),(R (R Z6807 u68 68) u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z980,Z4198,Z980,Z980⟩,⟨(R u103 Z1797 103),(R (R Z5158 u14 14) u78 78),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2551 113),(R Z5992 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3312 u127 127),(R Z7035 u64 64),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z7530 u64 64),(R u1 Z43 1)⟩,⟨(R u88 Z1238 88),Z4564,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2041,Z5353,Z2041,Z2041⟩,⟨Z2752,(R Z6400 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z308,Z3821,Z7774,Z308⟩,⟨Z1414,Z4827,Z1414,Z1414⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5536,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2883,Z6656,Z2883,Z2883⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4132 u14 14) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1590 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5722,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3051 u127 127),(R (R Z6847 u64 64) u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1005,Z4248,Z1005,Z1005⟩,⟨(R Z1839 u44 44),(R (R Z5184 u14 14) u78 78),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2589 49),Z6052,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3334,Z7089,Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R Z7578 u92 92),(R u1 Z102 1)⟩,⟨Z1254,Z4684,Z1254,Z1254⟩,⟨(R u103 Z2059 103),Z5379,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2778,(R Z6500 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z354,Z3860,Z7835,Z354⟩,⟨(R u29 Z1471 29),Z4864,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z5579,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2959,Z6696,Z2959,Z2959⟩⟩,⟨⟨Z896,(R (R Z4150 u14 14) u78 78),Z896,Z896⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5117 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),Z5786,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u108 Z3086 108),(R (R Z6877 u64 64) u68 68),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u93 Z1076 93),Z4300,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5217,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2640,(R Z6108 u75 75),Z2640,Z2640⟩,⟨Z3395,(R Z7166 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3708,(R Z7695 u92 92),(R Z166 u12 12)⟩,⟨Z1317,(R (R Z4761 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u109 Z2115 109),Z5412,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2817,Z6540,Z2817,Z2817⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1495 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z5622,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2989,(R Z6742 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z933,(R (R Z4170 u14 14) u78 78),Z933,Z933⟩,⟨Z1751,(R (R Z5136 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u113 Z2519 113),Z5863,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3205,Z6963,Z3205,Z3205⟩⟩,⟨⟨(R u88 Z1135 88),Z4364,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1956,Z5263,Z1956,Z1956⟩,⟨Z2662,(R Z6200 u74 74),Z2662,Z2662⟩,⟨Z3465,(R (R Z7331 u64 64) u75 75),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R Z7353 u75 75),(R u1 Z5 1)⟩,⟨Z1161,Z4381,Z1161,Z1161⟩,⟨Z1966,Z5282,Z1966,Z1966⟩,⟨Z2670,(R Z6220 u74 74),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R (R Z7711 u64 64) u92 92),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z4766 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2136,Z5436,Z2136,Z2136⟩,⟨(R u103 Z2832 103),Z6556,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z3979 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1500,(R (R Z5067 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z5653,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2994,(R (R Z6769 u68 68) u75 75),Z2994,Z2994⟩⟩,⟨⟨Z943,(R (R Z4175 u14 14) u78 78),Z943,Z943⟩,⟨Z1759,(R (R Z5143 u14 14) u78 78),Z1759,Z1759⟩,⟨(R u49 Z2525 49),(R Z5958 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6989 u92 92),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,Z7493,(R u65 Z30 65)⟩,⟨Z1200,Z4498,Z1200,Z1200⟩,⟨(R u103 Z2016 103),Z5334,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,(R (R Z6292 u64 64) u75 75),Z2734,Z2734⟩⟩,⟨⟨Z289,Z3774,Z7746,Z289⟩,⟨Z1376,Z4804,Z1376,Z1376⟩,⟨(R Z2211 u44 44),Z5501,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2872,Z6606,Z2872,Z2872⟩⟩,⟨⟨Z724,Z4040,Z724,Z724⟩,⟨(R u29 Z1556 29),(R (R Z5085 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z5700,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3028,(R (R Z6829 u68 68) u92 92),Z3028,Z3028⟩⟩,⟨⟨Z986,Z4212,Z986,Z986⟩,⟨Z1818,(R (R Z5163 u14 14) u78 78),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z6008 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3317,(R Z7059 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7542,(R u65 Z68 65)⟩,⟨(R u88 Z1243 88),Z4584,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2046,Z5359,Z2046,Z2046⟩,⟨Z2763,Z6420,Z2763,Z2763⟩⟩,⟨⟨(R u103 Z330 103),Z3827,Z7789,(R u103 Z330 103)⟩,⟨Z1422,Z4836,Z1422,Z1422⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5548,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2893,Z6668,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4138 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5104 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5745,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3067,(R (R Z6855 u64 64) u68 68),Z3067,Z3067⟩⟩,⟨⟨(R Z1015 u24 24),Z4262,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u108 Z1849 108),Z5193,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2604 113),Z6070,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3352,(R Z7118 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R Z7611 u64 64),(R u65 Z130 65)⟩,⟨Z1278,Z4712,Z1278,Z1278⟩,⟨(R u103 Z2064 103),Z5386,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2783,(R Z6514 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3873,Z7846,(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),Z4874,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z5593,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2970,(R Z6710 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z907,(R (R Z4155 u14 14) u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5123 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z5800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3100 u92 92),(R Z6890 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1114,Z4318,Z1114,Z1114⟩,⟨Z1924,Z5233,Z1924,Z1924⟩,⟨Z2646,Z6138,Z2646,Z2646⟩,⟨Z3418,(R (R Z7240 u74 74) u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R Z7364 u75 75),(R u1 Z15 1)⟩,⟨(R Z1170 u24 24),Z4400,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1972,Z5303,Z1972,Z1972⟩,⟨Z2674,(R (R Z6232 u64 64) u74 74),Z2674,Z2674⟩⟩,⟨⟨Z250,Z3758,(R (R Z7726 u64 64) u92 92),Z250⟩,⟨(R (R Z1354 u74 74) u92 92),Z4781,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R Z2159 u44 44),Z5449,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2843,(R Z6568 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z531,Z3990,Z531,Z531⟩,⟨(R u29 Z1505 29),(R (R Z5071 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z5660,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2998,(R (R (R Z6778 u64 64) u68 68) u75 75),Z2998,Z2998⟩⟩,⟨⟨Z960,(R (R Z4179 u14 14) u78 78),Z960,Z960⟩,⟨Z1763,(R (R Z5148 u14 14) u78 78),Z1763,Z1763⟩,⟨(R u49 Z2529 49),(R Z5974 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3301,Z7011,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z7514 u92 92),(R u1 Z36 1)⟩,⟨(R u88 Z1231 88),Z4514,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 Z2024 103),Z5340,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2744,(R Z6360 u92 92),Z2744,Z2744⟩⟩,⟨⟨Z296,Z3797,Z7761,Z296⟩,⟨Z1404,Z4814,Z1404,Z1404⟩,⟨(R u108 Z2220 108),Z5522,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u88 Z2876 88),Z6616,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4123 u14 14) u78 78),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5090 u14 14) u78 78),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2395 45),Z5712,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3035,(R (R Z6834 u68 68) u92 92),Z3035,Z3035⟩⟩,⟨⟨Z992,Z4228,Z992,Z992⟩,⟨Z1824,(R (R Z5175 u14 14) u78 78),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z6020 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3321,(R Z7064 u75 75),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7552,(R u1 Z89 1)⟩,⟨(R u88 Z1247 88),Z4608,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2050,Z5367,Z2050,Z2050⟩,⟨Z2771,Z6432,Z2771,Z2771⟩⟩,⟨⟨(R u103 Z341 103),Z3842,Z7806,(R u103 Z341 103)⟩,⟨Z1431,Z4847,Z1431,Z1431⟩,⟨(R u108 Z2282 108),Z5556,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u113 Z2927 113),Z6676,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4143 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5109 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2478 108),Z5757,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6861 u68 68),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u88 Z1028 88),Z4276,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1856,Z5199,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z6082,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3373,(R (R Z7127 u64 64) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z153,Z3663,(R Z7626 u64 64),Z153⟩,⟨(R u93 Z1292 93),(R (R Z4753 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2072,Z5400,Z2072,Z2072⟩,⟨Z2787,(R Z6528 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3877,(R Z7852 u64 64),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1488 93),Z4890,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5603,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2979,(R Z6723 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z923,(R (R Z4163 u14 14) u78 78),Z923,Z923⟩,⟨Z1723,(R (R Z5128 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z5809,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,(R (R Z6916 u64 64) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z1119 u24 24),Z4330,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1940,Z5242,Z1940,Z1940⟩,⟨Z2650,Z6152,Z2650,Z2650⟩,⟨Z3427,(R (R Z7271 u64 64) u74 74),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7369 u64 64) u75 75),(R u65 Z21 65)⟩,⟨(R u88 Z1175 88),Z4422,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1976,Z5315,Z1976,Z1976⟩,⟨Z2678,(R Z6256 u75 75),Z2678,Z2678⟩⟩,⟨⟨Z266,Z3762,Z7733,Z266⟩,⟨(R Z1358 u74 74),Z4789,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2176 108),Z5464,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2863 u24 24),Z6580,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z536 u12 12),Z4002,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),(R (R Z5076 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5670,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u63 Z3005 63),(R Z6800 u68 68),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z971,(R (R Z4184 u14 14) u78 78),Z971,Z971⟩,⟨Z1789,(R (R Z5153 u14 14) u78 78),Z1789,Z1789⟩,⟨Z2548,(R (R Z5985 u68 68) u92 92),Z2548,Z2548⟩,⟨Z3305,(R Z7015 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,Z7523,(R u1 Z40 1)⟩,⟨(R u88 Z1235 88),Z4538,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u103 Z2028 103),Z5347,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2749,Z6384,Z2749,Z2749⟩⟩,⟨⟨Z300,Z3811,Z7770,Z300⟩,⟨(R (R Z1410 u75 75) u92 92),Z4819,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2269 108),Z5532,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2880,(R Z6626 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4128 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z5719,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3048 u127 127),(R Z6842 u68 68),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z999,Z4238,Z999,Z999⟩,⟨Z1831,(R (R Z5180 u14 14) u78 78),Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R (R Z6028 u64 64) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3328,(R Z7084 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R Z7563 u64 64),(R u1 Z99 1)⟩,⟨(R u88 Z1251 88),Z4668,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R Z2055 u39 39),Z5375,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2775,(R Z6446 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z346 103),Z3854,(R Z7811 u64 64),(R u103 Z346 103)⟩,⟨(R Z1439 u12 12),Z4856,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5574,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2946,(R Z6686 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4147 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1647 88),(R (R Z5113 u14 14) u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2492 49),Z5781,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u108 Z3081 108),(R Z6872 u68 68),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u29 Z1050 29),Z4290,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z1879 45),Z5206,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2626,(R Z6098 u64 64),Z2626,Z2626⟩,⟨Z3390,(R Z7151 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3675,(R Z7689 u92 92),(R Z163 u12 12)⟩,⟨Z1309,(R (R Z4757 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z5408,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z2805 63),Z6534,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u88 Z395 88),Z3881,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1492 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z5613,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2985,(R Z6734 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z930,(R (R Z4167 u14 14) u78 78),Z930,Z930⟩,⟨Z1735,(R (R Z5133 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z5850,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3195,Z6956,Z3195,Z3195⟩⟩,⟨⟨(R u88 Z1125 88),Z4344,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1948,Z5253,Z1948,Z1948⟩,⟨Z2654,(R Z6184 u74 74),Z2654,Z2654⟩,⟨Z3462,(R Z7312 u75 75),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R Z7390 u75 75),(R u65 Z25 65)⟩,⟨(R u88 Z1183 88),Z4458,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2010 103),Z5322,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2693 49),(R Z6276 u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z276,Z3767,(R Z7740 u64 64),Z276⟩,⟨Z1369,Z4796,Z1369,Z1369⟩,⟨Z2205,Z5489,Z2205,Z2205⟩,⟨Z2867,Z6592,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4024,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z5081 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z5694,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 Z3012 63),(R Z6809 u68 68),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z982,Z4200,Z982,Z982⟩,⟨(R u103 Z1798 103),(R (R Z5159 u14 14) u78 78),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),(R Z5996 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3313 u127 127),(R Z7054 u75 75),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7531,(R u1 Z44 1)⟩,⟨(R u88 Z1239 88),Z4568,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2042,Z5354,Z2042,Z2042⟩,⟨Z2753,(R Z6406 u92 92),Z2753,Z2753⟩⟩,⟨⟨Z314,Z3823,(R Z7775 u64 64),Z314⟩,⟨Z1415,Z4829,Z1415,Z1415⟩,⟨(R u108 Z2273 108),Z5537,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u88 Z2884 88),Z6658,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4133 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5735,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3052,(R Z6848 u68 68),Z3052,Z3052⟩⟩,⟨⟨Z1009,Z4253,Z1009,Z1009⟩,⟨(R Z1843 u44 44),(R (R Z5185 u14 14) u78 78),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2590 49),(R Z6057 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3335,(R Z7094 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R Z7580 u92 92),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),Z4688,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2060 103),Z5380,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2779,(R Z6501 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z357,Z3861,(R Z7836 u64 64),Z357⟩,⟨(R u29 Z1474 29),Z4866,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z5581,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2960,(R Z6700 u64 64),Z2960,Z2960⟩⟩,⟨⟨Z900,(R (R Z4151 u14 14) u78 78),Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5118 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z5796,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3089,(R (R Z6880 u64 64) u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u93 Z1077 93),Z4304,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z5223,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2642,Z6118,Z2642,Z2642⟩,⟨Z3399,(R Z7171 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3716,(R Z7699 u92 92),(R Z167 u12 12)⟩,⟨Z1321,(R (R Z4762 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z5415,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2819 103),Z6546,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3885,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1496 93),(R (R Z5062 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z5633,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2990,(R Z6745 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z934,(R (R Z4171 u14 14) u78 78),Z934,Z934⟩,⟨Z1754,(R (R Z5138 u14 14) u78 78),Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z5864,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3206,(R Z6970 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u88 Z1137 88),Z4374,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1961,Z5265,Z1961,Z1961⟩,⟨Z2663,(R Z6204 u74 74),Z2663,Z2663⟩,⟨Z3467,(R (R Z7344 u75 75) u92 92),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7354 u75 75),(R u1 Z9 1)⟩,⟨Z1164,Z4382,Z1164,Z1164⟩,⟨Z1967,Z5293,Z1967,Z1967⟩,⟨Z2671,(R Z6224 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z7718 u92 92),(R u65 Z233 65)⟩,⟨Z1328,Z4768,Z1328,Z1328⟩,⟨Z2156,Z5438,Z2156,Z2156⟩,⟨(R Z2835 u127 127),Z6560,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z3980 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1501 29),(R (R Z5068 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z5654,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2995,(R (R Z6770 u68 68) u75 75),Z2995,Z2995⟩⟩,⟨⟨Z954,(R (R Z4176 u14 14) u78 78),Z954,Z954⟩,⟨Z1760,(R (R Z5144 u14 14) u78 78),Z1760,Z1760⟩,⟨(R u49 Z2526 49),(R Z5960 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6990 u92 92),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,Z7495,(R u65 Z32 65)⟩,⟨(R u88 Z1228 88),Z4502,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u103 Z2020 103),Z5335,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2736,Z6350,Z2736,Z2736⟩⟩,⟨⟨Z292,Z3776,(R Z7747 u64 64),Z292⟩,⟨Z1380,Z4808,Z1380,Z1380⟩,⟨(R Z2212 u44 44),Z5512,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u88 Z2873 88),Z6608,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z747 u16 16),Z4044,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5086 u14 14) u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5702,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3029,(R (R Z6830 u68 68) u92 92),Z3029,Z3029⟩⟩,⟨⟨Z988,Z4216,Z988,Z988⟩,⟨Z1819,(R (R Z5172 u14 14) u78 78),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z6010 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3318,(R Z7060 u75 75),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7543,(R u65 Z71 65)⟩,⟨(R u88 Z1244 88),Z4596,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2047,Z5360,Z2047,Z2047⟩,⟨Z2764,Z6426,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z333 103),Z3829,(R Z7790 u64 64),(R u103 Z333 103)⟩,⟨Z1424,Z4838,Z1424,Z1424⟩,⟨(R u108 Z2279 108),Z5552,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u49 Z2895 49),(R Z6670 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4139 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5105 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5748,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6857 u68 68),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u88 Z1016 88),Z4266,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1850,Z5194,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6072,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3355,(R Z7120 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3649,Z7618,(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1281 93),Z4716,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2066 103),Z5387,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2784,(R Z6516 u92 92),Z2784,Z2784⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3874,(R Z7847 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z4885,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z5595,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2973,(R Z6712 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z920,(R (R Z4156 u14 14) u78 78),Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5124 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z5803,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6898,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1116 u24 24),Z4320,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1934,Z5238,Z1934,Z1934⟩,⟨Z2647,Z6146,Z2647,Z2647⟩,⟨Z3420,(R Z7249 u74 74),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7365 u75 75),(R u1 Z18 1)⟩,⟨(R Z1171 u24 24),Z4402,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1973,Z5304,Z1973,Z1973⟩,⟨Z2675,(R Z6244 u75 75),Z2675,Z2675⟩⟩,⟨⟨Z259,Z3759,(R (R Z7729 u64 64) u92 92),Z259⟩,⟨(R Z1355 u92 92),Z4785,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2164 108),Z5452,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2846,Z6570,Z2846,Z2846⟩⟩,⟨⟨(R Z533 u12 12),Z3992,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z5073 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z5666,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2999,(R Z6793 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z962,(R (R Z4180 u14 14) u78 78),Z962,Z962⟩,⟨Z1765,(R (R Z5150 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R Z5976 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3302,Z7012,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7516 u92 92),(R u1 Z37 1)⟩,⟨(R u88 Z1232 88),Z4516,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u103 Z2025 103),Z5342,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2746,Z6378,Z2746,Z2746⟩⟩,⟨⟨(R Z297 u78 78),Z3799,(R Z7762 u64 64),(R Z297 u78 78)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4815,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2223 108),Z5526,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2877,Z6620,Z2877,Z2877⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4124 u14 14) u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1567 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5713,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3041,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3041,Z3041⟩⟩,⟨⟨Z993,Z4230,Z993,Z993⟩,⟨Z1825,(R (R Z5176 u14 14) u78 78),Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z6022 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3324,(R Z7065 u75 75),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R Z7556 u64 64),(R u1 Z90 1)⟩,⟨(R u88 Z1248 88),Z4616,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R Z2051 u39 39),Z5368,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2772,Z6436,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z342 103),Z3845,(R Z7807 u64 64),(R u103 Z342 103)⟩,⟨(R Z1434 u12 12),Z4850,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5567,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u113 Z2928 113),Z6680,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4144 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5110 u14 14) u78 78),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5774,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6862 u64 64) u68 68),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4277,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u108 Z1858 108),Z5203,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2615 113),Z6084,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3375,(R Z7136 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z154,Z3665,(R Z7629 u64 64),Z154⟩,⟨(R u93 Z1293 93),(R (R Z4754 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2076,Z5401,Z2076,Z2076⟩,⟨(R u63 Z2789 63),(R (R Z6529 u64 64) u92 92),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u80 Z388 80),Z3878,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1489 93),Z4898,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5605,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2982,(R Z6725 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z924,(R (R Z4164 u14 14) u78 78),Z924,Z924⟩,⟨Z1727,(R (R Z5129 u14 14) u78 78),Z1727,Z1727⟩,⟨(R u113 Z2513 113),Z5811,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6931 u64 64) u75 75),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z1121 u24 24),Z4332,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1943,Z5243,Z1943,Z1943⟩,⟨Z2651,(R Z6166 u64 64),Z2651,Z2651⟩,⟨Z3428,(R Z7285 u74 74),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R Z7371 u75 75),(R u65 Z22 65)⟩,⟨(R u88 Z1179 88),Z4432,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2004 103),Z5317,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2679,(R Z6260 u75 75),Z2679,Z2679⟩⟩,⟨⟨(R Z268 u14 14),Z3763,Z7735,(R Z268 u14 14)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4790,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2179,Z5468,Z2179,Z2179⟩,⟨(R (R Z2864 u24 24) u64 64),Z6582,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4006,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1530 93),(R (R Z5077 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z5675,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u63 Z3006 63),(R Z6801 u68 68),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z972,Z4190,Z972,Z972⟩,⟨(R Z1791 u39 39),(R (R Z5154 u14 14) u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z5986 u68 68) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3308,Z7029,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,Z7525,(R u1 Z41 1)⟩,⟨(R u88 Z1236 88),Z4546,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 Z2029 103),Z5349,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2750,Z6392,Z2750,Z2750⟩⟩,⟨⟨Z302,Z3813,Z7771,Z302⟩,⟨(R (R Z1411 u75 75) u92 92),Z4822,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2270 108),Z5533,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u88 Z2881 88),(R Z6628 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4130 u14 14) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1581 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5720,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3049,(R Z6845 u68 68),Z3049,Z3049⟩⟩,⟨⟨Z1003,Z4240,Z1003,Z1003⟩,⟨Z1834,(R (R Z5181 u14 14) u78 78),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6030,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3331,Z7085,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R Z7565 u64 64),(R u1 Z100 1)⟩,⟨(R u88 Z1252 88),Z4674,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u103 Z2057 103),Z5377,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2776,(R Z6448 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z347,Z3855,(R Z7816 u64 64),Z347⟩,⟨(R u29 Z1468 29),Z4857,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5577,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2953,(R Z6688 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z883,(R (R Z4148 u14 14) u78 78),Z883,Z883⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z5115 u14 14) u78 78),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2497 49),Z5783,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3083,(R (R Z6873 u64 64) u68 68),Z3083,Z3083⟩⟩,⟨⟨Z1065,Z4292,Z1065,Z1065⟩,⟨(R u45 Z1880 45),Z5208,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2628,(R Z6100 u64 64),Z2628,Z2628⟩,⟨Z3392,(R Z7162 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z164,Z3689,(R Z7691 u92 92),Z164⟩,⟨Z1315,(R (R Z4758 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u45 Z2090 45),Z5409,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2810 u39 39),Z6536,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3882,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u93 Z1493 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z5614,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2987,(R Z6735 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z931,(R (R Z4168 u14 14) u78 78),Z931,Z931⟩,⟨Z1736,(R (R Z5134 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z5855,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3196,(R Z6958 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u88 Z1133 88),Z4348,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1950,Z5255,Z1950,Z1950⟩,⟨Z2659,(R (R Z6192 u74 74) u92 92),Z2659,Z2659⟩,⟨Z3463,(R Z7323 u75 75),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R (R Z7396 u64 64) u75 75),(R u65 Z26 65)⟩,⟨(R u88 Z1184 88),Z4476,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2011 103),Z5328,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2708 113),(R Z6280 u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z3769,Z7742,Z277⟩,⟨Z1370,Z4797,Z1370,Z1370⟩,⟨Z2208,Z5496,Z2208,Z2208⟩,⟨Z2868,Z6596,Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4028,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R (R Z5082 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z5696,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u63 Z3016 63),(R Z6812 u68 68),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z983,Z4204,Z983,Z983⟩,⟨(R u103 Z1808 103),(R (R Z5160 u14 14) u78 78),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),(R Z5998 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3314 u127 127),(R Z7055 u75 75),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R Z7538 u64 64),(R u1 Z45 1)⟩,⟨(R u88 Z1240 88),Z4570,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2043,Z5356,Z2043,Z2043⟩,⟨Z2754,(R Z6408 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z317,Z3824,Z7784,Z317⟩,⟨Z1417,Z4831,Z1417,Z1417⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5539,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u88 Z2885 88),Z6660,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4134 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5736,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3054,(R Z6850 u68 68),Z3054,Z3054⟩⟩,⟨⟨(R Z1010 u24 24),Z4254,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1845,(R (R Z5187 u14 14) u78 78),Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R Z6060 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3339,(R Z7096 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z7582 u92 92),(R u1 Z104 1)⟩,⟨(R u29 Z1260 29),Z4694,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2061 103),Z5383,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2780,(R Z6504 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z360,Z3864,(R Z7841 u64 64),Z360⟩,⟨(R u29 Z1475 29),Z4869,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),Z5588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,Z6704,Z2962,Z2962⟩⟩,⟨⟨Z901,(R (R Z4152 u14 14) u78 78),Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5120 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z5797,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u108 Z3090 108),(R (R Z6882 u64 64) u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u93 Z1083 93),Z4306,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z5225,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2643,Z6120,Z2643,Z2643⟩,⟨Z3412,(R (R Z7180 u74 74) u75 75),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3718,(R (R Z7704 u64 64) u92 92),(R u1 Z195 1)⟩,⟨Z1322,(R (R Z4763 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z5426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z6548,Z2820,Z2820⟩⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,⟨(R u93 Z1497 93),(R (R Z5063 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z5643,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2991,(R (R Z6747 u64 64) u68 68),Z2991,Z2991⟩⟩,⟨⟨Z936,(R (R Z4172 u14 14) u78 78),Z936,Z936⟩,⟨Z1755,(R (R Z5139 u14 14) u78 78),Z1755,Z1755⟩,⟨Z2522,Z5866,Z2522,Z2522⟩,⟨Z3207,(R Z6982 u92 92),Z3207,Z3207⟩⟩,⟨⟨Z1140,Z4375,Z1140,Z1140⟩,⟨Z1962,Z5274,Z1962,Z1962⟩,⟨Z2665,(R Z6212 u74 74),Z2665,Z2665⟩,⟨Z3488,(R (R Z7345 u75 75) u92 92),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34637 ok34637)
