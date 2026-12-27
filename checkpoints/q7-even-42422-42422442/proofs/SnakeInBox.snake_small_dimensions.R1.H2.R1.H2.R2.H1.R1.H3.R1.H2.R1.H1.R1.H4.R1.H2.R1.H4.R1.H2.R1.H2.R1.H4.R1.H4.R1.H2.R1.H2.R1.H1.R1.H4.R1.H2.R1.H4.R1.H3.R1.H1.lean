import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s34937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783959) (lf 6789194535126662774806) (lf 57349)) (node (lf 12416393353) (lf 12214362166) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759972) (lf 117661435084876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 828753601303609382) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 40133852274697) (lf 3244303) (lf 127556636950560) (lf 40133852274697)) (node (lf 30239724216359) (lf 6346364587667236257808) (lf 30239724216359) (lf 30239724216359)) (node (lf 12416524441) (lf 6715425583125804515368) (lf 12416524441) (lf 12416524441)) (node (lf 15101141145) (lf 8781316786604770230280) (lf 15101141145) (lf 15101141145))) (node (node (lf 96216999387275) (lf 3391803) (lf 9076626843361478115376) (lf 96216999387275)) (node (lf 33538393350181) (lf 112160387203096) (lf 33538393350181) (lf 33538393350181)) (node (lf 106115490054320) (lf 9371900848231422787630) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876131) (lf 127552744325132) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840614172431630340) (lf 3178869) (lf 9076870070726705397868) (lf 83418980840614172431630340)) (node (lf 3288719401) (lf 95668115193886) (lf 3288719401) (lf 3288719401)) (node (lf 1053954476615417994) (lf 738675560435449868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 7305586274501646270484) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1335443) (lf 1908921) (lf 1044943975268007958) (lf 1335443)) (node (lf 122606218043535) (lf 15033172035) (lf 122606218043535) (lf 122606218043535)) (node (lf 93696104703966975552176150) (lf 6420241643651337650206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 882806692436803640) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 92919001325701) (lf 3440927) (lf 1044926384021225508) (lf 92919001325701)) (node (lf 26940786663461) (lf 116557896908816) (lf 26940786663461) (lf 26940786663461)) (node (lf 1466539) (lf 7822284270745919422504) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 936823494652723208) (lf 1826971) (lf 1826971))) (node (node (lf 44531361898509) (lf 3162439) (lf 9076861030542101807152) (lf 44531361898509)) (node (lf 130304007577765) (lf 6420223625954293252120) (lf 130304007577765) (lf 130304007577765)) (node (lf 7822338331541218279556) (lf 9371900851529957670964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 8781587004781436207116) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783085) (lf 116559507521576) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 882790748645785614) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 6493992585651732906004) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11074084997) (lf 140204243140798) (lf 127554354970656) (lf 11074084997)) (node (lf 10625612834976808763408) (lf 783718705078321192) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 1071965573368102982) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 11476787339) (lf 3260711) (lf 8781541981979301953572) (lf 11476787339)) (node (lf 128104984289447) (lf 6420241635954756255760) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362592303) (lf 7084369473998944649260) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 1044931879700398088) (lf 794719) (lf 794719))) (node (node (lf 44533509529617) (lf 3539279) (lf 8781713129760258621496) (lf 44533509529617)) (node (lf 34637770711055) (lf 7084333434206809341976) (lf 34637770711055) (lf 34637770711055)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 936826793187606542) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 878301992559493136) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 112161863598126) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 738675561106538518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395719213236274) (lf 7305793440084505690132) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 1071953475719790624) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 878307492667850806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11511056563710483300376) (lf 8265060166213724373022) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 135804116066455) (lf 1108016360619688046) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 774698310208405636) (lf 3211569) (lf 1044936279760240678) (lf 774698310208405636)) (node (lf 8560081976655523119240) (lf 7379562399781945344016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12819226783) (lf 7084369475098456277038) (lf 12819226783) (lf 12819226783)) (node (lf 6510223393) (lf 8781587002582412951560) (lf 6510223393) (lf 6510223393))) (node (node (lf 7674638247921714299016) (lf 3375457) (lf 8707800060372300988486) (lf 7674638247921714299016)) (node (lf 131404458746023) (lf 8264961083723387158552) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 698136016694919176) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 8707655914397899292686) (lf 15638012073) (lf 15638012073))) (node (node (lf 31337759285257) (lf 1008913529116033048) (lf 31337759285257) (lf 31337759285257)) (node (lf 64325255864357) (lf 116560447045686) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 135247849324571) (lf 6510223437) (lf 6510223437)) (node (lf 2007253) (lf 747680004065984534) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1106053) (lf 16577650871) (lf 1044931880639922198) (lf 1106053)) (node (lf 1302683) (lf 13087801408) (lf 1302683) (lf 1302683)) (node (lf 9002857885867424645268) (lf 123159530176596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912656949392) (lf 127554490163238) (lf 114912656949392) (lf 114912656949392))) (node (node (lf 79791760533807327459983364) (lf 3522833) (lf 1071971067906097184) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 7084234350616960499728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516139) (lf 7896017203845363302440) (lf 516139) (lf 516139)) (node (lf 778323) (lf 7231799291609604079624) (lf 778323) (lf 778323))) (node (node (lf 96217938911371) (lf 3522875) (lf 8707746005082144538672) (lf 96217938911371)) (node (lf 59926403915789) (lf 139648178307096) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 7822239241346715402292) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 6789140486433576091660) (lf 1892515) (lf 1892515))) (node (node (lf 954846693886673028) (lf 3162487) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416605737) (lf 109961766567966) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132727140421) (lf 882790748511567884) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906480301) (lf 738671705165398036) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 872488965) (lf 16376496348) (lf 8781587010278994346006) (lf 872488965)) (node (lf 999903581552459918) (lf 17047249022) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916693) (lf 1062950677531951160) (lf 14295916693) (lf 14295916693))) (node (node (lf 110512261177481) (lf 3178785) (lf 7674638258362913259556) (lf 110512261177481)) (node (lf 26940786663433) (lf 6198817656675055681552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1548349) (lf 9371846801737359360040) (lf 1548349) (lf 1548349)) (node (lf 999920077649821850) (lf 1098953083653980168) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 26940249612303) (lf 3342663) (lf 8781532985775163473976) (lf 26940249612303)) (node (lf 130303739076749) (lf 7379454317788934766616) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1108013061078171660) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517546408279848181766) (lf 684626312694005776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106114751783057) (lf 95669054717996) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912724033677) (lf 1062934733740933134) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 1044925283435839508) (lf 909421) (lf 909421)))) (node (node (node (lf 13221601413) (lf 1040449) (lf 828753594659684384) (lf 13221601413)) (node (lf 303139) (lf 900812295390167080) (lf 303139) (lf 303139)) (node (lf 31339772813353) (lf 7084369466302363254814) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104422856248672278) (lf 1071971067906097179) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 1155085) (lf 3375405) (lf 8781587017975575740452) (lf 1155085)) (node (lf 101716705222821) (lf 7527046280379342618640) (lf 101716705222821) (lf 101716705222821)) (node (lf 4228309023) (lf 7527136367765052981292) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 7305739390291907379208) (lf 8523604055) (lf 8523604055))) (node (node (lf 79724190736521) (lf 3408215) (lf 8781541999571487998020) (lf 79724190736521)) (node (lf 91277957880799342247591950) (lf 8264925054926368129048) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12101424440460528091144) (lf 8265060184905422045248) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577798375) (lf 6125057700878335901710) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026202252887867526) (lf 963849490866397200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 7449698375) (lf 127553751924758) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 9076680871163843870740) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 891813885987192864) (lf 10134560903)) (node (lf 95119098552453) (lf 900827140743299136) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288719513) (lf 6420241649148895789096) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101255881) (lf 8781280757807751200776) (lf 15101255881) (lf 15101255881))) (node (node (lf 918828891447050372) (lf 3424565) (lf 1044943976341749798) (lf 918828891447050372)) (node (lf 1400875) (lf 9371810759746200797200) (lf 1400875) (lf 1400875)) (node (lf 4362592289) (lf 7379562416274619760686) (lf 4362592289) (lf 4362592289)) (node (lf 123709958095056) (lf 1108013060809736200) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1204243) (lf 3514795) (lf 1071984267951456326) (lf 1204243)) (node (lf 8781505959783715651750) (lf 7822284261949826400280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 738675560167014408) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8781532962685419290638) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428896601853558792) (lf 11275624488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93091568025198314593337380) (lf 109964048269376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663625) (lf 792723704772952100) (lf 663625) (lf 663625)) (node (lf 16443416757) (lf 891795194289324054) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1597573) (lf 2023669) (lf 7674674279463350894614) (lf 1597573)) (node (lf 18144022421519) (lf 13690830915) (lf 18144022421519) (lf 18144022421519)) (node (lf 65424767508519) (lf 139653010145376) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 1107976778201088038) (lf 1728595) (lf 1728595))) (node (node (lf 79791760605869320014209028) (lf 3162391) (lf 135255500439584) (lf 79791760605869320014209028)) (node (lf 100617059360903) (lf 92368640737296) (lf 100617059360903) (lf 100617059360903)) (node (lf 94905178124558540946620442) (lf 7379517376979811090472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007691) (lf 8707538817509052563464) (lf 1007691) (lf 1007691))) (node (node (lf 783705509597364358) (lf 3473729) (lf 8707755012281399296048) (lf 783705509597364358)) (node (lf 90673421238059478307602444) (lf 6715326495137909162008) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 6789149493632830849036) (lf 1990851) (lf 1990851))) (node (node (lf 954862087250813060) (lf 3309943) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362477613) (lf 123155906297886) (lf 4362477613) (lf 4362477613)) (node (lf 51132458639373) (lf 1062926485121359884) (lf 51132458639373) (lf 51132458639373)) (node (lf 1040495) (lf 882786895388737556) (lf 1040495) (lf 1040495)))) (node (node (node (lf 1409392645) (lf 134156258083004) (lf 1071984264730230806) (lf 1409392645)) (node (lf 53328528793625) (lf 878301993499017246) (lf 53328528793625) (lf 53328528793625)) (node (lf 135802102669463) (lf 9371720695450234617886) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295802005) (lf 891820486613844036) (lf 14295802005) (lf 14295802005))) (node (node (lf 7379454317793297612932) (lf 3195173) (lf 7674674287159932289060) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 6715326490739862650896) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 1044925282630533128) (lf 6241820749) (lf 6241820749))) (node (node (lf 26939175837705) (lf 3457357) (lf 8781541992974418231352) (lf 26939175837705)) (node (lf 8707709976289488486540) (lf 6641602569237720039448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 98531217821732469624815622) (lf 7896107283534492270646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 6051198666989325418510) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615985504407) (lf 13087408144) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751733905) (lf 109962706092076) (lf 106114751733905) (lf 106114751733905)) (node (lf 121509793800333) (lf 81372115107860) (lf 121509793800333) (lf 121509793800333)) (node (lf 909361) (lf 8707610881700160389140) (lf 909361) (lf 909361)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1071947978161569824) (lf 1105927)) (node (lf 1351843) (lf 783720904101576748) (lf 1351843) (lf 1351843)) (node (lf 31339772715033) (lf 8264961087021922041886) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577650899) (lf 130857454231662) (lf 16577650899) (lf 16577650899))) (node (node (lf 81000834017446539126980612) (lf 3506477) (lf 1071984265669754916) (lf 81000834017446539126980612)) (node (lf 128105521160357) (lf 7084333429808762830864) (lf 128105521160357) (lf 128105521160357)) (node (lf 8523341855) (lf 7527172396562072010796) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 7674728314962298044424) (lf 15101321431) (lf 15101321431))) (node (node (lf 114908697059465) (lf 3539287) (lf 1062977068562481220) (lf 114908697059465)) (node (lf 97318524510351) (lf 7379508360984463310872) (lf 97318524510351) (lf 97318524510351)) (node (lf 110514274869385) (lf 9371954901322555981888) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 7305649321597894688782) (lf 16040911047) (lf 16040911047))) (node (node (lf 18143619768341) (lf 10201096216) (lf 18143619768341) (lf 18143619768341)) (node (lf 16308920467) (lf 112162266251316) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879407054918) (lf 96767425511456) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1675403390463279188) (lf 1044949472692011028) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 1071957873766367264) (lf 11208351879)) (node (lf 125906229502117) (lf 963880284506996808) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288703145) (lf 7895981175048344272936) (lf 106115288703145) (lf 106115288703145)) (node (lf 14430052505) (lf 666607513789169672) (lf 14430052505) (lf 14430052505))) (node (node (lf 2080514063) (lf 3408183) (lf 1062977066549215270) (lf 2080514063)) (node (lf 15772000427) (lf 86871619387416) (lf 15772000427) (lf 15772000427)) (node (lf 4362477601) (lf 8265006131814288850990) (lf 4362477601) (lf 4362477601)) (node (lf 827427) (lf 6051171644292049518604) (lf 827427) (lf 827427))) (node (node (lf 14161191059) (lf 3260771) (lf 9076861042636729712710) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 9371846792941266337816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012041) (lf 891797947497889800) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 1071984264193359886) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462613) (lf 11543273516) (lf 101715094462613) (lf 101715094462613)) (node (lf 99517816152213) (lf 123158187999296) (lf 99517816152213) (lf 99517816152213)) (node (lf 663569) (lf 936838892849070116) (lf 663569) (lf 663569)) (node (lf 13798732086116386390102) (lf 1071939182068498454) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 1597575) (lf 2023609) (lf 7674728322658879438870) (lf 1597575)) (node (lf 86441664369572614550798358) (lf 14228676692) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 65424633159703) (lf 7379454321087469649950) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 891809493645049904) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 110511187370119) (lf 3408153) (lf 1108016358136594464) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 100065222246416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548443) (lf 8264961092519480180776) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 792708304429383688) (lf 1810635) (lf 1810635))) (node (node (lf 1187857) (lf 3227973) (lf 1071984266475061296) (lf 1187857)) (node (lf 130303739125925) (lf 7895918115857467949080) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115941660810297348) (lf 7822320306140008218676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 9002803818478277361676) (lf 7852630117) (lf 7852630117))) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288670225) (lf 98967321215016) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 738675560569667598) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 1062930883167911956) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630683653) (lf 140204310388959) (lf 792723697592205344) (lf 4630683653)) (node (lf 35736342700049) (lf 963877533244899358) (lf 35736342700049) (lf 35736342700049)) (node (lf 135801968320663) (lf 7895990176750040891422) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 1071964473856475204) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 2885804043) (lf 3326245) (lf 7674728330355460833316) (lf 2885804043)) (node (lf 92919941079177) (lf 6346436645261274316816) (lf 92919941079177) (lf 92919941079177)) (node (lf 1548469) (lf 7084360466799689891884) (lf 1548469) (lf 1548469)) (node (lf 1810645) (lf 8781397851398063046664) (lf 1810645) (lf 1810645))) (node (node (lf 44533509398541) (lf 3408207) (lf 9076734934150581715000) (lf 44533509398541)) (node (lf 26941189316623) (lf 8264916047727113371672) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 8265105215404137693238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 738668406630514702) (lf 1892455) (lf 1892455))) (node (node (lf 100615985488019) (lf 783715955024183312) (lf 100615985488019) (lf 100615985488019)) (node (lf 864788446912544912) (lf 139649520484396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8117504253868195217548) (lf 127553751908372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315529777) (lf 7305739396888977145876) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 4764803079) (lf 3260675) (lf 891809487940616224) (lf 4764803079)) (node (lf 1351717) (lf 918841537910636588) (lf 1351717) (lf 1351717)) (node (lf 35737953443865) (lf 9371810767442782191646) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577650887) (lf 1099008061853302892) (lf 16577650887) (lf 16577650887))) (node (node (lf 95117487743109) (lf 3440943) (lf 6789194543922755797030) (lf 95117487743109)) (node (lf 128104984289417) (lf 8264925050528321617936) (lf 128104984289417) (lf 128104984289417)) (node (lf 17114341567) (lf 7084360467899201519662) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 8707754990291166740488) (lf 14967038111) (lf 14967038111))) (node (node (lf 114910844559501) (lf 3473755) (lf 8781713136357328388164) (lf 114910844559501)) (node (lf 131403519221927) (lf 9371756720948718764056) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012103) (lf 9371954907919625748556) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 8781388847497343172622) (lf 15503777959) (lf 15503777959))) (node (node (lf 31338296188951) (lf 878294296514854936) (lf 31338296188951) (lf 31338296188951)) (node (lf 29140480991253) (lf 139650057355316) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407022094) (lf 114359611818016) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 2007283) (lf 1071984264596013076) (lf 2007283) (lf 2007283)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 127556502716448) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 1144031961552699459) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12416622745) (lf 7379481348182792060968) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 7305577260705321746440) (lf 15101239449) (lf 15101239449))) (node (node (lf 2080497671) (lf 3178809) (lf 7674674293757002055728) (lf 2080497671)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (node (lf 869299194305118384) (lf 9371846805035894243374) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 738667307118886924) (lf 1892581) (lf 1892581))) (node (node (lf 29138736029715) (lf 3457393) (lf 1108013065641574480) (lf 29138736029715)) (node (lf 26941189365777) (lf 8265105198911463276568) (lf 26941189365777) (lf 26941189365777)) (node (lf 876619) (lf 1071941932593037320) (lf 876619) (lf 876619)) (node (lf 59930564993069) (lf 675621310113693716) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12416393367) (lf 13087653934) (lf 12416393367) (lf 12416393367)) (node (lf 134702591025317) (lf 117661166649416) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 1071946881670430756) (lf 5436448785) (lf 5436448785)) (node (lf 17114783987) (lf 7231862349700968775702) (lf 17114783987) (lf 17114783987)))))) (node (node (node (node (node (lf 90119) (lf 17114783927) (lf 7231916392896497319958) (lf 90119)) (node (lf 828746454143238280) (lf 13087719478) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759956) (lf 123158993305676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 882796796832153638) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 40134926016521) (lf 3408145) (lf 1071965570347876384) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 6420151563962208682000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7084382990303170461848) (lf 7084360464600666636328) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1843353) (lf 9002677715489687502856) (lf 1843353) (lf 1843353))) (node (node (lf 87420906365063) (lf 3440955) (lf 7305793455477668479024) (lf 87420906365063)) (node (lf 26941055082509) (lf 116558433779736) (lf 26941055082509) (lf 26941055082509)) (node (lf 565315) (lf 9371909855430677545006) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1071933684510359564) (lf 1925351) (lf 1925351))) (node (node (lf 10182981059645284720644) (lf 3195253) (lf 9076897092324469669996) (lf 10182981059645284720644)) (node (lf 35737416622097) (lf 98966650126366) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 747682759690207244) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 7674521155976508391444) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597587) (lf 135256306679992) (lf 8781541974282720559126) (lf 1597587)) (node (lf 855771350710796430) (lf 15033983072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 93696104730989123407757334) (lf 6641602572536254922782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879316) (lf 891813891691561016) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 110512261111941) (lf 3473695) (lf 6789194542823244169252) (lf 110512261111941)) (node (lf 31338833174565) (lf 117657408552976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1466523) (lf 8265006128515753967656) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 127552475889672) (lf 1728715) (lf 1728715))) (node (node (lf 18143082831881) (lf 3211591) (lf 7305793459875714990136) (lf 18143082831881)) (node (lf 103915728511117) (lf 6641584554839210524696) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412634141899923931268) (lf 9371954894725486215220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 9002947933666353479692) (lf 6778560549) (lf 6778560549))) (node (node (lf 84022336846697872777953286) (lf 3473791) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526737) (lf 117659019165736) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886871693) (lf 891797947900542990) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663150) (lf 6789140490831622602772) (lf 139654017663150) (lf 139654017663150)))) (node (node (node (lf 13221568645) (lf 140203706269886) (lf 1071946878649925664) (lf 13221568645)) (node (lf 10625756950164884619280) (lf 878297596123529256) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9076653869361651826838) (lf 7379508364282998194206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1107994370387132486) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 13624270987) (lf 3309863) (lf 9002902910864219226148) (lf 13624270987)) (node (lf 101716168335497) (lf 6715389541134645952528) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362592287) (lf 7822239236948668891180) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 8707655911099364409352) (lf 8523620447) (lf 8523620447))) (node (node (lf 82209907429036952849072140) (lf 3391829) (lf 9076861034940148318264) (lf 82209907429036952849072140)) (node (lf 61026049777679) (lf 7379481339386699038744) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453641) (lf 9371846814931498893376) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 127552878542862) (lf 7986798631) (lf 7986798631))) (node (node (lf 6715326495144419672198) (lf 878307490117713936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187603) (lf 116559910174766) (lf 3557187603) (lf 3557187603)) (node (lf 7449747527) (lf 747682760361295894) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 7674728321559367811092) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 1098975073886666784) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 900827140072210486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288719541) (lf 8265105202209998159902) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 630578716770140168) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 918813498284261508) (lf 3244337) (lf 8707691956389057855526) (lf 918813498284261508)) (node (lf 8560118005452542083208) (lf 7527136352371890192400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 17114325167) (lf 7379517380278345973806) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600452128) (lf 9002947931467330224136) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 936845489248256140) (lf 3408225) (lf 8781587036667273412678) (lf 936845489248256140)) (node (lf 131403384938639) (lf 9371765728147973521432) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 698139315229851656) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 8781442890692871716878) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31338296188937) (lf 1143997876692082712) (lf 31338296188937) (lf 31338296188937)) (node (lf 64325255864341) (lf 117659958689846) (lf 64325255864341) (lf 64325255864341)) (node (lf 663629) (lf 135250333057056) (lf 663629) (lf 663629)) (node (lf 2007221) (lf 792716001010778134) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 1138821) (lf 140204310192311) (lf 9076590800270807924758) (lf 1138821)) (node (lf 1269907) (lf 13423108168) (lf 1269907) (lf 1269907)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 123159329734800) (lf 1062940781927301158) (lf 123159329734800) (lf 123159329734800))) (node (node (lf 79791760605864921497911300) (lf 3195157) (lf 1107999865461932064) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 7895891089861657165840) (lf 100617059377319) (lf 100617059377319)) (node (lf 1007679) (lf 8264952085320225423400) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 7305586267904576503816) (lf 778315) (lf 778315))) (node (node (lf 96217938911367) (lf 3350935) (lf 8781532981377116962864) (lf 96217938911367)) (node (lf 90673421238059478307651620) (lf 6346391613663047041048) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1614019) (lf 7896026217641687826484) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 7305649320498383061004) (lf 1990891) (lf 1990891))) (node (node (lf 954862087250813074) (lf 3211639) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 26941055115281) (lf 112160789856286) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928820162629) (lf 891797947766325260) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 747678904554356756) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1409359877) (lf 16376496316) (lf 9002947939163911618582) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 878294296917508126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015777091751) (lf 7822194193255813709854) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1071957876786708536) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 6198790635083801870468) (lf 3244321) (lf 1044931881579446308) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 6346391609265000529936) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362575925) (lf 7896161319033439420456) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1107960283042938888) (lf 1810525) (lf 1810525))) (node (node (lf 44532435656719) (lf 3375433) (lf 9076680890955053170744) (lf 44532435656719)) (node (lf 6936768500368374268044) (lf 8264898033328603856920) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839069255) (lf 7896071254737473241142) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 8781713105571002810380) (lf 15638241445) (lf 15638241445))) (node (node (lf 87421443301523) (lf 878285499884830736) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751766697) (lf 98967589650476) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510062301325) (lf 1071941932995690510) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976913) (lf 8707601874500905631764) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 11074183301) (lf 8523620417) (lf 891803990382395424) (lf 11074183301)) (node (lf 319523) (lf 900827139132686376) (lf 319523) (lf 319523)) (node (lf 31339772813337) (lf 7379517371482252951582) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248573974) (lf 1071971070926241872) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 42334217707533) (lf 3391789) (lf 9002947946860493013028) (lf 42334217707533)) (node (lf 97318121808009) (lf 9371720687753653223440) (lf 97318121808009) (lf 97318121808009)) (node (lf 8523341879) (lf 7822284272944942678060) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 7674674271766769500168) (lf 6376054815) (lf 6376054815))) (node (node (lf 97316511015053) (lf 3424599) (lf 1044949475913236548) (lf 97316511015053)) (node (lf 91277957943850287122169870) (lf 9371729699350954491928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12101424440460528091144) (lf 9371864829330008408128) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257863) (lf 6493992582353198022670) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026205551489900678) (lf 963877532305375248) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16308936883) (lf 100067638165556) (lf 16308936883) (lf 16308936883)) (node (lf 5033746447) (lf 1062934734277804054) (lf 5033746447) (lf 5033746447)) (node (lf 16577880243) (lf 7674737328758622568468) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 936849882931986464) (lf 11208302727)) (node (lf 125905692598437) (lf 1008911880586788928) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526455) (lf 7084324435803647606824) (lf 12953526455) (lf 12953526455)) (node (lf 1843415) (lf 639585916024897544) (lf 1843415) (lf 1843415))) (node (node (lf 918828891648401540) (lf 3473717) (lf 8707755006783841157158) (lf 918828891648401540)) (node (lf 3154485291) (lf 7527172381168909221904) (lf 3154485291) (lf 3154485291)) (node (lf 35737953509409) (lf 7527136368864564609070) (lf 35737953509409) (lf 35737953509409)) (node (lf 843877) (lf 8781713103371979554824) (lf 843877) (lf 843877))) (node (node (lf 1543675923) (lf 3539297) (lf 1099005865715728454) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 7896071238244798824472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638077641) (lf 747682759421771784) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 7674737325460087685134) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330428900450345598984) (lf 11274838056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93091568025198314593337364) (lf 112163071557696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 828752501791981604) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 936831191234117654) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138823) (lf 16577896633) (lf 1044936278686498838) (lf 1138823)) (node (lf 34636831121423) (lf 13691805772) (lf 34636831121423) (lf 34636831121423)) (node (lf 65424767508503) (lf 6346436652957855711262) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 828759098861748272) (lf 5839167571) (lf 5839167571))) (node (node (lf 84122371432583) (lf 3211543) (lf 1071986461069115424) (lf 84122371432583)) (node (lf 127005875298439) (lf 94567664025616) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564861) (lf 7527091329569755938856) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 8781325793804024987656) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 783713206245908618) (lf 3547567) (lf 8781541988576371720240) (lf 783713206245908618)) (node (lf 97318390292645) (lf 7084261376612771282968) (lf 97318390292645) (lf 97318390292645)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 7674638245168773726220) (lf 1990819) (lf 1990819))) (node (node (lf 1237015) (lf 3342711) (lf 1237015) (lf 1237015)) (node (lf 3288702993) (lf 139648580960286) (lf 3288702993) (lf 3288702993)) (node (lf 59928551661581) (lf 1062934733606715404) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 891794094777696276) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 2483134469) (lf 2089087) (lf 1108013061749260310) (lf 2483134469)) (node (lf 35736342749201) (lf 900806791725080606) (lf 35736342749201) (lf 35736342749201)) (node (lf 100617327796375) (lf 6641611579735509680158) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416725) (lf 936856485035114564) (lf 16443416725) (lf 16443416725))) (node (node (lf 7379454317793767399558) (lf 3227941) (lf 1044936279626022948) (lf 7379454317793767399558)) (node (lf 31339370061833) (lf 7084261372214724771856) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559213) (lf 8264925065921484406828) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 8781388844198808289288) (lf 15101305045) (lf 15101305045))) (node (node (lf 44531361882121) (lf 3490125) (lf 1044949475107930168) (lf 44531361882121)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575462789314) (lf 7896125297933001785398) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 675618011578810382) (lf 16443547845) (lf 16443547845))) (node (node (lf 118208171548823) (lf 711647910458277904) (lf 118208171548823) (lf 118208171548823)) (node (lf 7084346957107568115856) (lf 116559775957036) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130305886822541) (lf 882790749048438804) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449747505) (lf 8781397857995132813332) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1006706695) (lf 3195139) (lf 1107976775717404704) (lf 1006706695)) (node (lf 1368227) (lf 810742501865848876) (lf 1368227) (lf 1368227)) (node (lf 35737953542185) (lf 7527136360068471586846) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430134423) (lf 134155989114996) (lf 14430134423) (lf 14430134423))) (node (node (lf 9887797121270329483268) (lf 3522861) (lf 1108013062688784420) (lf 9887797121270329483268)) (node (lf 128104447385737) (lf 7379481334988652527632) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953575607) (lf 7896125292435443646508) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1044942874816839688) (lf 17114603743) (lf 17114603743))) (node (node (lf 114910844559503) (lf 3359067) (lf 1071984267817238596) (lf 114910844559503)) (node (lf 131403519221931) (lf 7527082313574408159256) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399367) (lf 9371900864724097204300) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 7674584203072756809742) (lf 16040911015) (lf 16040911015))) (node (node (lf 13745439023113) (lf 13087473688) (lf 13745439023113) (lf 13745439023113)) (node (lf 8929043885775664726162) (lf 116560312827956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322848423588385046542) (lf 101165472088096) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1675403390463279156) (lf 8781587009179482718228) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 13355835527) (lf 3457291) (lf 1107986671322202144) (lf 13355835527)) (node (lf 125905692565637) (lf 1144024264971190339) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115288703129) (lf 8264916056523206393896) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761433) (lf 6051198663690790535176) (lf 1761433) (lf 1761433))) (node (node (lf 3154255887) (lf 3424567) (lf 1108013062823002150) (lf 3154255887)) (node (lf 11745452171) (lf 92369177608216) (lf 11745452171) (lf 11745452171)) (node (lf 96716463925156082222497824) (lf 9371810776238875213870) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843843) (lf 666609712812425228) (lf 843843) (lf 843843))) (node (node (lf 12013723795) (lf 3309923) (lf 1062977069367787600) (lf 12013723795)) (node (lf 1450033) (lf 7896125281440327368728) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 936833943771676680) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1108013061212389390) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893333) (lf 13087637548) (lf 10268893333) (lf 10268893333)) (node (lf 134702322573461) (lf 139650862661696) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 127554355945508) (lf 5436448841) (lf 5436448841)) (node (lf 13798732086116386390070) (lf 1107967979624333334) (lf 13798732086116386390070) (lf 13798732086116386390070))))) (node (node (node (node (lf 1204363) (lf 2007273) (lf 1044942875756363798) (lf 1204363)) (node (lf 86441664369572614550798350) (lf 14362001475) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 93694038668630720082395158) (lf 7895963155152276619294) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 936845489918836784) (lf 1744981) (lf 1744981))) (node (node (lf 84122371432581) (lf 3424537) (lf 1108019656671526944) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 105562780467216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564851) (lf 9371765736944066543656) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 828737101985218568) (lf 1810587) (lf 1810587))) (node (node (lf 9346855575561) (lf 3260741) (lf 1099005864239333424) (lf 9346855575561)) (node (lf 130303739125901) (lf 8264852997332330070040) (lf 130303739125901) (lf 130303739125901)) (node (lf 97926681115943859833552900) (lf 7896107282434980642868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 7674674273965792755724) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362477585) (lf 105564391079976) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323595) (lf 747682759824424974) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 1071938082556870676) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 4630814725) (lf 140204310388927) (lf 828752495148040224) (lf 4630814725)) (node (lf 53328528744465) (lf 1144001175226966046) (lf 53328528744465) (lf 53328528744465)) (node (lf 7010591510958326464662) (lf 8264925058224903012382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1107993270875504708) (lf 1761367) (lf 1761367))) (node (node (lf 80396297311661228071944203) (lf 3162407) (lf 1044942876695887908) (lf 80396297311661228071944203)) (node (lf 128104447402149) (lf 6420223621556246741008) (lf 128104447402149) (lf 128104447402149)) (node (lf 1548461) (lf 7896017206044386557996) (lf 1548461) (lf 1548461)) (node (lf 1810637) (lf 7231916385199915925512) (lf 1810637) (lf 1810637))) (node (node (lf 26940249612297) (lf 3440975) (lf 1062977067757174840) (lf 26940249612297)) (node (lf 61026184060967) (lf 9371720692151699734552) (lf 61026184060967) (lf 61026184060967)) (node (lf 1035945575395639430) (lf 9371954895824997842998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 792711602964267022) (lf 7986864231) (lf 7986864231))) (node (node (lf 118208171532435) (lf 783705504496336912) (lf 118208171532435) (lf 118208171532435)) (node (lf 864788446912512144) (lf 100067235512366) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8707800064226900869260) (lf 1062934734143586324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 663601) (lf 7674674278363839266836) (lf 663601) (lf 663601)))) (node (node (node (lf 1543626759) (lf 3293443) (lf 936845484885409824) (lf 1543626759)) (node (lf 29140078370853) (lf 878301994572759086) (lf 29140078370853) (lf 29140078370853)) (node (lf 11511056563710617616424) (lf 7527172388865490616350) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14430036119) (lf 1108015258624950299) (lf 14430036119) (lf 14430036119))) (node (node (lf 112709673787525) (lf 3457327) (lf 1044931881713664038) (lf 112709673787525)) (node (lf 128105521160329) (lf 9371729694952907980816) (lf 128105521160329) (lf 128105521160329)) (node (lf 12819292335) (lf 7822230230848925761582) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 8781541966586139164680) (lf 17114587295) (lf 17114587295))) (node (node (lf 114910844559497) (lf 3490139) (lf 9003074065242245660740) (lf 114910844559497)) (node (lf 105015240155279) (lf 7084369463003828371480) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512009) (lf 9371909876321398472788) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 9002749776382260445198) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31337759301641) (lf 878301993096364056) (lf 31337759301641) (lf 31337759301641)) (node (lf 64324987412517) (lf 105565330604086) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879004368910) (lf 15570526240) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662517) (lf 1108013061615042580) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 7305658333200028598407) (lf 3260685) (lf 1071964470836232224) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 83572547584016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288604825) (lf 7527055300772736909352) (lf 106115288604825) (lf 106115288604825)) (node (lf 1745097) (lf 7674512142180183867400) (lf 1745097) (lf 1745097))) (node (node (lf 3154370575) (lf 3211577) (lf 1044936280431329328) (lf 3154370575)) (node (lf 26941055131685) (lf 100065759117336) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115624304824) (lf 7822338317239982850094) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 792710503452639244) (lf 1925349) (lf 1925349))) (node (node (lf 46732801122323) (lf 3482023) (lf 9076861048134287851600) (lf 46732801122323)) (node (lf 3288719405) (lf 9371909843336049639448) (lf 3288719405) (lf 3288719405)) (node (lf 614411) (lf 1107970729612066824) (lf 614411) (lf 614411)) (node (lf 7315497005) (lf 6051207677487115059220) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094446217) (lf 12080930868) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996881045) (lf 123158724870216) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 1071946879522947108) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 7305649325995941199894) (lf 16577880279) (lf 16577880279)))))) (node (node (node (node (node (lf 155659) (lf 16577781975) (lf 7305703369191469744150) (lf 155659)) (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 139651667968076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085524113) (lf 891803996086911014) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 40134926082057) (lf 3440913) (lf 1107994367903711264) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 6641512492847125954576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 499755) (lf 7379508369780556333096) (lf 499755) (lf 499755)) (node (lf 1646745) (lf 675614713043927048) (lf 1646745) (lf 1646745))) (node (node (lf 96216999387271) (lf 3473723) (lf 7674728336952530599984) (lf 96216999387271)) (node (lf 59926672416805) (lf 117657945423896) (lf 59926672416805) (lf 59926672416805)) (node (lf 581699) (lf 9371954891426951331886) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1107962482066194444) (lf 1990887) (lf 1990887))) (node (node (lf 99516071190661) (lf 3277173) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362477615) (lf 100066161770526) (lf 4362477615) (lf 4362477615)) (node (lf 44535388921925) (lf 792718755963994124) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 1044917586854330388) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 7158066364012550996100) (lf 1040507) (lf 1044949472826228758) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 17046986878) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107957927) (lf 6715389548831227346974) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 936849887965347896) (lf 14295916741) (lf 14295916741))) (node (node (lf 92919001391241) (lf 3490079) (lf 7231916400593078714404) (lf 92919001391241)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 1400987) (lf 7527172394363048755240) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 1062924286098145288) (lf 1728667) (lf 1728667))) (node (node (lf 26939175854089) (lf 3227975) (lf 7674728341350577111096) (lf 26939175854089)) (node (lf 130304007577741) (lf 6715371531134182948888) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412670170696942895236) (lf 7379562420672666271798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 9076734909961325903884) (lf 15906709733) (lf 15906709733))) (node (node (lf 84023517438318590189256710) (lf 3506559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783081) (lf 123156577386536) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510062301381) (lf 936833944174329870) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017630382) (lf 7305649324896429572116) (lf 139654017630382) (lf 139654017630382)))) (node (node (node (lf 10000375941) (lf 1148553160883421374) (lf 1107975676205760544) (lf 10000375941)) (node (lf 87046201075363972919787536) (lf 878300894658461736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 127557308735568) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 13624500363) (lf 3326247) (lf 1044949473765752868) (lf 13624500363)) (node (lf 128105521160359) (lf 7084324422609508073488) (lf 128105521160359) (lf 128105521160359)) (node (lf 8523358271) (lf 7896026213243641315372) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 8781442887394336833544) (lf 6510338079) (lf 6510338079))) (node (node (lf 82209907429036952849072136) (lf 3424597) (lf 7674737355146901635140) (lf 82209907429036952849072136)) (node (lf 91276186993368266130636814) (lf 7527055291976643887128) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120437257) (lf 7822338327135587500096) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1071934784021987342) (lf 6912794663) (lf 6912794663))) (node (node (lf 7895918115861830975622) (lf 900799095143686160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7717953587) (lf 117659421818926) (lf 7717953587) (lf 7717953587)) (node (lf 5436399631) (lf 792718756635082774) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 1044942875622146068) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 1107982273275625504) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12416639157) (lf 9371909846634584522782) (lf 12416639157) (lf 12416639157)) (node (lf 15101255893) (lf 6493884492663606050824) (lf 15101255893) (lf 15101255893))) (node (node (lf 7527046280383705464964) (lf 3375413) (lf 8781478932684030279718) (lf 7527046280383705464964)) (node (lf 8560118009301034123400) (lf 7822284257551779889168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 17114325151) (lf 7896026214343152943150) (lf 17114325151) (lf 17114325151)) (node (lf 15101321425) (lf 1062977064535949320) (lf 15101321425) (lf 15101321425))) (node (node (lf 936845489248256136) (lf 3440993) (lf 9002947965552190685254) (lf 936845489248256136)) (node (lf 131404458745999) (lf 7379562404179991855128) (lf 131404458745999) (lf 131404458745999)) (node (lf 15638012101) (lf 698140414741495816) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 7674674275065304383502) (lf 1925227) (lf 1925227))) (node (node (lf 10330320810210796666888) (lf 10603749406) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 135248185573408) (lf 5436448785) (lf 5436448785)) (node (lf 16443547829) (lf 828744798566613014) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1204357) (lf 9372058511608756486326) (lf 7231952421693516349462) (lf 1204357)) (node (lf 1269899) (lf 13422362691) (lf 1269899) (lf 1269899)) (node (lf 34638441930791) (lf 123159664394326) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159329702032) (lf 1071947981182058534) (lf 123159329702032) (lf 123159329702032))) (node (node (lf 79791760605869319544422404) (lf 3277077) (lf 129757942218784) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 9371630615761105649680) (lf 96218610196615) (lf 96218610196615)) (node (lf 417835) (lf 9371756729744811786280) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 7674521149379438624776) (lf 1007711) (lf 1007711))) (node (node (lf 6420178585566483398790) (lf 3375425) (lf 7674737344151785357360) (lf 6420178585566483398790)) (node (lf 90673421184014633310388236) (lf 6420178589958019465240) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 7674584201973245181964) (lf 1925315) (lf 1925315))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288703017) (lf 116558836432926) (lf 3288703017) (lf 3288703017)) (node (lf 44535388872717) (lf 936833944040112140) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 792714901499150356) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483101701) (lf 16376365244) (lf 9076734915458884042774) (lf 2483101701)) (node (lf 18144022437905) (lf 774708756708950046) (lf 18144022437905) (lf 18144022437905)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482325) (lf 891820483057057819) (lf 16443482325) (lf 16443482325))) (node (node (lf 7379382255801213173892) (lf 3277089) (lf 9002803831672416895012) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 6420178585559972954128) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362575917) (lf 9371900844932887904296) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 6493992579054663139336) (lf 6510321749) (lf 6510321749))) (node (node (lf 44533509398543) (lf 3375437) (lf 7674737348549831868472) (lf 44533509398543)) (node (lf 8707709976289488486564) (lf 9371702677753190219800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6912925767) (lf 8265006136212335362102) (lf 6912925767) (lf 6912925767)) (node (lf 16443613413) (lf 9076861010750892507148) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615582834835) (lf 10939924496) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318390276241) (lf 100067101294636) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323533) (lf 698140415546802196) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976881) (lf 8781388850795878055956) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 13221666949) (lf 794689) (lf 936839987327189024) (lf 13221666949)) (node (lf 352291) (lf 1008913530189774888) (lf 352291) (lf 352291)) (node (lf 35737953558569) (lf 7527091324072197799966) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038389123694614) (lf 1098992668690514000) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 9887652990688889487364) (lf 3440941) (lf 9076734923155465437220) (lf 9887652990688889487364)) (node (lf 128104984289445) (lf 6641611572038928285712) (lf 128104984289445) (lf 128104984289445)) (node (lf 4228243487) (lf 8265006130714777223212) (lf 4228243487) (lf 4228243487)) (node (lf 778271) (lf 1044936277746974728) (lf 778271) (lf 778271))) (node (node (lf 114908697059469) (lf 3473751) (lf 8707800059272789360708) (lf 114908697059469)) (node (lf 91277957943850287122137102) (lf 6715425574329711493144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512069) (lf 8265096213702441074752) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 6789140487533087719438) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551422750854) (lf 1143993478645571600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 7449862215) (lf 90170355646496) (lf 7449862215) (lf 7449862215)) (node (lf 1108019665060905138) (lf 1044943975133790228) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13355786375) (lf 3260681) (lf 127555697311776) (lf 13355786375)) (node (lf 125906229469349) (lf 1008913531800387648) (lf 125906229469349) (lf 125906229469349)) (node (lf 12416639145) (lf 7379472340983537303592) (lf 12416639145) (lf 12416639145)) (node (lf 15101255833) (lf 6051171642093026263048) (lf 15101255833) (lf 15101255833))) (node (node (lf 1171471) (lf 3522869) (lf 1044949473899970598) (lf 1171471)) (node (lf 11745468587) (lf 9371864802941729341456) (lf 11745468587) (lf 11745468587)) (node (lf 4362543153) (lf 7822284274044454305838) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 9076861008551869251592) (lf 942181) (lf 942181))) (node (node (lf 10134659219) (lf 3162467) (lf 1108013064970485830) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 8265006119719660945432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399305) (lf 792718755695558664) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 8707754993589701623822) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330428900450345582600) (lf 13087604776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101716973740197) (lf 116561118134336) (lf 101716973740197) (lf 101716973740197)) (node (lf 794705) (lf 828752499644497956) (lf 794705) (lf 794705)) (node (lf 65428660084791) (lf 127553415413782) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 1204359) (lf 2023657) (lf 8781478923887937257494) (lf 1204359)) (node (lf 86440483642843358226989070) (lf 14228414548) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 30239992635415) (lf 6641584558137745408030) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 828759096714264624) (lf 14295916691) (lf 14295916691))) (node (node (lf 92918464454791) (lf 3277079) (lf 1108015258624950304) (lf 92918464454791)) (node (lf 6715398561535624495238) (lf 95667175669776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548467) (lf 7822239234749645635624) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 738665108095631368) (lf 1827037) (lf 1827037))) (node (node (lf 783713206245908614) (lf 3178821) (lf 1044949474571059248) (lf 783713206245908614)) (node (lf 97318390292621) (lf 7379409281792660979736) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1044931879968833548) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17044108140563) (lf 3449251) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737416572945) (lf 94569274638376) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114947140) (lf 1071941932861472780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909359) (lf 936830091722489876) (lf 909359) (lf 909359)))) (node (node (node (lf 4630618117) (lf 8523800687) (lf 9076861016248450646038) (lf 4630618117)) (node (lf 53328528793617) (lf 900827138461597726) (lf 53328528793617) (lf 53328528793617)) (node (lf 135801968418967) (lf 7084333437505344225310) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 127556503429188) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 7379454317793767399556) (lf 3260709) (lf 8781478931584518651940) (lf 7379454317793767399556)) (node (lf 10920724719606218129416) (lf 7379409277394614468624) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1581245) (lf 9371729710346070769708) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037))) (node (node (lf 26940249612301) (lf 3539277) (lf 8707800052675719594040) (lf 26940249612301)) (node (lf 8707709976289488437388) (lf 7084324427007554584600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 963880284776317062) (lf 8265060179407863906358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 6051207674188580175886) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615582834823) (lf 878288798419763216) (lf 100615582834823) (lf 100615582834823)) (node (lf 864788446912544936) (lf 117659287601196) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306960629901) (lf 891797948303196180) (lf 130306960629901) (lf 130306960629901)) (node (lf 893009) (lf 7674638249566820237332) (lf 893009) (lf 893009)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 828759092217905184) (lf 1543577607)) (node (lf 1400995) (lf 900814494413422636) (lf 1400995) (lf 1400995)) (node (lf 35737953542169) (lf 7896071241543333707806) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038151) (lf 135255500742774) (lf 14967038151) (lf 14967038151))) (node (node (lf 95117487743115) (lf 3359023) (lf 8781713118765142343716) (lf 95117487743115)) (node (lf 101716705222793) (lf 7527055287578597376016) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953575599) (lf 7896161321232462676012) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 8707745983091911983112) (lf 15101321375) (lf 15101321375))) (node (node (lf 97316510998665) (lf 3391835) (lf 1099005865581510724) (lf 97316510998665)) (node (lf 105015240155303) (lf 7896017195049270280216) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 8265105227498765598796) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 1044925283033186318) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 711652308504789016) (lf 31337759301653) (lf 31337759301653)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 12322920481182422974478) (lf 107762541953056) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 13724904574675183108148) (lf 9076734914359372414996) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208417415) (lf 3178765) (lf 891820483057057824) (lf 11208417415)) (node (lf 6641602578041397330052) (lf 1144024269602144328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953526453) (lf 9371720700947792756776) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 6789068426640514777096) (lf 15101239497) (lf 15101239497))) (node (node (lf 25840603750411) (lf 3473719) (lf 8781713119864653971494) (lf 25840603750411)) (node (lf 15772016811) (lf 94568200896536) (lf 15772016811) (lf 15772016811)) (node (lf 106115691389105) (lf 7527172397661583638574) (lf 106115691389105) (lf 106115691389105)) (node (lf 942115) (lf 6493920523659648335884) (lf 942115) (lf 942115))) (node (node (lf 14161207443) (lf 3285391) (lf 1071984268622544976) (lf 14161207443)) (node (lf 26941189365801) (lf 9371864807339775852568) (lf 26941189365801) (lf 26941189365801)) (node (lf 1663051) (lf 127553751810056) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 8781713106670514438158) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101715094462601) (lf 11678277678) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447589) (lf 112163608428616) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 1062939682415673380) (lf 6510223437) (lf 6510223437)) (node (lf 13798700558169410289718) (lf 6125057705276382412822) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1335435) (lf 16443580601) (lf 8781532967083465801750) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 14362894422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 93696104730989123407855654) (lf 8264898036627138740254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158341) (lf 127555161251888) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 92918464454789) (lf 3359007) (lf 7305658340891777351716) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 109960827043856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564843) (lf 7379562412976084877352) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 882780298318970888) (lf 1827027) (lf 1827027))) (node (node (lf 18143082831885) (lf 3293509) (lf 1108013063494090800) (lf 18143082831885)) (node (lf 103915728511141) (lf 9371657641756916432920) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713432342661) (lf 8265060178308352278580) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 8781478918390379118604) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (node (lf 91880723694654925561987088) (lf 109962437656616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912724082829) (lf 792718756098211854) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 1107966880112705556) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 9463472261) (lf 140204243271902) (lf 891802890870751264) (lf 9463472261)) (node (lf 53330676293657) (lf 774711505823563816) (lf 53330676293657) (lf 53330676293657)) (node (lf 9076653869361651925158) (lf 9371729702649489375262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 127556637646918) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 9597722763) (lf 3211559) (lf 7674737337554715590692) (lf 9597722763)) (node (lf 101716705222823) (lf 7084306408210998558736) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911))) (node (node (lf 44532435656713) (lf 3457359) (lf 1071984267011932216) (lf 44532435656713)) (node (lf 61026184060943) (lf 6641611576436974796824) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 828740400520101902) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 878297594512916496) (lf 100615985488007) (lf 100615985488007)) (node (lf 864788446778294416) (lf 105564793733166) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707854109071898132620) (lf 1071938082556829716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260282928) (lf 1044936278552281108) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 127555160375328) (lf 2617368583)) (node (lf 55528894341157) (lf 900815593925050414) (lf 55528894341157) (lf 55528894341157)) (node (lf 11511025036863824265240) (lf 7896107270340352737310) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16577650839) (lf 1108015261108060268) (lf 16577650839) (lf 16577650839))) (node (node (lf 112711552868493) (lf 3506479) (lf 9076590809066900946982) (lf 112711552868493)) (node (lf 6789194545579406164104) (lf 7084369458605781860368) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819292319) (lf 7896017207143898185774) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1044949471886704648) (lf 1843297) (lf 1843297))) (node (node (lf 792713258540826760) (lf 3539291) (lf 9076861041537218084932) (lf 792713258540826760)) (node (lf 131403519221903) (lf 7379517368183718068248) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 129752774959212) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 7305703364793423233038) (lf 15638257833) (lf 15638257833))) (node (node (lf 18143619751945) (lf 900827138058944536) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538930286629) (lf 109963377180726) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 129752774836256) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 8781713109969049321492) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1122313) (lf 3293453) (lf 1107993268392067104) (lf 1122313)) (node (lf 8412526040113556504708) (lf 5829855753602429288464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526441) (lf 8264925063722461151272) (lf 12953526441) (lf 12953526441)) (node (lf 1745049) (lf 1044916486537379848) (lf 1745049) (lf 1745049))) (node (node (lf 81604190059559036492267526) (lf 3277113) (lf 8707691961886615994416) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 105563317338136) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115624304816) (lf 9371864819434403758126) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990885) (lf 828739301008474124) (lf 1990885) (lf 1990885))) (node (node (lf 46732801155093) (lf 3506545) (lf 1071986469256413292) (lf 46732801155093)) (node (lf 35737416622121) (lf 92369580261406) (lf 35737416622121) (lf 35737416622121)) (node (lf 15772262603) (lf 698136016963354636) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 6789077440436839301140) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268876937) (lf 12080144436) (lf 10268876937) (lf 10268876937)) (node (lf 134702322458773) (lf 139651399532616) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436416017) (lf 1107975678689460260) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 7674584207470803320854) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 7674638250666331865110) (lf 77978150488493595035746308)) (node (lf 253979) (lf 12885450816) (lf 253979) (lf 253979)) (node (lf 9002857884217955877012) (lf 117661971955796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 936839992360697894) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 79790579942186610048679940) (lf 3457297) (lf 127557308121120) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 6715299469142098378768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516147) (lf 7822230227550390878248) (lf 516147) (lf 516147)) (node (lf 1008923978503880856) (lf 6789077433839769534472) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 96217938927759) (lf 3506491) (lf 1044942877501194288) (lf 96217938927759)) (node (lf 59926672416781) (lf 123155503644696) (lf 59926672416781) (lf 59926672416781)) (node (lf 614467) (lf 7084369478396991160372) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 6493992581253686394892) (lf 1892547) (lf 1892547))) (node (node (lf 810731505810817156) (lf 3309941) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3288719377) (lf 105563719991326) (lf 3288719377) (lf 3288719377)) (node (lf 42336231399437) (lf 828747552983023628) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 8707538824106122330132) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1089541) (lf 1007731) (lf 8707800033984021921814) (lf 1089541)) (node (lf 999903581552459926) (lf 17046683715) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717107957911) (lf 7084324430306089467934) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416787) (lf 127555698122808) (lf 16443416787) (lf 16443416787))) (node (node (lf 110511187435657) (lf 3522847) (lf 7305703376888051138596) (lf 110511187435657)) (node (lf 31339370061863) (lf 139647641436176) (lf 31339370061863) (lf 31339370061863)) (node (lf 855787295240175770) (lf 7896107275837910876200) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 1071931485487104008) (lf 1663131) (lf 1663131))) (node (node (lf 44531361898505) (lf 3293511) (lf 1044942878038065208) (lf 44531361898505)) (node (lf 103915460010125) (lf 7084306412609045069848) (lf 103915460010125) (lf 103915460010125)) (node (lf 8412670172895966150788) (lf 7527136373262611120182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1062977064804384780) (lf 16443580645) (lf 16443580645))) (node (node (lf 84023517546404981246148614) (lf 3539327) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318524493969) (lf 139649252048936) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306155323589) (lf 127553751859214) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 7674584206371291693076) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 11074117765) (lf 1040481) (lf 792724797103849504) (lf 11074117765)) (node (lf 10625756967207516176400) (lf 878301994170105896) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 35737953558581) (lf 9371756724247253647390) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617996332616565440534) (lf 1062963871671484496) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 7453250302387237781643) (lf 3424553) (lf 8707800041680603316260) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 7379472327789397770256) (lf 128104447402121) (lf 128104447402121)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 778327) (lf 7231952413996934955016) (lf 778327) (lf 778327))) (node (node (lf 82209907429036952849055752) (lf 3359063) (lf 8707755023276515573828) (lf 82209907429036952849055752)) (node (lf 91277957943850287122169894) (lf 7895990173451506008088) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1477224663142154308) (lf 7896125303430559924288) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040927463) (lf 1107963581577822222) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551489900690) (lf 954870333050617872) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12282405043) (lf 123156980039726) (lf 12282405043) (lf 12282405043)) (node (lf 7449747471) (lf 828747553654112278) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 8781532965983954173972) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 882806686598234144) (lf 9597689991)) (node (lf 99517413531813) (lf 1144014369366499382) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288719529) (lf 9371954882630858309662) (lf 106115288719529) (lf 106115288719529)) (node (lf 1761493) (lf 7674476113383164837896) (lf 1761493) (lf 1761493))) (node (node (lf 918828891648401546) (lf 3391797) (lf 1044942876830105638) (lf 918828891648401546)) (node (lf 8560118009301034107016) (lf 8265006115321614434320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1071984263790706696) (lf 15101305041) (lf 15101305041))) (node (node (lf 936845489248239752) (lf 3473761) (lf 1062977068696698950) (lf 936845489248239752)) (node (lf 7010555477762724118670) (lf 7527136356769936703512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13490495625) (lf 85221278220296) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 8781478919489890746382) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330428900450345598996) (lf 13087522846) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93089501971846011145191444) (lf 139650191573046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 747687708499165220) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 882787994900365334) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335429) (lf 16577896681) (lf 7305739397988488773654) (lf 1335429)) (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229187940496) (lf 1098969578946330662) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 79791760605869320014209030) (lf 3293461) (lf 130857453862944) (lf 79791760605869320014209030)) (node (lf 127005338443943) (lf 86871082516496) (lf 127005338443943) (lf 127005338443943)) (node (lf 1007659) (lf 7084369471799921393704) (lf 1007659) (lf 1007659)) (node (lf 680011) (lf 1044917586049024008) (lf 680011) (lf 680011))) (node (node (lf 711647915559436422) (lf 3440961) (lf 1044943977012838448) (lf 711647915559436422)) (node (lf 90673421238059478307651596) (lf 6641539518842936737816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 8707601870102859120652) (lf 1925283) (lf 1925283))) (node (node (lf 954862087049461892) (lf 3277175) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737416605713) (lf 117658348077086) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 127553751842828) (lf 59928820162573) (lf 59928820162573)) (node (lf 909419) (lf 828743699054985236) (lf 909419) (lf 909419)))) (node (node (node (lf 4630585349) (lf 15839494332) (lf 1062977065475473430) (lf 4630585349)) (node (lf 35736342749209) (lf 819741998096760862) (lf 35736342749209) (lf 35736342749209)) (node (lf 135802102669479) (lf 8264916051025648255006) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 891820488761327684) (lf 16443416773) (lf 16443416773))) (node (node (lf 7379454313395251101828) (lf 3178789) (lf 7305739405685070168100) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 6641539514444890226704) (lf 26940786647049) (lf 26940786647049)) (node (lf 4094074925) (lf 6715398563727063498796) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 7674584199774221926408) (lf 6510321741) (lf 6510321741))) (node (node (lf 18143082815497) (lf 3391821) (lf 1044943977549709368) (lf 18143082815497)) (node (lf 8707655931444491223180) (lf 6420241640352802766872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839052807) (lf 9371810780636921724982) (lf 5839052807) (lf 5839052807)) (node (lf 15906676933) (lf 666610812324053006) (lf 15906676933) (lf 15906676933))) (node (node (lf 87421443301511) (lf 9664225296) (lf 87421443301511) (lf 87421443301511)) (node (lf 106114751766673) (lf 105564659515436) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306960629957) (lf 85222083526676) (lf 130306960629957) (lf 130306960629957)) (node (lf 909393) (lf 1044926382947483668) (lf 909393) (lf 909393)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 127554489204768) (lf 13221798021)) (node (lf 417827) (lf 1144021519011135528) (lf 417827) (lf 417827)) (node (lf 35737953558553) (lf 7896026205547059920926) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134471) (lf 129757942603884) (lf 14430134471) (lf 14430134471))) (node (node (lf 9887797105876965343236) (lf 3457325) (lf 1062977066414997540) (lf 9887797105876965343236)) (node (lf 101716168319113) (lf 6715398548333900709904) (lf 101716168319113) (lf 101716168319113)) (node (lf 8523341871) (lf 9371810775139363586092) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 8781478916191355863048) (lf 8523603999) (lf 8523603999))) (node (node (lf 97316511015049) (lf 3490135) (lf 8781587035567761784900) (lf 97316511015049)) (node (lf 97318524510375) (lf 7084360455804573614104) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147973) (lf 8265105220901695832128) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 7231862345302922264590) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 10939990040) (lf 1253401) (lf 1253401)) (node (lf 16308953267) (lf 109963242962996) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 91269867290656) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 8781541973183208931348) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 1062950674377408544) (lf 10134610055)) (node (lf 99517413499013) (lf 954873085252239432) (lf 99517413499013) (lf 99517413499013)) (node (lf 12416639129) (lf 7822194198753371848744) (lf 12416639129) (lf 12416639129)) (node (lf 1761481) (lf 5534689829625983565832) (lf 1761481) (lf 1761481))) (node (node (lf 25840603766799) (lf 3359031) (lf 8781587019075087368230) (lf 25840603766799)) (node (lf 11611234443) (lf 9371900831738748370960) (lf 11611234443) (lf 11611234443)) (node (lf 4362543137) (lf 7896071250339426730030) (lf 4362543137) (lf 4362543137)) (node (lf 827459) (lf 639588115048153100) (lf 827459) (lf 827459))) (node (node (lf 12013707411) (lf 3195235) (lf 8781713137456840015942) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 9371810764144247308312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 828747552714588168) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1062977064938602510) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122774184073) (lf 11544059948) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 117660629778496) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223377) (lf 891802896575283236) (lf 6510223377) (lf 6510223377)) (node (lf 69826975031351) (lf 1062931982679539734) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1335431) (lf 16577798329) (lf 7305793441184017317910) (lf 1335431)) (node (lf 86441664234464075638292494) (lf 14227767363) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 34638307581975) (lf 6715371534432717832222) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309182611) (lf 882802294390292528) (lf 16309182611) (lf 16309182611))) (node (node (lf 110510650499207) (lf 3375385) (lf 1099009158747635744) (lf 110510650499207)) (node (lf 8486322024707362447522) (lf 98965710602256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548459) (lf 7896026211044618059816) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 747672307484590088) (lf 1810643) (lf 1810643))) (node (node (lf 783713206178758790) (lf 3195205) (lf 1062977067220303920) (lf 783713206178758790)) (node (lf 130304007577771) (lf 7526983234382605828120) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681079912863791333380) (lf 9371810779537410097204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 8781442889593360089100) (lf 1876069) (lf 1876069))) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362477609) (lf 95668786282536) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114947084) (lf 85221680873486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 127553281196052) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 747687700647411744) (lf 2483200005)) (node (lf 53330676293663) (lf 963857187447791646) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015642742935) (lf 7527055295275178770462) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1062957274601717828) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1006739467) (lf 3309861) (lf 7305793448880598712356) (lf 1006739467)) (node (lf 97318121824421) (lf 9371657637358869921808) (lf 97318121824421) (lf 97318121824421)) (node (lf 12685058221) (lf 6715425585324827770924) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 1044926382142177288) (lf 1843421) (lf 1843421))) (node (node (lf 44532435656717) (lf 3359055) (lf 8781587028970692018232) (lf 44532435656717)) (node (lf 1433647) (lf 7895981166252251250712) (lf 1433647) (lf 1433647)) (node (lf 1035937878814244998) (lf 7896161326730020814902) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1044917586451677198) (lf 15369543845) (lf 15369543845))) (node (node (lf 118209782161559) (lf 878294295977984016) (lf 118209782161559) (lf 118209782161559)) (node (lf 797232803100295312) (lf 123156845821996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8707854109071898132676) (lf 936833944576983060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892977) (lf 7231952420594004721684) (lf 892977) (lf 892977)))) (node (node (node (lf 2617319431) (lf 3227907) (lf 882802288551657504) (lf 2617319431)) (node (lf 1466531) (lf 918828892922937388) (lf 1466531) (lf 1466531)) (node (lf 31339638497305) (lf 8265006123018195828766) (lf 31339638497305) (lf 31339638497305)) (node (lf 14967038103) (lf 1071986464089030764) (lf 14967038103) (lf 14967038103))) (node (node (lf 112709673787531) (lf 3408175) (lf 9076861023945032040484) (lf 112709673787531)) (node (lf 128105521225897) (lf 7822203192758487072784) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953575583) (lf 9371900847131911159852) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 8781532959386884407304) (lf 17114587351) (lf 17114587351))) (node (node (lf 114908697043081) (lf 3440987) (lf 1108013064836268100) (lf 114908697043081)) (node (lf 97318524477583) (lf 8264952076524132401176) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 9371909871923351961676) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 8707601871202370748430) (lf 16577781927) (lf 16577781927))) (node (node (lf 18143619768329) (lf 878288798956634136) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339638579237) (lf 123157382692916) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407054862) (lf 108862053597216) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13724904574675183108148) (lf 1062977065341255700) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355901063) (lf 3195149) (lf 936856480001851424) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 963882481382768716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12416622761) (lf 7084333443002902364200) (lf 12416622761) (lf 12416622761)) (node (lf 1843413) (lf 7231790284410349322248) (lf 1843413) (lf 1843413))) (node (node (lf 2080497675) (lf 3506487) (lf 9076861025044543668262) (lf 2080497675)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 869299194305118384) (lf 7822320302841473335342) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 7674512144379207122956) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1220629) (lf 3375473) (lf 1099005866386817104) (lf 1220629)) (node (lf 35737416622125) (lf 9371900836136794882072) (lf 35737416622125) (lf 35737416622125)) (node (lf 630859) (lf 1062934733338279944) (lf 630859) (lf 630859)) (node (lf 1941613) (lf 9076861011850404134926) (lf 1941613) (lf 1941613))) (node (node (lf 10268893321) (lf 11677491246) (lf 10268893321) (lf 10268893321)) (node (lf 101716973625493) (lf 116561655005256) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1071946878649925659) (lf 53331750395921) (lf 53331750395921)) (node (lf 113039213249465437307715638) (lf 6493992586751244533782) (lf 113039213249465437307715638) (lf 113039213249465437307715638))))) (node (node (node (node (lf 1597579) (lf 2007225) (lf 7674737329858134196246) (lf 1597579)) (node (lf 105014031999119) (lf 15033720928) (lf 105014031999119) (lf 105014031999119)) (node (lf 93696104730989123407855638) (lf 9371702681051725103134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 1062946279485440048) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 110510650499205) (lf 3408159) (lf 7674593222366639472676) (lf 110510650499205)) (node (lf 1384489) (lf 112159850332176) (lf 1384489) (lf 1384489)) (node (lf 1564827) (lf 7527136365566029725736) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 891787497707929608) (lf 1827019) (lf 1827019))) (node (node (lf 26939175854093) (lf 3342661) (lf 8781713125362212110384) (lf 26939175854093)) (node (lf 97318390243469) (lf 6346436649659320827928) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670172896167502018) (lf 7896161325630509187124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 7674737324360576057356) (lf 7852564549) (lf 7852564549))) (node (node (lf 47832446984211) (lf 3408255) (lf 47832446984211) (lf 47832446984211)) (node (lf 97318524526761) (lf 112161460944936) (lf 97318524526761) (lf 97318524526761)) (node (lf 130305886871749) (lf 828747553117241358) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 6125057704176870785044) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 10000343173) (lf 140204243271870) (lf 936838887815544864) (lf 10000343173)) (node (lf 53330676293649) (lf 878296496611885096) (lf 53330676293649) (lf 53330676293649)) (node (lf 9076653869361651925142) (lf 6715425577628246376478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1062958374113345606) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 13624254603) (lf 3227943) (lf 1044943976207532068) (lf 13624254603)) (node (lf 97318121824393) (lf 7379454313390888255504) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362592311) (lf 9371756731943835041836) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 7674638242969750470664) (lf 6510338135) (lf 6510338135))) (node (node (lf 44533509398537) (lf 3490127) (lf 1108013064030961720) (lf 44533509398537)) (node (lf 25841409253391) (lf 6715398552731947221016) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453701) (lf 7822320312737077985344) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 891790796242812942) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 819734301515366416) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466419) (lf 109962840309806) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 85222217744406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 8781478922788425629716) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 1062946276330831904) (lf 4764852231)) (node (lf 88253503491431971867082756) (lf 954870335063883822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11511056563710617518104) (lf 7896125284738862252062) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135804116164759) (lf 1108015258960576620) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 112711552835717) (lf 3522863) (lf 7674674288259443916838) (lf 112711552835717)) (node (lf 8560118009301034123428) (lf 7379517363785671557136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 17114325175) (lf 9371756733043346669614) (lf 17114325175) (lf 17114325175)) (node (lf 53332689952801) (lf 8707800026287440527368) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 936828446616682632) (lf 3318163) (lf 1044949476047454278) (lf 936828446616682632)) (node (lf 131403384971407) (lf 7527091320773662916632) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027399365) (lf 698134917183275016) (lf 14027399365) (lf 14027399365)) (node (lf 15638241449) (lf 1044931880103051278) (lf 15638241449) (lf 15638241449))) (node (node (lf 31338296188949) (lf 963877532842246168) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638464533) (lf 112162400469046) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 130852286480416) (lf 5436448841) (lf 5436448841)) (node (lf 2007269) (lf 9076861015148939018260) (lf 2007269) (lf 2007269)))) (node (node (node (lf 22541666230281) (lf 3162383) (lf 936857579513495584) (lf 22541666230281)) (node (lf 1368103) (lf 6198790635077291409424) (lf 1368103) (lf 1368103)) (node (lf 12953526425) (lf 9371729708147047514152) (lf 12953526425) (lf 12953526425)) (node (lf 1843401) (lf 8707529810309797806088) (lf 1843401) (lf 1843401))) (node (node (lf 87420906365067) (lf 3359035) (lf 8781478938181588418608) (lf 87420906365067)) (node (lf 59926403964965) (lf 109961363914776) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115624272048) (lf 7896161322331974303790) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876163) (lf 936825693675978764) (lf 1876163) (lf 1876163))) (node (node (lf 10182836929063844724740) (lf 3539315) (lf 1108015266275442796) (lf 10182836929063844724740)) (node (lf 26941189333009) (lf 94568603549726) (lf 26941189333009) (lf 26941189333009)) (node (lf 13758980235) (lf 85221546655756) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 7231799298206673846292) (lf 15906726061) (lf 15906726061))) (node (node (lf 12416393365) (lf 13087703092) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 116561923440716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223377) (lf 792724804284579878) (lf 6510223377) (lf 6510223377)) (node (lf 17114783975) (lf 6494001593950499291158) (lf 17114783975) (lf 17114783975)))))))
set_option maxRecDepth 524288 in
private def p34937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149218ac323062a129a975c95f11851e9e38587a68caf195c32986a8a5d3173c86452e786760a128f1c07923c54b963e187330e294b8e0ec903ea5c31ccc3179262a32f142c8cb52df8e82190c29852dd811a4b6e4af886ea5b307dc221c06901611106220849b0885069602d821103494b5e19b87a2a5ab092c19c828501fa22fc440c98d11014b4e32d8538a5a3003400481c2a59f00240e252cd84960aac142927101194b2e2868532a593092c0b581d5081e0a1c963c1a7118222564ba8894a58b0b6c2b880b2a58701cc29b44099002200c0e344058812125420251d580f247524c5c6590a651fc637b87f112de26644c552c18d2a072e26f8840838f072c00a81c6a57f200c44752bd9d464104158906c9d5339c475483e51d294aee128804704e94ae622b844908a62d6a95bc4931085233e4bd88ce91a7244c46952b585d60d2a959c73704f918ae31586a88453126424986d504514ac626e84e105394abe26d843aa55b1c4c01252ab82da0712954c84716394a9e26b84faa54b032c6014261849200cc1848260a54705b40c652a1817a039294fc84716dd46d610491b50d514a76129929b8eae0a7294cc11105de02f4199529787564a4623e80b4a45f48bc9485295875613f24d3c9a7121312444898908a5272684479c99511e54a46583822d17214a3e23e84f6a45b48b411f823b15f94a36946823904662bc2946cafd045a2e1a945c20d01c54a2605e810ea50f09541778024a50b1044143528389aa13da940c3590f4149fe28280650a611f5e3eb88b524fb25d44c2522983ee48a293dc499094a0caa93cc04d031149de12987530e2949d602b805921d149ce14392718f4a219a937c1750ca61862936c2c30ea601ac14c526b811622c64589269933221a2471c98d11c5499e04589219242265c4335265802a006c0874945932a2512931c50b0ace010c29252618492474c13245178a06145a92fc8af24bb265c490525ba0ba413c1509040a4b31a6c35385b88007000c068525783be17a457f525584920982929cbe9171208bc57f5251825e04f409d8f129b5b07740eb81e31ef92aa61088aa895172a2c54381a114f9358e6d68d6503a2358a6d6c1dd03ae36b2927c879116549363e286a8a497092c030840f050a492622e88bb132e23e23f4c7e91059491e0b68188a48b089c921c4e509c21e8a075c6db09ca210a073c0e7001603aa8cdc4dd2335202e36b880b1081490610384c9032e086291fc207099a03ec10d523d89b21fe442042278412089a91dc4d90da621043a784b50d6e20bc3b48500a4731b4c91a52378d721f84418523589b2210a919c64924632184450522f847608d4578522d960e08e45f8522b8d7620ba280c82d105e1f0c0c8c72d0e29062e0c5800d032113fe12880410e6a0fe4167827a816b140424984fe816702d400480b2a45301a40595227809a148242ac01b002a1b640874853800e215442952258ede1602911c7f910821a743e6522192ca226e4ca889aa41b1ca428f504d8e560aec3b14fe184a610b4162829a822b015c02c8053025e04c408a8f3f20b2412c1ab8051243a420208ac131025e046402a805700a60144286904d1b7e3ccc7f08fe306ae1d6408a853b23b61b6426e8226a3ef14348fb504d826204bc099805700a60144906905b1e8241341ab921d210d223e26f883e90bb22dc0bf885d111d487e32c8538a43b094c3a682c10531486e1e784a6a4330f1c21e5217a3fe23ea90ac3e32195484e00d81c4a4230be41dc520f92ea23f2906c0510a6b143429a520b8a16094402780248b5f1cbc2d7851ea413153c8fc52078b4e1822902c9991115261e42e89869b5736ac35452038e6e013c291520192be24728ffc999116147f62238b228a6b196c2a98534a3f715548fcc74b23e547de32d85530a7122e602583fd0319217e42f88b8818f0834063434f86aa0d3c25351f58a1a14d28f9c50d0a6d47a63ac8368a3c714348f4489da3c622728f8c5d323df218c45151ed8e621e2a8f5c7690f3947a63ac8536a3cf094c14e51e582da070a8f1c99d12c14786176836ca3bf143429d51dd8a1a1d6429d51db84a61d6414e4879931a21e249bc4b509f9246e4ce893691db060448d888d92ea2232432c86511d9476625c882ea3af266448b51d58eb20a6a4a3c961127b26744a3486390c624f2465c99b1195253e4b4894e90c321844a548f7929e25a447b51d3923a257c45b51d18d7616fa8e7c209041a043a8e6c2ed06d1472e382870b0f39472637c86fb0f3925e64318978a38f11cc8c551c584aa095c25351c385da0cc28e0c57f0d5146fe25d8789106146f6037810ea33b12fc8ce51bb90c6221c0a151b984ce12dc19551b7821608a28dac175044d239e4cd88e6a367143c28886a8a363184c31151af8c2619228d6c3ed235146ae1e391a985da12dc25351a782ee079a8d2c0fb1569468e25b83330662099c1dd51a195fe08e454e519f8696123420f519d8782107a8cdc2090362089a8ccc2d70775465e399852492db22bc3d2c99711751e8e3d187030f49044e08980130229237e43288de90a321444b686f691b725ec46d48d5933a23528cac16d0049464e1048228a32324348c7c99d113946364d288a592d222928c5c4b109ed462610386c5098608628c3c57d0b6d46163ba84a50d51) (ReplayFast.packedGroup 6 0x3e9c1f1883b0faa42e4445c0430e52498c33e80b08fab1c7c31087d49077431440d90cb0132205486687bf0e8226044cb89890a561fd23f6d0cb219a42c404c853d218a01642a087ed21721ca42998fa703c20f8c41d90a911f6427c3a6888a91f70aac20892490121222e04c853d218a0b043b1483b83c213b4159846111f623f44cc8975111623044368091010e427c092813104a63d4c41d8f0c90ff265c43f4df180b2074c0b58df0a18f006c08b4df18832190c9638fe0968707f447fc03f016114ce39485329077142c02480bd0a4a009430d862f02d248540c048398da61ba2002c005034514ce3189268853b267447f84908133431414e8099104201e484f824b00e63d4c0368eaf00ee3ff402890b10556076c2078533050622ec4cb8867262e0002299c07700da01e484f8eaf21620aac02880731ea63ff400c8b430e864334207873f219237c419b87a31002200c41c883b045614cc3b080fb182d14ce3a5853296870aac98b927290df2c544378b428ddb1c5c38f86ed24c642e204cd0c5053a208404c4d1b8ee21e824c3c24b05524bf2437c4e10445026685e886f00d201ac04c909f21623ff42078571102a431a04cc0691ffa026468d486fa17a3abc858886f216214140288ffd102a206c86690cb0e82190c20992df0f7e261a81fc725011d21be03a806f213e3d4c155903f024621ba998c70b0f41321e3108c86a65f103c7f04b5183fa00fc056429d853a3abc8628b51265b14343a5855d0a6d475612991d4a5c707bc05850c788824b8c5ae4b51853a3abc86288210ae242f45a881f7218e42c297bc0b516c9431e28288151036433486587410f7e4cb4058829f0eba0b1c16c909f215201942088091118a242c4c987f325ee1edc863532d804e010c01f90b91f4e1c7c1f186210a3220243ea4b518ae242f47fe806321622d440e781d51f4e205401f90cd01620a7c163931b213d2d467fe90b1217a2d4484f840f1a362d7440a844096a30b1c99680b1007e206c7d390b1219610141f18b50a65b3ff485e8d1ba162205440d867303fa433486584051f4e190c1f18d1aa657142c29253298df61e82993cc9111223272992c49706cd2b865708adf1123134c21d849509ed14ee4cb8890853b431429d829ca6331bc4375840f050d4c0628580492601261e49389870fe91bb631886330dda42e229dc8210a7642c415582b3213e4c648544991902a206c86690cb106a1efc3f9453b8a764c2a048c24b012114ee29d9305217914ee02c8815219a14ec84f84111fc222ec4cb886713214c8e0b581a6a5a71d2c286855925a54c861ab921ca63f1c1c3848024a63b0cdc088531b8a0a106496f8fe125d74bac493453b8a764c6690e83571ea64c5e091903ea623006c00680e0a60316cc291521f8b62168435449918fda4c0404647198a1a1d242ac921e8a7742a409d903e853b431429d829d0e3226448634719853a1c64865881d21620aac98b909e86a30d4418b80c105ed0a7637886eb102a433414e909f2616015c20882871176265c43387ed01150a763a6829d260642f23b3c4ed08bd1bb638f90ca853b01643a68253102a433498890c70e2e1bbc37686eb0fda206c04590cb10e21c7c97b890b217224a44c9850b0a624b7c3f9863b1ffa102c14d829d058242a43d890c90ed20d843ce87151082488c1e88766a6271fe438a53118e32206c86547678db6073229dd0c50ece14ec4c8c99126154be62a7876293231c9414f82ab0566427c85482530e9a0a643b1855925f242f23fbc7410a0a4b7c32189270fee261e4af8990923b094c14d453b8a764c4a404c987123914ee988853b0e960a7c129829b0532136c4045317856642a497a87a9219120263a5850d0ab2206c41085390cb610fc24a882a8a771d2c286829f102e42c4155909f04a60a6c404853aa62b245c0445311a17a4c443a69313a13e0aac9855311853e208485882ab0566427c854825325f20a62987c0bd029604423b3d0c5260a1d9a942c45f09de40fa048c7432509023e3b4878a8003023c0008090885f10bc14d530d8a0600bc28c4767a18a42f43b3886f213d4bfe3b487a090df01643f688151042022c86690b110de10444af88c31fc11d9e3b390c525fe4c2e41090b0a6134be490e52ff8e9a094c85e80590a0a1fb440a881b01164334865886910e21d043df89991216260c494899325be14c47fe863b25ee1fcc205829b053a0b0485487b121921da41b0879d10821b6c3e981cd07c64bfa97bc833106a47ac86452698a164bda3b3d0c5260a1d9a48bd269122d4c163a593038a1a156429b4767a18e43143b390bca5f34bd41ab90c90b9e3d4a97bc04d26053f861258745050d25be3a68fe08ecf01643f6808b10e2242c4c98767213e2054866874112de102c40d90cb0f7e1fcc41a90c925ea4bda4b7c767213e1d3412992f88ecf01643f6808b102a1d9a3f6c027005e00ac9824767a19a1d14125850510d221c443789991216257c4b78929118614c414382850fda0cdc37b87650ece43243a387a0a60f1b6c42053059f4e42e4318850b0e524c0e2b28524a4e7092c0ed840f24e6023a980c1e3207d4bfe0b68fa6a5fb0ce414252fb866e045a97cc29b05824bde3db90a8a5eb0d6490e52f384020b5405952f189ca4bbe36d8226a5db002400c87330c5e)) (q (ReplayFast.packedGroup 6 0x3be295bc0990b8a42fa212c069013210948fa899d25860b6c95b52c3a58602c24cec06923ea2672962c0bf0b4246aa961c1f5256f3d342e290aea5671d4429c52b18f66434294dd2eb1fc1109604c842500d247d479c85c520794a162278d0ca4df1d7c40a881b247f1f3438a4425884a4b624cec99d0131427e22284051f4a265c861499da13e42fa212c44500d202644ce92732476029491f928524de4a6c0ef85c5084a3d2a94dc5c51e614a162f68bfaa47f47d491f8098a4e717a404c526f82da4aac0e4926d89ba49a636a9192a4af1d1c8f5523f8f76429a123c0b70062033c12388ad10f52676034809905b2267491d80a5074e49a48db85c50f4617b45fd86d3247e495c7985269a3ea42fa91fc16d2556072426e9192a47701a40fb80ac9de304ac09b8ef0a36f17142e18f58933b0b6403491f5013207dc05683a7133a1e8c85f853f217646dc31892571f5146de3438521233b1b4c35a86e8933b267484fc5c51ea926767a885c72181266e1ac89998ea60a624cbc3e3179d26563ac8538931b04ac0a08f4a8edb1d2c29c40f581ea214a15ed1b30ed90a6e15e829a930f017496a497f80ae4b324b8c2ab24e5222e10489708fef1594445406380c61fda4bdc50b213d256e033895a92eb1d1c3e8497380ae261a4b4c0612631257e28592e492bb019498d49598a0a4b7a4abc065265d255691d9238842b081c10a421b840e086a132c24904c9097e124825e84c70924131451b8a06146a49fc44723390876103821c8433081c10c4217840e085a141c24b050514c62828530850b092c142491389c246da41bc825106d229e48988a69113244c444493392d224fa485c969126521c6485887090b7257c42d492792be249a43ec95f10f902ee4bd80ba926325ec498488792f6221a474c99511d1231e4ca88c69203266c480485993362162497c99b125d240e4ce890291df267447748ad92ea22b2455c98d115521de4cc8876909f265c42747c192fe1f0237bc9730ded1a4e4ae869292a7255c349490592b21a4a481c9530d2524064aa86928923240c2484873920a124242cc901092102ee43980ba800f2164003485790ae001a427c84f000d216e42d8006a44f1d44965522584024b127f0c0651fc1485628692c2a41b094c958520384a24aca8fbc25324d9098638e8260a3b7144493751bf8da64ada8d5c50f24494626366923ea19b142c913453580ee14d22d7c50b0b5d432e285920ca19301dc8fb504d8e9a413217bc25505ed0a661298298852f094c14b45818a1e1602862c237231109f6128827c84f7094413d427784a209da13cc25104f10a5612982948a43142c29045278a16149a29cc50d0a710f4e12b83d28c33144430c427584a209d2112c209044908ae104822a8447082411145238a16148a28fc50b0a3d19863aa866092df01d44b7435184aa0d4285ec0712641202e26f880aa17301e48ed50b18a16480a854c6bb237d427e2d485229ffb2c243c98af69f4f06ac012433581fe0092197c32f092e0cd24adc2d5029e02aa483c6930922241c4ad4aa982522aa27a9c06d1e1b1d448f94eaf8e5e4c025aac4db2355241e4b4890693270f540c649918afe16f24c7c14f021d262e021856725b126260e4801b0221261627384609307030c088483b8d2620ec3244981801604424b8c2532562088a212c4eb25ed0a6e129829b053210941a7442f84a610ba4a5c7551315250e4cd894291ff0f540c0476da49a1aa40ba86188c6b01e48ee462b8c6a18aa28cc5030a310a1e125828686a31db41a848fd86b223e247dc11b011523e603a825308724a6a462c24b25cd22ee349883b929626544ab47f580e6477a217c757085d026604c882121891fce0fd88fe8fdb49c4043479f8e9614f48f9476780ee4b4a330c50d00ee198429c453780c24b22144c74b0a1a14da04cc289218a1d2c04c853d0a1a1d9c29bc06d0a6d1d9e3b3909f21620a24757879f00ee3ff420781db0fda43341558057012222ec4cb88f925091fb640a90c48f3f0a2404c853d23f243123b3d0c505121d2c28680990a7a01e429b46ed85661d9a144d0c505124c2a292c7470ec50a2685e86ed0a4a3abc0338f53218a1e7c14447d185b21d8a144c6ed0a4a3abc035909f00d23ff420790bd0e8a092c0338f5300a2026429e90c5102a206c86690cb0c861efc3fa898f12ea230499782890b9e0a7c19b90c926521d8a292c6ed00a2002400c90bd013214f486285412172208440a881b0e5214cc29290b1219a432c7d384050cfa199c0f083e30fa22d5484f864300ea3ff23e8c1e107c623ea376d0c510421bb23cfc74725d11d96275845e8ddb42c485e80990a7a431440a881b219a432c3a087bf0fda3abc37690a905b22d0c7d383e3111642e43ea8981132e26243b2874d0e8e427c864841113211d9640d90cb07c642f440a90cd0e8214143e8909f00ca10441258815219a206c86587bf0e3e1f544c2898112ea265c4b888c113121bdc14489910fe61d9419b90c910661e7a3e8d30921791bb6862881b2196205486686ed213e1d3441d46ed89da1efc3a08065054e104404888bd118a22ec4cc890b132e260c4c988f90fea116c22f864307aa0f8c0e78ffd1f4e05b401f86ed031a186c3e8483ba18a2054866881b21961efc04c853d04a60b1c14d8b430816) (q (ReplayFast.packedGroup 6 0x21ee39582788ddf084405b83030066016c124816b019a21d443d887d10fe213c45688b701fa1bbc120837d24a9001602d887f0a76001407e485f923e217c1314327a3f645ea13ac32704e9312e8bd915d0e5225ea56ec041065d224e3a6872b048f247414c827b16aa09e20dbc49d0661001e12390f725d646047d28f77000e4b920d3c73704f1001e12390f7057e01ac0038f2d007a0554057855d22fd001e12390f7057e4754205806b258e3f7c7d28f77016e00c4449815b0aae265405780b30c76010c02081cf036e457486b90350a06092402d816b000e069a449cfa51eee45ec12390b690bb3cb484a811d1521091e7d28f77048e156c2b682cba56e45c2123c2cb02b645ec123917e85970b2c13f8fa51eee4bcc8a190af016607dc84a9035088208442078c4b15be088c27080f319c50b2e29e8add22f6056c97b82cb21ae21748ae87230a7a2b748bd815b25e6450c15192c71fbe00e41ef8263115e14ec7d28f7700ba07dc84a90350422103c7a642cba58e3f7c42e915d0072140c29e8add22f6056c97991431f4a3ddc02e824b00820b2c96c9035212a05ac20782111e9a45fc449872b10a609e405b831f1e59217629e8add22f6056c979914304fe3e947bb885d21ae42c416585a913163cb481a8441212a103c08e8a9890bb4b1c7ef853d15ba45ec0ad92f322864b848c180370e420a8c8bf82d910b94b962e791709ff30a248b84add8a7a09fc7d28f77215e45fc12392250166450c0fb9095206a110409584ef0422103c56e8ff91561091e9638fdf1f4a3ddc08c8155212a3cb437088212286077c27782470b061634570915ca58f00fc0fe92c722e201b42ad90af01614b1e7d28f77258e4b9297ec53322b94b960fe92e525ef42bc05952e58ada45ec7d285c51eed4b1e0ad92b78b8a45ea939c06d2659430e2e29170a16f43dc97585c723013e968bf857100ce3e9414f814f015e010486b80b322fe42f487b82a30402450a7d2cfa5215f0b648bf509f8a6e40d284ec5830c113e960a780671f4a45740218567015d3e960a78fa5004e010401f90d71fbe1c8c42e857122fd217605992f3039e07dc8a1903507be05ac42e8262911b223445a4ffb808615a40574fa5829e019c8bf82d90ae202ba7adc63303193d5e1ae811093270d7498745c180761464131861b132516ee2dd86990b811bc63d28f551fc2006c3784f558e8a01947a8c7a5263a0a127a7c3630ea6479a19ac16d066a4aaa4ccc36313313d360b581d503453d2e3ec87149e93475c28b4f3585ea1c526f7c685015534c615389569a1f1d1c97f4425884a15c47aa8d0f256d346635b8828884f109c0e44d0f8ab61092621c46d038d2ad6272895f8db6464a448c6b50b6d21be3b4895e8de3102c0e444258de21094035886f112202cc058803d02c621bc6874891858e3d52437c42500d61bc443782c7016602c401e899518860262437c42500d6265495b4425a4e61bc42128d1910de34c444888211569224616d8f491e6a3d342078f4b1e7207642758b5d11222d92698c86f1a1f34649698f51013246dc4ba87250f6a3d5a437c86f0b8a026258ac71f0a3121be3788099084a49cc68c8b1510de4b4c7fd8d0f10424b1a437c5c505b64b4c84e90a7215e0ce46f78ffb207a08440ec886e962b346496992730de2109404c82d90b8a2c5262ecf4f18ba065c6984f4f833606646254b159ff637bc84e903d1a1e084458a81d9104242ba68ccd191ea93c2e318932a9a334b5495b4b15962a21bc111828109ba2d72687cd0f1e1630665948ca703323062687cb29194e066c6484c9d86720a12621c16325ea4b92570c0430e52148a4cbc69f0dd126361088b108de31bc493981fd0402265c7988f391e9a26340aa8f4b09d63d5440d84051eb60f8c05a8d0e956b3ce47a68f4b09d63cd47a4840f054e4c9a4c6c99725aa109493986f1007a26347788f54931b08047a68f391e6a02647a4840f156a3d2c4c684eb15c12ad604c8f5103fa3cc41008f4d1eaa46dc4ba881b0e5210147ad8d191e9d265e10081fd25aa49cc378803d084a026495b8ab5014a05542e28ffb1f4a40f485790a7042213ac64e92c7132e206c20290c307c6310a55ac20101323bc42e28ffb207a42bc84e812b0422103c55a8f0b15bd327660c8c9d1ff3135c1114f0b89ba088a778c2c700d602ba4cbc06b0e9a222a378c1cf084a02644cb81fd04023fe43788f4f1e623d347aa881b1eb6101468cc3e30c4219f468c46f181324b5437885c51e151bc604c8425132e07f40e78ff91de24b5485b8503213e016c05b80350b1a17147d2816b019e21d443c884f12321bc428b50b78b8a42da961c6eb0a2d3fe67788ff91eaa4b4c9614ff9a5aa3fe42e290b71e1640f401a858d016e0844067887b115a179c1214ff99ff614fc7fc52eb857e01ac4cd509f8b8a3fea4cbd273213e07f410092e11e623d347ad8405132d4ba633e932aa13f49cc04c92d503fa080497085c5213e42ba973c6d504494b962e385c521814b7e31b9196a5ab01b48fa52d380da1db2966c74d0ec54b2636d822a912b37bc3544007912a001a4cec58d0a2d1a1e3928762884b01a44ce8425007e010c00681f7038a072426e868723254b1e84e90af054e429a343c69d0d2a1b54343881b0c714b0e7a8853f1e9d3bc67788f390242) (ReplayFast.packedGroup 6 0x45c4039876d264218ec8bd854522ba14cc3b3909f1fbd4c9e29e80071dda00a49a685430a8245ec8ae81530e5214cc7ef83df03c24cbc043886910ce47fc3d28263050a4c043908337206a460c037862f13024caa98ec327058243dc0038eed06463cb4014934d264e4c7299dc7230a2d4c768c0873f0536001c776808b10ce1e9498e53218e964c82645c4ef212910ae3908262864f0c9c86b80071dda0c8c7968029269a0a6c410881b2286460c1f0872104c622d445b920f25b6322c299915d268610aa645d14321ae460c1f080071dda3f7c20281e116461184341884d19152676391899c864f001c77683231e5a0c9c99d874b268d4cee3958763267645ec19380071dda0c8c7968555268f45c49939346a693460c40e9142a68f460439e80071dda0c8c7968029269a0a6c04588670b9e1e947bb90bd21ee4c763ca828488bb15843b14327864e0c74395853d08ba457491590b08eeb15f43ba445d8a7a001c776854126390c9e395918104f2002422e832721ed4cf61e3843e88bb1cac13c804b009e13d48c0873f1fbe45741918f2d269a0a6c0038eed03c210ac43387a526020a1481a833706863ddc22e917b0b864c3e3b3917088bb054c1db442b800e3bb4014808d010e14f42a0811b22e23ddc3a592148647001c776930f0646009c016842b21ad0c8e9879349269a0a6c8c080071dda117487b873f0646219c046853d189645c43a592150ec63ddc395834321ae4d1c1424323a3021cfc4109143261e4cf40ac934d05361e949808285206a0cdc1a183b71eee0c7c191806f253111764109143267a4c3c9a4934d053646040038eed0e9a42f47bb934f011a21b490785cf22e215548ea904d0ec6102c86b872708ba0f848c1534f8e9a14f4625904d0ec645c486b87170e4e47548c1840b07c2098c90bd21708b94d360038eed00ae014c87b90bd1eed22362aa9170830322340c0534b8e7e0a129a4d34509e94c3e16b9143268a460416090f70e7e001c7768057059a435c16b914305364d1c1429301066e0d0c81a930f1eed4d1e0038eed005a230c96d808d010e14f4625934722e1312e0038eed18961504024915ca68f001c776874b242a3fe47bb530f80de4c3a908d21104bd4d160038eed2687078c84a534184fe450c81a933f8882103c648533da2f64cee3d79180a6731ca48ae53378e7e015c0938343266b022c490d27105090a6e8c0829b22fe001c776892122420acc27a4921a2fe00240038eed064e2482999c1dd21294cbe0038eed264f04bc84a53218aaa48528ccc0071dda074c1a7c76720690c9e85e8f770b9e0c9c8b8429ba3020a6c796834f22fe466486b853d000e3bb441091430556413487b531da2e24c6e3a58762a333001c77682b11ea10d3e0038eed069e45fc8cc90d7054a0ac487b914312de4bde85b9034a3330a7c0038eed1cba1cac13d835b206a248403a889286b7001c77681db03a6450c1fb8fde869f001c776802906b645c41a78f7700a6046c044886910ee45fc0038eed023602dc8cc90d7054a43dc03c83278b8e0c9a8ccc74b000e3bb4014829f0e5609e417c80d10b062abc8ae858d22f615543b14aaf8a9e148a1a7c0071dda45fc1a79121217a248687b82ab09eb20848a143ed8eb20a621adc5c322f6173c7bb917f053e001c7768e5d069e44840a990bd21ee0a9415590d722861cac13d8279063a0c4c1f684a706b613d48cc434f853e001c7768e5d05520abc87b90d700e2224a14dd181000e3bb472e834f21ae0a9415782b122fe43dc8909143217a1d347bb8aaf0646248414d4ff982464252625c0071dda14f42a1854118952abe0038eed069e435c15290f7055e44848bf90bd1eee0ac48a1896f206a460484a812303ae08447fc835504462abc0ac85c722f52abe0038eed0562450c1579121053e29f4555825b155e11cc1de4ff9a17a3fe490e50b783ae42527fccf77124301e4972434f853e001c776834f21ee0aa4890917f08570c7c43d434f853e460472e917f112601e403891710b9e3dda13ac275063e09e495d86f90df60fb414d834f00260a5c17b842b094d0fd6490808884eb0fd413a4f5b80d602c2003c0071ea3450c652c82122fd230605b80cc88b716346524007a16e43dc8bf8571000e1d147fc4007a2fe001c86b872b08b5001e460917f000e448485b90f7054e3d6c3938729230645741f0803b04c622bc45b87a524024c047a8903522f61d9c8b8853f0bc6145a7adc8c122fe15c40039121216e43dc15392f722f63d4445e91ff26323cb401e815712f6457401d930b04c63f7c1ea83e103fa2d448c180151eb54c66019830324a93d46460917f0ae2001c89090b721ee0a9c98090350ece45c40328c9d1eee05447a852f7800e1eec89048c18e2e116c86b87210e464bda22dd17f000e448485b90f7054e0104169930904f640d41ea840f2602116c46053179036460a985c03907be098a984c57100820b4c96c4f5180ca01a40fb8007224202b40058027008200f486b8f2d060649547a888aea60301842078286a5ef45749709182a16f42dc8bf52c7928a254a85bc06b000e448472e8571058e22b43a68b430fee435c40d891d1fbe457415687230076460c20583e504c622d422dd20f09da116a857c81b22fd37be6f780ae9f4b01a40fa80b0915b0b4c020806b1125)))) (q (q (ReplayFast.packedGroup 6 0x3bb4652914303c209d487b82ab00563ddc029935d2242427c046897f10d20cdc8ff83bb07720be490890d726af0b348bf521187be097a84fd35d22423f7c9878717000e3bb4652914304ea43dc155802b1eee068c29e917f0e8e427c3b1886910ce0b348ff87a521ae4d6c1ef833724214c3e8bf930f22f64d748908fdf000e3bb4652914304ea43dc155802b1eee427c434886723fe1e949ab833726b5427e0038eed00a63fe484f535b84ea43dc0038eed05563ddc029935b05094d767ef80071dda32948a181e104ea43dc155802b1eee014c0928339010e45fc43387a5193a4d6e1418745081e45c481a8555264d4c3e0038eed1fbe00ac13a90f7194a450c1558f7700a60784093808710ce1e948bf930f22420ce464e82830e8a103c1a7c34f22e14c3e652914304ea43dc0038eed05563f7c0158f7700a60784093808710ce1e9443491ff22fe4d5c19b8283081e40d42e2930ea6af0eec1dc82cd05f2495486b53438c6e3dda972c73725c9479632d91de8c6f001c7fc8eec8b830abc39083e5010e22c413142cb80964d3213ad17f09ea45fc0038eed1eee09d4890812500a60acc31b90d7005a427c43588ab059640d40ed935a8597001c776934305950d8639185c0859718dc86b8f7703461d4c13a912122fe4d5c1ef8fdf02da01d40038eed056600b40298125213e21b490782cb0dda102c8f391e503920d84857c6d9232518de8bf904d04ea44842b587bb22f50b2e8bf8f7704ea44840e790af22ba4d748a1863721ae0b2c82646378e524d5c1ef83e11fbe460c31b804d05964caa9aec72903461d4c16287630597153c2b082caa15f073c8bf80071dda3ddc13a9121024a014c0d1802f215e460c38f935d22864d7c86b82af010e21a48ff826307ca07fc7ef535f858a1d4c395846f08f22474004827aa6bb001c776802f0566427c43491ff0856435c342904ca6b74254108824189d609029acc7c707a54d5e0038eed056600b4092805326ab021c9a9c86d241e13b423050c38a9e430a002c2110009091e39b804f048d4d4603a842d12390ff6025873507fa09ea9a7c9490c894ce602485209e17153478552f58e6e013c2935181817e46aa13ad18104e94ade3b882f6a303068c1ac87532652068c1ac8753053e0a64004829722fe0a7c0038eed0346397441091430562435c13c827b063a0c4c1e384a708bf137c3d1427583460d643a98f7722fe4bd4160800900f201d414b9171056e09d4436920f23021e843d1877109be13d42059035000e3bb422281db087e117c24a83c709ce09ec1da83bb0666056495b5181a652068a15bc0071dda14f42a093390ec509d60038eed00a623ec796827521ae00b48c0427583460d643a980071dda397415b831f008e0a6413c827500ea1cdc8a1903522ba076c017808ca6931aa4999c1710c3123ee014805311f54bde0b683f703194b96027932aa16f42dc0464655a16e021a327c6550c9e1aa20c0c18104c54b7e2c18516a333223489051819ff2022a191c6312199068e0d1917e85930b249a291428347001c77683232242068c446c13b21290c9e391851724aa160c17c92a085371ca42b085c883470c9c1919121053646040038eed1cba22348b880590346312c2a08f2d22ba00a42998fdf183221a443391ff0f4a231487b807118da435c181931904be1c841ef9348983314cc7ef80071dda3cb40149333010d068e8c0888d22e21cf40038eed00b20c8c890829b034645743948c1921ee0cec2e1828522f6230c2b092db0b92022c0148f2c9833068c8ae9181111a45c40038eed00b20c9c191829b1cba01c46368c190b8645ea636c04f1125306639485610b923cb489080071dda435c016808b10d247fc19783032632097c6368721058a460c8a183df1fbe173602692de8b9301244bd41a3a30222348b8873d000e3bb402c83270646448414d8e5b1cbe00bc04585c90b9a170c434886710da45ec8eb91ff0f4a497429d920f118a14c487b81a321ae1c8c98c85190a2e1ac430987658b2e24c448241a380e21d340038eed00b214c431d8e5d11260aec025891d1fbe102c3b2903503a605ac0d1820f0ad6306441082028ecb1d3403882bb123a102c72e889300963f7c0038eed12de450c0f087652129224e15d8892918b1cfc462488d864644848c0832726421ecc8bd4327864644848c080071dda3ddc19387a5111a43dc2e385cf22f645c403c91fa864f0c9c8a1934f000e3bb41919121024a014c14d918110ce21d4045808726a23cb405b92f71fbe466497252f7a6a23cb429e80071dda4d4c8ae854125ee45c29a9d34f0e5201349a6852321ae160c18180d0a6a3312c8b880071dda4bde3b392f6a69f001c7768027005a00ac86b8fdf269b0b44395934787ee09ea193c0071dda0c9c997c02f005645742998fdea63b01e49044327864e4602446c73f12e510ae1f0842a864f171c2e78327111a45ea84fc0071dda022c04381db03c240d47ef87670a6645c42a0915c864f001c776832322420494029829b2302173c1939171206a47e40ed8079010e43dc433873f0f4a25ca193c5cf264e45c2191c29b2302001c776934d06463cb40148327059a0b5c16090d7228643dc39f931d0a7a427c7bb811b06860a1446192db010e173c0ed9171206a4c9e03b91f8a13f14f40038eed264e) (ReplayFast.packedGroup 6 0x18dc0c14999856e04648b881a3030609d487b8745000e3bb402b81a90f4a0a1419b81130f4626362729306856f45c41b281a3030609d487b8745056e001c776817f21ae00b402b81a901da1e3472d8e5f011621a443391ff0f4a49541318fe1050a13d625783c1098e0bac42c88d706f60d2a1b2c36502fe435c8bf87230aca45721b2d17f06ca45ec0d18747030609d487b82b7000e3bb40bf90d7005a015c0d487630e2e1ca48ae85f10116178c7a4886886cb068c3a381830ec61c5c37d91c909ea1e8408c83650c1a230636988408c6f0e4c890835d076d13d615b80071dda05fc86b802d0346060c13a90f700ae06a455f808b02a6053443491211e5a47fc98c42b78306068c29e845f22e20adc8bf445f80e63c3215bc1a30e8e0ada0bfc1a302fe14f48bf835b8e8e1cac3b1417f86b6068c0bf91710ea23c3433791de82ff32940038eed09ea3f7c015917f0e56068c0c1827521ee015c0d4914303c20234434920508be00340b4827b07aa05fa22fc1a3030609d487b8745000e3bb402b84f51fbe00ac0d4914303c20234433925d0a6218ec3d28fe1081621a48eb845f22fe0d6c0e4863722ba195498b46378e56013c31b46558c422c5231bc56525d113d68bf872b03461d1c1ad80071dda060c13a90f700ae06a4025934d04f6450c22f83f107f605b431b8867268a13d4046463782da068c0c1827521ee1d140038eed00ae06a472e87a524ba3f84142853108160cdc31d81cd043e346c25344f5805e00a48ae8f2d017a482a1adc35b22fd117e0d1818304ea43dc3a29035000e3bb402b81a9228611049a0895703b6103c4b888c3164a4b6c340808d193200bc2f7915d0abe45ea1adc1a3030609d487b807322e201bc81a800903521cac13d83d506b620848a18957081e49220d4c18303460a7c13a81a921ed09d603889988353001c77682ab1ea1060e0038eed04ea43dc0c181a9054a230402590d68353329427a80071dda3ddc029863722ba00bc9a1808b10ce1e9413a90f70352102c2208fe11e9906a622f81a90caa3fe48c98ff9030605b427a80071dda3ddc029863722ba00bc9a1808b10ce1e9413a90f703461b6c36c81c900ee45c43a292d7050919560c181f30353450c27a80071dda3ddc029863722ba00bc9a1808b10ce14ec3d2827521ee40d44ab840f12e245c439c917f0352450c13a90f7206a103c0038eed03b6117c7bb90950446263222fd14309ea001c7768f7700a618dc8ae802f2686022c43387a504ea43dc0d18655212a078c22f9243206a103c108828316220cdc987524388be19540d192431ff14c3e27287a288bf068c26d845e8cab450c27a80071dda3ddc029863722ba00bc9a1808b10ce14ec3d2827521ee195481a8957081e25c48b8873922fe06a684a81cf042206a42ac863b25953fe60c1816d09ea001c7768f7700a618dc8ae802f2686022c433925d04ea43dc0e181c700ee18ec8b887450a6119560f9818289eb3ddc0038eed1ff2068c0038eed0c6e45748bf87470a8245c429e92cb0c761d9c81a827521ee3ddc029865510ce14ec84a81d7042206a420784f48cab18dc8ae80071dda15048b8917f0ece40d40178f7700a61952861c53322fd427e14e88c9061d23060c1827521ee001c77682a50556435c8a1934d22fd18de31b917e90bb1c1499846378a66060e13a90f7000e3bb47bb80531fbe00ac65291430556078431b8119010e03d481a935d030516c602485b10a45060e7bb80071dda014c13a90f71fbe00ac65291430556078431b8119010e21a4902917f10ba45740038eed03c200ac98b862107c6060a42ec27521ee001c7768ca522860aac7ef802b1eee014c0f086370232021c43387a5193a44848bf828710ba435c645935a90bb1ca40d18747059a21743b190c322f5217639b804f000e3bb4015805303c20464043886d241e21a4902887702b23cb405b80cd019e0be42c1885d0a4e111c84f46379fbe001c7768ca52286078413a90f7055600ac7bb80531182139c31b935722f6049c04388670f4a4d7c64e828522420cdc1db917f000e3bb4015805303c2049c043886d241e0b3498790d6a6bf3ddc0038eed00a609d487b8fdf005632948a182ab03c24d5c8bd8127010e03d481a935d8e8a3d368b8876722fd03d6433853b0f4a21a41259301081e05ac379828301ea3d329abc0071dda3ddc7fc935d22423f7c31b88c109ce001c7768ca52286078413a90f7055600ac7bb8053010e21b4907935b21ae11841ea83e323061cd49ab827690bb013c42e9202a6b721b490780071dda0784987c3df08c1427e30d818290bb0f54230463791823f7c0038eed194a450c0f0827521ee0aac0158f7700a60be484f917b26ba44841d58637010e21a48ff921110ba435a84fc2f91182139c7ef80071dda32948a181e104ea43dc155802b1eee014c093808710d6238c84f912106720e7284fcfdf000e3bb40158ca5228609d487b82ab05f23ddc02981e1024e021c43491ff2422435c46083ab10bb0c7c42e48c19fbe001c7768ca52286078413a90f7055600ac7bb8053261e1bac84f917b024e021c434886723fe1e9464e828522420cdc1dc82f91182484486b48c1800e3bb47ef802b04ea43dc652914305563ddc02981e1024e021c434887705f20c7c4608f2ca13f4c3c3758fdf000e)) (q (ReplayFast.packedGroup 6 0x13ea9b3d36717f94da63988278a6cf211c5fd53658d06124260cc4cd0f2a1b342bb80fb18314d8e07d8b1186962c442eb51c789aa471a3d3c7050f4d4d063e48618a31b12c427d5183834220dc8c6821ca18f4d841a54bdd88ea13ea4aac0750529236625783c10892096c1f39341062121ce398827689232e248c190c711b202d42358bdd08ea2f3c1e0847d173a11144398bb1095e0e345058a0f096a25547768bfd177e2094175849091b3460c439837307620ea45ce84b5206a23645ee844508ea2f3c1e08bb1141e282c5df84af05d60a041a2882512aa2ff28c1caff04622fea46cc4b510e60ec45ce83a906e640d427d8bdd097a136457f8231032e11445fd8bb1177e2ff417582810f260d1c46c88f308461fbc8c1512190062102439d12115fd124614083458992081c248887311e6236c1a25361914a23729afc38d04b60c2c24683e8a6bb09dc39a873110614d6e1d284fca6af207c27d534d8d7212d479653458d5e1dec2fa932ea38f0ea48e3534385d60dec187534191d22332998c60701314cbe2bb85968d131b4437446238d12188a863d0c717114c66301862aa62f0ebc27e52c58d6e12ec36984df105e2104421877f25894c3e2bb890281ab036406a8024a60f1a7c2de52438b7245c6397932aa18f431c8b89242a5fb23dc20f52f989764bbe35b882ca5d31a0c92152d791e62282969c753052d4b163a78500a4930a9486d524397d208dc5fd4345883608441a2515b8d9a456a90bc3af22b9466626c86d309f6204c420519588fe13ea863d171218e02d41d78bfb046a2a728c5c2670801431e23f90c69cbf12cc1d08e5e883b0a0420e51838cd62fe28bfc5770bad45ee20d8211069945c634190c6a2bb11fc05a50c7a18e2bfa8a1c067022d23d61a688db11e9431e0e78231218e44848a1925293270b3c4c95143a2862fec1d781cf0d6e13f405a8eed09a611f45df866b105a2f745ce81c718ba2fe440983810fde402a8adc0fb0439450e1d78f7717f944861168a9ca1ef47bc2eb50d789a611ac27b50c78966494a861c3c1050221cc85bc8db068d269e41287ef0782269a81ac4d32069425626984b5206b11ac27d4ff9896a3bb2652c4e119491d563aa92ca983330642eb4fdf89420cb27bbc4d909f93d4623a80b49e931f8c4164f2d8fc220b24d3c9a7106d3bb61d48e5f89aa13f272dc6270d513296083926888f711ec1d880b499170ec49484c4ba392149260cd1ef04392c563a682969623237c4a04993808202c24a7c94f1349223639a82768c571604354446389a6118c8c5446988d602d2230c28b06cd105e3958276882b01dc8fa436589a611a427d434f910e228a180c72326310bee54180fb14f90b26395804104f1090615693188443157496941a98e524be20cfc42b07c2485a0c1c7270e52456a0bfc053024a021a000c1e1261622c400040bb808a063a003c1a3030605fc8bf8ca508be45c4003874521ee0b04162912104420d92003cb1508c209047a881a30306329422f9171069e45fc0bf81a901da001c7768e5b1cbe0b2481a82fd224226641b282c521ee42dc124850510d2219c8ff87a524ba49547f0853106020bec20b8415033e21cc429857b01750d960c180071dda06a41a784611ea22c54120903505fa44844cc8f2d017a09640bf81a305ba01c458842fd8346060c652845f22e245fc0bf81a9217a0b5c44690f72286219c3d2895685932c541208f510346060c652845f22e20d3c8bf817f035203b43c68e5b1cbe01bc1b2886910ce47fc3d2925504c608842579121217a0b5c4c990f722863cb47f0828507ae0bf420682b68443068c0c18ca508be45c41b288670f4a3d2443491ff23ae0b247ef816d00de2c54230824104b23d441a7917f02fe06a40038eed1cba0dcc4cc8f2d017a011408b82210c5645741b081f1036222e416e462b808a1ca4962862a962b0b247ef8241194a1c8c390915d0b9a460a1b2c461111a0d94890488d88c23d448bf817f05ae2c548a1446185923f7c0d18183194a117c8b8917f000e3bb42a092fc86cb3d441a781a9000e3bb4446808a859309047a8917f0352001c77688211036450c8c183df03c210ac45a920f19161182120c1a30306329422f9171069e45fc0bf81a9000e3bb486b82d1059a450c8908f771fbe07841208c4b0a823cb48ae8131183221b440d920f230613b41f18460848345fc0bf90d705a2450c0038eed1eee3f7c0f081a30306329422f9171057643dc3a282cd22423d441a781a9059225fc433886b066e1e9492e88ab1fc2255c298840b206a18ec1b2820f212a04ec1204f778346060c652845f22e245fc0bf82bb21ee1d1416891431ea20d3c0d480071dda430c8ae85410592219c3d2925d1fc2255c298840b206a18ec037816d03e607227a8d17f000e4cbc7764f4f80de4652315c62b26553d3609f80009e930d3c0d4818303460cdc1b190f71a371d141424ca5a2fe1d840bf4b15869e06a40038eed268a0232588c36311721e8c08b84df25dd266698c813124d50d3e8bf80071dda015402c834e917301c47a746378c6622e21b2c06f218e0732164c1a9000e3bb4045808d23320b240bf4115811a045400042b78696236c439417f8346060c0bf845f0ab245fa0bfc365000e3bb40bf90d7005a06a44cc88af24aa0be415b81190346) (q (ReplayFast.packedGroup 6 0x18e0988029041a082c9058e35279238f402c80630e7221d43a78753009639547048db9055237c40458dc910ce073492e863b27b9018e9e48e3d00b2140c09880290ed2485472a8741053e0aa41598e091c4e09d414c891d26a2369c19b840b1b9202dc4ac8923124a24a444088710f3a03f40448833032a018c37a88528e831d0402c820b0412022c433886b24ba238c3d0895927ba0cdc6e4863b073a07140fc8ddb09d6389a90ac4990d36390e408882c9c77205404d87690d42127c42087470f39298e9e9809b0ed21264252832b0e6229846ba87470e6209443b4849f09461a942b5881510421d8c8268d7b1ade10f49378a631ad52986106820b2416094424c849f09461a9429e8f0d1c7635d43a38763209a0b4440a926f1ad635bc21e84f914c235ea71dc53d04a2126424f84a30d4a38ec2a08e3d0e8e1d8c82682d1102a49bc7028e23087a13e45308e429c7714f41288499093e128c3528e350e8e1d8c82682d1102a49bc7018e21087a13e471d8a61882213b453051e9894a127c1068209022e47a490a5267a4ce4f729efc72f27bd4f96317851ea7c70cdc51653e1827e04c46c653df8b4e023a730ce610ea61d3c7084e619cc21d5c70653dd80b214c29edc20b009606229ecc76924ed4f5e397931ea7ab1da442153d38f3e38721fac3f512b14f46381878aa79f082c104865b03894f16137832aa55b082c106871125594f06397855f263f169c2914a638822298a564c5b90f1521d6105820d263d1e7e24c869b103620b20e6c20b093e128c10481c5039a07e421e458f9042384a04dc09b1c3a126434d881b106105e64588086822b0454130409b8b1e126425283310d4e1a6c3db8d93278216fc71b93c51aee010497d879f0136027c066856d1c8d033609c858d1591026e71f809b1b524eac723858d0a7e334204dce3f008237d43918249007e36ec2818027016e047c02f8a93019a026c43a887d15ea213c45b817904c94f2e106820908be027c087479f8f6e393c3db93c51aee1e7c9e553cd826a1bbe0e886eea7970824727855d278f12446ee53c58f6e126425283310b1e4f0471b80271b264f146fa804b278e393a9e4c5531e194f1e71b93c51bea4f249e3853d0a8247e471f53c98e560a7c15482b304ee382c714874d08ca24729e3ce371b764f1c43491d70caa206c72c53c782624f0c0458dcb00b21d9c71f53c582620abc18088b725b6393c9e28e3f00b2150404553c5855e0c0445b920125b61e7c47d899d1b524c8472353c19b26009c0278043009a4bec6fa8d771b760abc09893c11c9e009c9e18dcb0ece38fc02c808703ba37729e1c05503a6021a9e0c2af10d247fc92a92110e42393c714881d1cb14efe05b811f01a14ef629e845f1c79045645b92db02294eee28b891701154ee6106820906c6045a9dbc4a30d4a10bc9d187cc91c347fc47053a9885a4b429d3c20d04124ea29d2c74d0531196632c843ea5f74bec9d28d92a5f70c0c1838df49c2f385c19e83391c19385e35386a10d361a946cd833b1b5528b61068209022d163e24c84a506621a9c105869b041a082497d8e1f1b0a4edc6f483090b1e16f42df850b004a094c3848a2d1bfe385c14f93a704c23864457874500ca1e941428337022e03ec6ce4e178e121c0422e8e1c8b1f37a4184820b041a295c2c785931c36385c285802504a61c046ff85230ac615846b682e1054a28f29dbcd851c3e1a9c105869b041a094490580250b7e385c2c98a1294b3082c1068a58a66b08341048117239e0cdc08c933494b309e412886ff0049295e105820d14ae296401253b5841608349d9c9ef13e600929d8d3ad0ad24ebe9d782a1055e35aa9d7cde7055235a29d6cdf30542382297dc7b725f54eae0a891cea5f7082c1068d9325f600941288df506061264252833113dd4e9e8f985510a9e0b8297dc499094a0cc49d38e0b1b260834104850b0a1a38dc71f80350e8a01949d58df506061c8c150925525f622ba9d5ce0b0a1a38fc03287450a1638dc01a86ff041a082413c829f1c9e0b4c6bb81310a82022c43392fb8f4a327414292fb1b514ea60a8810ca74f082c1068253004a1bfc3db8d93274e37d413c82bb1c9d4e9e18189f2a74b0c146c042178332085a3f4c6b909721fa2123c079048d494e11f9252a7470fe413b53a191e6243a9cfc76f0d514e7612a825306cd06fe11e8a7a837706ec0df8024a737142c28785b68fbb1f743f3871484470e2c03f81468383137436c81c1044d06c626e81b104454e662e9888990c625320d9c6d90366089a242c4dd037a088a188c88912d50c36188848506194ba654d9253846a2e1a8a5d14b1dba15048af4ec98a7e15147644b7190922dc2248d2e90922494a9cbc76b0b014e5604a83a702c94ba624892e917114e4e271836f90021b5c420436b86de12741b553918c26240a9c7c28b08814e36076821ca7171b4c9c4c4e310854e1e35b8838a70b03ec3cb834aa70713649ba4ded8d6e20ba1a2cded06894e063ab8296a6ff13541db5199896a1adc8cc882ca6fb12d41b2537b89aa4de625a9194a6ef12d441751838d9e13443f79182a6eb12c423984faa6e701c414a537185d603ec1a546618cc2265421e5367a05e08447b7536589b213ea248c49126ca4d9a9b7c4d5075213da9b3c47f26ce4db626c936b896a) (ReplayFast.packedGroup 6 0x2a43a68063058e1a1c04d40a9815228b405491cf0152116c24c84a51b120cac03193d30a3a26e44f785de9373154422f451d81524f4c031851d1b121264252832b08b638cc9d686a70d3616e46ec820b041a26e44f793cb08be27a401249ef8d4e1a8434d86a51b160c0c44a49b9a7724ed22efc9ef148102a625293d30136127c1b380a91c2e343c096cda706723822054c49f094a0d9c4fa851d27a602a409c849f094a0d9c22d84991b120cac03186a704161a6c1068a410b7204b46ec853d004a177c9d689b914a30c0c6f949b99582027463445df8d4e1a8434d86a50bbe47e44dc4a41841608342858043004904b628e93d3015204e424f84a506ce116c24c8d890656018c353820b0d421a6c352820d0b723764012812d275a29042ae89b993723812520d3ad0d4e1a8434d86a523f2380c4dcc2a1112904b67268a9d013a31e2054c49f094a0d9c22d8d890a3a018c9e98d8b1b0635f46c082a1025a0ce4286820b041a177c43a802523e6290405489b88bbf1a9c34d80430b72294456a8abb0bbe028c5694a51813e027463c85df18f5116e28e845b1b6e127c252845b06ce1a9c56484991b120cac28e806327a61a6c5288a530b7236842c68a5714ba0c0c668809f0199295e6cc8a5694a7127c252836714a204e4105820d008621d4012870f14a61e8470b4d99860629762e28d9894a726e452e80a927622902528c20b041a14fc6d0804310ea009438787a11c2e294418191b688b72b2424c84a51b120cac28e806327a6026c353869b1c4228b47198a530b72116c52ac53f1c69116e9d68139041229547268491153a027422d8dd49c9b028c04f8a9094ab082c1068a550049294e105820d008600945298a5594aa4eb48e789e9815227a252ac209092229541818dcc94a71264251853d22e237cc31786310606394c6dc840707ca294a719c09b093212946c4832b00c61a6c81f9259008615a47969170945b129424f8a2c9c431e7c6c74ac9893212946c4832b01361a9c34d850b0dfe1c345644da18b8a36826dbc5c51af9362628e820d0416482c353869b0b7209440318041004a37649e982091b6e362429f8d7f092215c46c74db7841a082c1288041004a482c6db8e21104238d2710cdd50932127c27b8e2109d628226ecc50d1b1638bc6dbc58d142526f61288041004914766c693d30a3a04d46ec451d9c0e018c9e9820b0d361a94106851d137a0a841538e4501323894128920b00820b2c27f80251c6636dc72686390c4228624dec063041608349f08251008200944de89eca7c3363403193d3094a082c24c820d0656026418193b9276528f6105820d147a28fc01253b9813a2e5253fc32b0f1526f61698e448a3b473c7038d8d00c64f4c252820b0932127c10683671b4a0ce44de89b9004a0104195809906062b020bcc179242105863428a7e80c7018c0b093d30f3e1472725ce4b1b152986105820d14c2482c9dc53bd857609d2725c5c31b292fd62e18e388a3b1a9c105869b041a363c6ba8e451c7a150c2f1851d06062fd228ecd8f1aea391471e93e10bc6150c353820b0d36083428e8bf59be6482c2dc857317e914762f180590a8600a41068209055e170c04589991ca221a43758877277e369c99a811706c638220b0c06327a6392c72281610f6639420b0d3d300c6392c6ba93e11c8a363c106820b0a1a4ef41298025004e026c353869b0a3a16e471a858d039a37cc9f1827502c22a7a9f1c7690e6209a43c541cd8a8a4f8c0e6451d81361da47258d8f041a082c28693bd04a6009403193d3094a1264397920b065637cc181878b1aea4f8428e845f02c22a4a725c20d041614349de8253004a018c04d84a50932128c35287251c961da493b93f505760cac3c592590a3a26543fd93f2a7eb1c94286876924ee128c35291d50ffa4fce3ec87cc9c974f4c03187bb0f62392a9f8c8211add4fbe39284a30d4a1da438a881d102e1f329f6c08b24e223129f5c7b31c651fb602b87ed11894ef698293bca7d31f6441653e3a3a62672701ce071c06379c2c6830319a14ef6294806327a612941058499041a363c6ba8e451c1200a409882a900ae1ecc72893e31c6a482c1958df305c20c0c55c8161277a26643759334a7c7015c1548131005216342a2808b10d2219c8eb87a50a2e1bac4b9828527c6369a9f3c15d1575018e3cf93d300c61ec472841ff8416012c1fb81ff030d4f961598e26a7bb157c9f253c99c4615047104a2d86d228b29dcc029005e36229dbcdd50a82375a93ad275070a0dec562527595820e44568524f855e0acc6f54e3ba49e03426f8c4990946105c52c804b080535e624c84a30e9a0aec20b8a59123a1f8c02584650805298e3d88d788e8325b4142406381361da43a0806294c300b40148d80924b44843ce47418e8e1264350849f0d361e74416880f10810736157830080c7026c03193df27a6363c6ba8e35005204c40e687411be60c0439188b725b6238c4cc88fb00ae369c9dc8e0891c714f42a08f0d1c791d066ba81cd0ed21cc453087410e721d443a992751c12022c43393350de91d063b486a1093e1e7490a88408deb1e944b98da6839b1da414f82a9055e0acc7048df31c4e094c3a9873114b24edc008871480c7026c3b493d3094a126417c832b0e6229845318e3b00c6363a0cac4911bb5))))) (q (q (q (ReplayFast.packedGroup 6 0xbf62ee86a70d3616f429e85430a8a38fc7278e370e522abc86580090cce4aca0c1c0b70242014c70585c71cae29746e5824b00521774353869b019216f424f84a311f621a443391d723fe06742e283391c7e387c3a88a63050e1bcc3a18e4f10a60bf40b588171b7638a421d81831bea0b340d48c930b1a38da0c1c5dd0d4e1a6c06485bd133a10ac71b8183009a2aba531c40f083238a417e88171c9d297e2a18e3f0ece393a52ec5c71cae171471f80770ea2479243fc92111f50676125887f0f4a0a1414180fd0de606744274a5990ea47ca52bc009022d294e0d38df493e708341048071022d177e10489f30412177a528c1d70fd928f670483431ca127e650989f8813f082c10682090922027c0538025140a273c11e8a1e87db01e41f64a138b8e171472049f98d4e1a8434d86a51b4a36ac2e18da29373369c4dc8e4493e72a3c11b8aa493db207c41649e985663802231ce0b1b9638fc7148e470e8a150c4b840a980c602a46b080711ad601bc6b28d7513e627a41688d6f081e357c6b684631aee0c1c24c84a50662128c24f843b01462b0c0828caf070a13dc66049e993e6018c0048d6d015235840388d7509321294231833113d235dc6af80731ae235ac0378d651ad20b7413088af0f4a27b47f049f380c600246b680a91ac201c46ba8499094a118c19889e91aee357c0398d711ad601bc6b2887b1ad2098445787a51a623f846b789ed8832205c6bd49e9853e21ec9d744639ada298c6ba80630152358405184630ed21d1c3d0806f1aca01c46b58d6f081e128c24f843b020a2a62231c01700321d1c9f7445b8ea24bfa054c063015201d46b280ed014608240ae8d67067b084454740a981da35b4252849f1ad60d9c19c80a302ba2a52051c0a300c602a46c2812f023a35b40338d9c815304ec09a81291abe019c6be40a380c637446bf811f0262365c0338d6680c7028c031856d0136018c05180a927a6129424c849f08c60cf4195826b04d21e0412882b910ea4ab438a845b00c602a424c84a5067a0cac16989ed27a50cf604d8063014602a49e9820b041a0cf4128804105720b4c01289e913db363c09a8dda93d321d4252849f08b726c40a8836725fe385c4fc433d80c602a49e9833d08b604d44f689e893df1a0c30649ed86061e7c6f949e984160834549809d2765116e04d8063014603346ea93d300c6028c054829f08c60cf42c180351b9a0c0c18088b310f24efc22d492580761c8c4f7830088b74eac6cb433d9afe028c03193d308b64e9c6be892502520cf2492c0630146116c9d38d7d013602a404e887525fe47cc6ca85cf1b15116e03180a30152129424f93ab08b60d9a19ec06301464f4c24c849f274e35f454a833d067236546c191f709ee49d22efd2e915cd118e0318463014602a404e860888c7082c106846309ff1bfc380802488c7026c03180a9094a082c24c820d08c6009438684ff05a629fa27fc20d0416118c012870d01361e2c106820b08c6009443a809b00c6028c05484a509320cac15c84a5093e13fc2868e3d094a127c1b48e51274e158e2e78da689ff4eac1b392fe88c7026c252849904a21c3c53f40cd8e5e010c2b1931e8153018c0548a41019902a60548d8f27a6129424c8251001e094c1958df3275a0c0c51e40cd8152363c051806327a6026c252820b0932083406693ab1b4e13fc6ed8463065637cc2ef83031b7227cc01f802488c71294105849f041a1cc4020827b10ea00941c0839713f228241b384631239177e08f93ad1be61d4c15686ef1c4e4d446e444ff8152363c03193d3094a082c24c820d13da0094020832b1be60c0c5ca40cd8152018c9e9809b019a177c252849f06da13fa2efc0a32756018a27fc0a91ca2028c03193a707da369c19dc5cf1c7903367288e35094a082c24f869b0d4a0834704836906762e5c9d682a70e62010413d8e27004a13fc1fb8e530c7236e43108a5e8153028c03193d30136129424c86a1093e1c942b787630e8e1d343a4887506d2211402093a70656385c0548c7f18d21e446ca83031bf102a6252849f06d20e3465a87911bf20a8470640a380c6026c05480a30ea6033472282c712490336353869b00c602a41298a410b724f4c252820b093208342ef89e9053e0b1c15c832b14261434012809d1c6a37cc18180cc942738d46f98e3d0b1a00d4181872324aa14fc4f7d1d30a2d27a604d80a901461d4c492c925123926e62e28e3c924b1d4c3b486a1093e24922efc0a901461d4c04d87690d42127c2ef89251239177e03180a908b70b1c6c740a388b6363c9e980630152116c2ef82b91c8a028c4f489b913dd27a635393d300c602a434d8253148216e422d85df0932129415c832b1c8a028c04d8a5313d1028e129820b041a14343ac8025014647ca2efc45b1c8a018c05482531482082c10685df008200942868a1314a216347254a518a1a2942509c6a70d3616e450945dfa7a6018c054845b0bbe1a9c34d8253148216e404d84a509320cac4f48a570eb2363c52c80cd013e47ca52cd3eb1c71295e353869b0b72294e7258a510b1a033404f8cd10a7e38f2528cbf51c5d27a6105820d004a1bfc386878a8bbf0be451689e90bbd28b60208a5893eb29446c749e99b1e0c0c95849b98606170c6fc45df9b1a0c0c04c451d8e9a1a1a22dc0630ae2) (ReplayFast.packedGroup 6 0x18c1968157007a038205cc1831b52297405c80d31b2601240e6855100da29620e6c0d31b2602e4024850b030636a40e68df51aee00b40938053040a1d040bd8e0b042638a4121808b012321a443391ff0f4a393c21580911cb2203c72e4243842638a405c850b01a6364c024820502f6382c6bb8741030636a40298127039a37d40168a5f1c9e372c3948f0b03b636ec07a8086842720847274205830627ca0bdc20b041a094c03c80248173060c6d48a5d039a37d471b87230076140c2ee869b0d4e16dc0c18da90492034c6c98d5d040a083437981190e8635dc2a280530e82022c231886910d60be48eb91ff115603a499d851904c601142c48585095e36ec30f83d902fa05ec42980b902ca37741b9909f061e084c46482430dbe240a3a1c4a50932083401e8155065a03a23a0c1cd0e8237d2379c5dd0d361a9c2db8e37030636a40e68df501a6364c379928b05f200f46bb81270a8a014c2318741854a382c5578e4e88c71c8c01d81a3a4d649520c1c1cd1bea034c6c985dd0d4e1a6c10682090346387c0a586f305f2060c0398463021a38dc2db833706ba0d5c01d87232516395c705803d0e7e35dc15280570e8249520c1c1a31c3e034c6c9814b0412060c2a6c35d0225060e0c18e3e88c7034c6c980490bba068c70f814b0de608341048073021a21d41cf81a91c9d068e0e68df501a6364c2ee86a7094a082c24c869b041a0dcc19684630de604640a48d771bba00b415781a300e6153407480250b6e094c70587430a7a297c22f8dcb14a2395a3a1c2090922153c727454d834607340698d930bba129424c8373065a1bcc0a48d771bba08240248e370a8a12442ac8e4e834707346fa80d31b261774252849906e60cb437981491aee0abc0168ddd0232118c105820d041238fc2a184910a9a01640458e0b10ce094c038925d004a01240228e370ae636ec39180011c5225bc1628dcb04ea10bc4ac81a28a9b034c6c985dd094a073424c8373065a1bcc0a48d770a8608246ee84911bea00b4353869b041a0a840328745266a0024074854d0b6d1bce353869b041a039c07080490b6d118e34d820d00224e6c07441cd81a6364c2ee86a704161a6c1068251008e073470586f308c6482c0128e370b6e143494580e91c7e0c7c03287451c3e1d0c0a48d77005e0aa499a474381a6364c10680470416118c12880250a1a27ca38cc047041a0c7c0aa80e088c71bcc10493c708c615362b28e4e88c7153402886f3039a034c6c980470bba1a9c34d82090b6e4a2c08c87191b961d0c04a8d771bba118c24882d10ae51c662a68e3f00de1c623a1c0d31b26011c2ee869b0d4e16dc94581191c6e153471f80510de6073410481930b8a36a40a48d771bba118c24885730e56263c13d454d80a21bcc0e68e0b01a6364c02385dd0d4e1a6c106806d00e601dc6bb8da91b96049c2a68e370b6e00bc074831f1c3e0ce4154808b1c9e219c3d2828505061d0c2078e5d102e38a22a6c07700e636a40368d770de6073470580d31b261774252849f14c621dc18f8e1f06ce0ce4154854d18f1298e37981cd1c9e372c6d48e0b094a127c251854f059a0b4470f83671c5210ec19c840f19c51bce0e68e0b01a6364c023853d0de601445318d770a86151452f8e3f1c9e38dc6e580730a664bb46d48dbb024e00ac564829f05a24f0c07a8e2895931cac24c84a315872084201827a94c71bcc29e80d31b26011c24c84a300da38fc29f8e4f1c6e0b4c395887b15c214cc976827b01ba489420146f381a6364c0238251041608349058ac300490736105820d039a298c6bb806b0de6482c561c50d1c6e14fc71f4a63839a082c10685430a8a38fc71b8079241507360e6807100f227ce52e8da8931f00bc16583f91b7639640e993150ca921de02386a70d36083407481a70b6d07360698d93008e0944105820d004a143471f81cd0e3317146d441cd81a6364c10680470bba1a6c353820b241616dc12880250a1a38fc9458209029237742488573277a060e2e18e5681a703240c18da9039a034c38c8e0a839b07344c78d770bba1a9c34d80c90b7a14f42a290b11c6d034e4c78d7700ae07340148133030636a44f9829f0556393c71482cb1b76034c039806f1c7e372c0e9808910ce49744ac88171cb9034e0e682cb1b761cac4c78d77005204cc105820d241638dc2c68ddd03ba022443491d710ee19540698e5905f24e8a4f9c1cd131e35dc09981831b521774353869b019216f4105820d1c9e27cc04d920b059a38dc2c68b9e93e700a402b808b10ce49743d2827f041201cc0378e3f1b96118c3a28fe10a620b440d08b7c839b0734727471980e2026c17ec35713e507366fa81cd1c6e298c394850b131e35dc2ee86a70d3603242de86a109461a9429e854305fa148c8658e3f230a0024007874b0e3218bc91f4a63841215949e341cd931e35dc0148133030636a42a281cd133a387c48f90bd10e2382c02b89bd854a022a4c7c1831b520324106820900ce263c04d46f3841608344de4183830635dc2e385c51cae38fc3a8806d23e6157472741838192060c379806300f22972379c6f30306298c1608e4e955f1d3403c930294ff01d4216829494c70d641f68a5d8b8a38fa0c1ce0b03060aac72788fb904238a2379c5c71cad060e06485c71cae0bf447d92710305)) (q (ReplayFast.packedGroup 6 0x284c712409f88ba0834104809f1b3e019c2ef810e813f117414f80971c4e380437984a5093e03b404f8663064a361c08e85bf06e238ac1a18a948b7f1c942df46638932127c27fc4fb0779027e0ad8e250cc6027c27f466382b638941d18d0f09fd16fe2b8897489ff171c715409f82aa056c3928975207e15a492c40978de61174252849f041219a404f806700d60d9c04b809309fe371c7098d9f1c0204a41088339155913fe04f809701261174251849f0cd201ac21d806700121bcc24c84f70e8216fc104821109fe028c09581290dbe386a27fcab3089a2ac204bc09f00da01ac033845d09fe025c6d38e270e6e06962e78e50812f027c036806709fe117404b8d9f1c46173c71540978d4219a404f806d0d4a0a7c04b856f0d0e1d2433186f304121244033806b034a16fe6cd82a71b3913fe3b480970de6127c104809f00ce1294035836700da19a435086a50f4206043a3866309fe15b424844ff813e019c6d3845d1c4e069604f806d00d619a437982090e6e1d04295821103b22c6204bc49f013e019c252806b06ce01b4004845d053e025c0598163014e069427f8d0f13f113fe7038e25054e386a053c731065209e204bc6f3093e117424c84f7013e0824946809709fd027e379849f08ba126427b829f00c600f405380b1015614f433f809f10d6214a053c063007a081443a829f0b7e082c10680a7004a094c0d286ef8ae21d8a053c6f3093e117424c84f70412143437789b1014e12443a1852b10a62874336886b941208dc511474388ba1d0c71146ef84121bba334c6f3093e117424c84f7053e082c106806900c600f42df886b034a094c01281f700d2082c10481c50162274c3348853046208bc536486b80d2018c01e829f03ee15c405848538412279a379cddb053e1bcc3a685710d0d1bce6e7845d1ba60a7c15382a30de51d0e14f86a70d421a6c3528e1900c60ab42df88948e830a7c6e182a7054637142c48dc08e6f38141538e188e3337cc1518e088de737342c48dd08ddf279c1198a088dbf16b4945461fa39e177e0a4814f00c516fe1948a2c8b6f295471e4589808202e22c2d28d14f51546392931a89ff19fc2ef445d903e0f6624c869b10590816105820d09fd069e2e28da6834b4eb470e41818e9e1e8205cc32126d1024604880b91c8e15ac727409b866e0f62048c0b91c8e026c00482051c6e117470580911b52019c0378d771b96393c14d87290a664bb46c9932b1b7639640d280290c3605ac0e98df5054a034e39083e50301024622e8e0b040a38dc04d8051001202e472380d31b9601a46bb8e4f053614cc9768d930052046c0d28821012106962998729053612642518ac3094a126425182cd05a20cc4201920281a7081471b809b001202e472380d3034a35dc01680291bea364c39b897a834b034c1028e370136002405c8e47094a12640d2809502ae056c6c983310066294a0d2c5850b11034e1028e370172391c0698589034e11741028e370136002405c8e47012a069414d897b02b21cdc17041a5813601440d3829f012a35dc6ee81d7010e219c29d845d032603b403d8e0b040a38dc0048d9302ba02dc1d3819d0686395c3a892cb0f4218ec37d81a502d63c2c6dd41a781da117470582051c6e026c00480b91c8e129424c849f041215446bb85850b12055c0ad8e1f06ce0cc46ee8339034e084497d8c208b13082419e8ddc8b0b081471b80b91c8e034e08c80d31b2604746ee455188ba064c04d80ed00fa01ec1028e371c9e06a63a581a888bb081471b809b00a202e4723807100d601d46d48d771b96393c14d87290e9a14cc9768d931b763964014811b03a61d8c16082bb1c3e17046fa43d98f4a0a12102c209278e026c0048019040a35dc2a0802f1c9e38fc0bd80771c16372c1ec8df5054a208440d8e291cb2076c207819e87b3026c03b8dcb003200240bd8e0b00e636a43a580510426387c47d824385520ce40ed840f02fe49c414142138e560b343b142058a26026c00480b91c8e1a9c25284990d36019c03580691b52382c6e58e4f040a0b4c43d82130b7e0cc40ad860884270b4c05c8e471bba08240ab8719244a387c71482a7155108166e580b91c8e37741088e0b094a126424f84a3041a08246fa82051b26055c91280e11c5210ec19682a3081e0b6460b42059bea37741058499094608146dd81fd0312061c31988210801081608e82110172391c10486ef1c3e056c547409b8136393a067c0cf10f221aa0e6c73327b9034e02485a92515026e05c8e47041247ec0e68e3f1aee090c102829f0172391c0e68d7723f638fc02c82091b26026c1608e0b0e8a084c8e78da901a6046c8d2887e8427081404d82c11c1602e472391fb1c7e08240a98ddd01a61242102c0b91c8e07346bb91fb1c7e083410482050136084c71b872908ba1d1c72b85cf1b52054c08742138412084a102c0b91c8e07346bb91fb053638dc10482131c7d034e05c8e47013636a41ec8d7701a6056c10280b30d06183a1ecc0651b26082c1068a610a82046c71b85331042482c048cdf5054a36ec71481e10122021a121c29b1c6e084e2a093c6840b1a9c252820b0932127c34d820d0b7e482c394845d06661d1c3a68371076d0736353869b01a6060c04d815b1ff616fc304418382ae00f405740d3894a126410682d305b2) (q (ReplayFast.packedGroup 6 0x38d401784ff0116219c3d288c51ca21d4443491ff23ae01f412c872306760b8428c8263008a36e40be8af3034a2e7219ec07b1c3a027c71a809704120f64286817b00f201140238db91be61c8c27f8001067a389c02a8dc903f24ea227fc119024a473c6d3433d80f6387404f8e3507b214340bd80471be61c8c022833d1b710f6604f807d012208341048e3d07b237cc194804701d216b42b9819487b3016404f8e35067601146dc83d9027704ec6ed43d98e46016419ec02f012e022c00088691c4e475c32a881f1ca50cee04f8e350e4600bc04b8091041a07fc045846310d20be48eb92df01d107fe08c813f0dbe391204fc0970122082c106850b0e5e01242d9852701d24a2c17c8329023237cc016809f1c12094c0bd80251c7a014403880750116369c6e4886910ce47fc92e92550b9e25643908e511caa398419e409f805a046402b808b10d247fc92a87210c5e394a04dc1250115009e02b8009004e4cd203dc09700c601ec038809b0122027c19d806300a2028c70e8d8f1c12394401493ec8137027c048833b00f602443b4806300de01c404f80510146025c71e8d8f1c123724014874512ba022c72a88670136060203dc09f1c7a018c02880090146025c0488e1d1b1e369c01481ff0116219c3d2807b1b9201d4704874512e501ee6d38d8f00c6028c04f807d032601ec048800903fe173c728875300a2005c00c80910ed200a404b84990d36022c433925d12b2140472a433d90de394a19dc063001238f40ffc1ff0a8639120ffc541278238d204fc07d00c601e404f82e1093e01cc2528367012e024422d8e091ca249ec6d3834318d227d470e409f80fa018c03c809f05ca01cc03b8051014638746d380971b1e3724704812d005202dc0ce886703fe4f0c6dc409f9c3a018c24f8073094a01e41b380a300fa025c04f8e1727cd0bf62d390b0813f127c0318073094a01e41b3845b0121025e048809f012e0cec14f833d014e018c398800905fa09ec1fc83d8867b38741578df28677025c37942fda7ca3872054c46508f2071a04bc33b05fa0a7c053809701521d34410833d13d237fa19ec2a90556384a19dc2fd053e029c03180090e4a09ec41084990946206c20186870cf61a149ed40a7808e029a17ec09705fa35b46b48097055a4fc217ec2fd1bd2208492742fd85620abc2c74123809602e204fc091012e0a7c24c84a30676027c39880b90642012c13b840310360cf417e8122867b16fc6ba41238246027c14f80b90012266c2a983211af1027e19d8123012e0a7c19e82fd013e35cc6b08d750a3a15642e28d70813f048c14f809706760cf417e809f1c4e367c712851d0ab21714711409f82460a7c04b833b067a0bf435386a10d361a94158809f013214742ac88950cc646da19ec33d1ad235ac1518d6e8677048c04b84ff10420cea27fc29f0e310cee14f833b05fa13fc4cd85539ca2369c2e38e4489ff0cec03c89b888bb045c0af433b8e6e35d20d2c67123bd048e19d856b0246025c04f845d1c4d048e091833b0c02154c2b581530e620c8404781a48677158c2c4812302a60a7c19d873101720c8402584ff1042206c6f844ff89fe376a2efc8090fa913fe1048491041a082c905829f094a127c34d86a51c6a36e46d388e30a8238f432c8e272746478c31c8e53147a0dc43108bc28677158c2c4812302a60a7c27f8737133639446d391e3067513fe2c4829f09fd158e2c4829f001202e49e085630bbe13fe41084fe8bbf082439b8ddb00f2177c24845638b12048c14f80090172054c2b585530e6e38f433185631ca1198e3a9835925fd162604b879f1ae9048e04b81231ace048c14f85890e6202e4190804b04ee0ef423a84990946100c40d8dda8b7f16fc713458982460a7c6ed88210ad613fe28e833d867a0ac41558de6867b38041528dea824713fc2b585890cd2198c004807100ea1b7c09182091b4e0cf46e446638cd213fc2a9856b053e198c4cd81a48247048c0978d7c8cd3162427f856b053e1cdc19083bd0e3219a239bce09054a37ca38cc3210e62126434d93a31059162627f856b0de513fe27f8589053e1544379c0971ae9162627f92070b11196614f849f094611141558e090eb2475403c90c90cb214e22c4c20909220a7c2a884a5093e38d48f18e09054a37cc05c832100120edc47191cf06e113fe104849109fe162490393c91042177e71e85411c69162627f809727e235d227fc29f0932127c2228589064213fa2dfc2ab1c11162604b879f013f35d41588df2812f0a7c10486f3012e16fc248809f04a601ac520851d0b121d642ef4589853e025c22e809f00d616fc3798209092214741298a41123a16242efc5b702b627bc05945b78b6e39122c4c06b093e128c2ef409f8de616fc04f829f012e162422e86a1093e1c6439289750d0e1d2442287371c1a38446f38499093e128c40d84fb0802383c277883507c2345a39bc49f0d420a7c04b8589013e117438c87250b7e25d43438749108a128c21e86f309320a8c6fc8dfd082213ec27788351a5d16fe04f829f012e16242df85710e3116fe2ad85bf012d19a624c849f09f5198e106820906ae04320d2cda7034a38f22dfd2eb05fa15b42b889f91c89027e04b845d053e027c2df8e268bbf477432d86588b7f4bac392874d217a1d8c6cf856f0aba) (ReplayFast.packedGroup 6 0x27ce07789f30f26346c45148f591ea10720c2c4b7094e33440c292869b1b4b4c9c0883e9b1701ac48e4d8991de225a6bbc4e31aed2936401898c93c3278422c8a4c9b0f064c1154d85832e107a6c1c6a11081360601f83fe9933360422c844f193136065b0844d165535fe1e4816d07fd35f61e484009af71b6c075898d044e464c3c687eb032603b48cf4d7989723d2261dc4ad176d1a5e4248c3b182212e43f181190c0220b434a86bb2712182c34b903f156317c484346978fc612e4416869527121e6434b860108f21e145584d778f361e645314d7590064b044164c3b982212e43f181190c0220b435d8d7514aa0ee461d903f20b930ee52a84790fc612e4300882d0d2a1aec6bb81850232210c830849b08021ebc82e905b1876183a6bbc40508061cc424d93d50f1535d63f184b9105a1a5434b860108f21e143bf8ab19446287c2aa883d10462ac43a387148fcb1f9413684049ae317c46b84d738bf235526b8c97301e233026b7c097174935b68d985009ad7182c2f8906a9ad317c40a14b15a1b22c5487d4d65893a0cca0fcc1f9044d244e61786cd122535862f8905a9abf064c21f4d5d8d2a4c1a698c2f1094d09c625b82710fca10024f9c6cf13e506be0d78fa6815f019c0574d1b91b60d3268bc52b20fd338e27280ed12bd334625b84a707fe09bc9434cc1a376228a65ac1131e7532be266821a95c3042c5704c9da32602f44dc4c9380ea0a6263fc6db233531ee36692409227244c6174c79803e043a0ddc1bb044d3146511855498771d8443d4c218df24ca25fac40308024f6c2534b9f873641525cbc5f102892c665bc81a116352b9e250849708012b86084802495ab089c8da81c895932d8469c819918a12b0e0788c2e95630f2c3e645df8bbe1952557c4010806012c13c47db87961f6c9114aa98546028a531c4b7235247141e5871494c3462426690c694bf24bc4414a5da38a3cd42534a59898612fc6284a5587060e3c6594a53808e21ea516c4c1145927d623c89f49227130c489442f80e210ba528c07112392906140837f208d28f60788f40945b12fc6734a1382663bea4fcc4e323c127d64c489ee93e703bc10d49ef82263cec4f4c0f301e230ea4dcc227232601bc088499da32213ca4c4c6db09ca26341139193100201bc4c4499b803607224ccc395070631f24cac067090d263e2aa879b107d25ee035829492eb0bb425b8027235a0caa4b9c0f10d9a086a4b8c98d030203aa4aec79b0e2925662f2932e9297032c0a1491381e2086a47dc90d09e5238e3c680ea91930684365821891571ff4403871481eb032c111406180c203d244ac2af1331170601b85c08fdb0aa43f6424380ae090a08ac033022921fe02b897090ef135c98b48758d7e46ba0d3c22d034d0656390819490df04149ca41bf847e06fa10bc6cb042d217e01593c290a712dc8c54845806e4842413c1531ead2026019899c884f05cc21347f780ba32723e0c8270f81180625c86008fab00ec99d479f858214723acc0651a351d0e03b93ce8cab00e432a4741809a3c2a39bc50d12951c6626b92688a77082448943f387e614ea37ac4b51bd90b2616982c88de715a457046df80f22652353c4d703651a4e14592ae83971b4c0e5467b895a0e3c2794671900610fa334d23304310d3e10d834f0289196636581990431118626d84608c3f15dc35886928c031f8c41545bf896a135c8ca45b7a32612422c7c4b708ee099c7ef918a8b1301c494e45638f1248aa25ec6cd108220f425e878d21ee086a2aac7ff2625121e27292c888471cb49ec44218846121c21045538d8e184c9cc86468a7705bc9ac4361a3ae47fc1b042898ad20a2227fc06b058e1fda1ecc03b0e461462170c06902da07bc0e441a784622a920cac3e504c5045e037811681471c8c17040918e4600ec27f40278a76009c036855b0aa62962013c79f004e025c0488e1d1aea38f42a9819507b2028c6ed80631b1e01ac03380691c12369c6e48745016e08444c341958f3e38f40138d750aaa024472281a70412018c75785b7032915563cf853b0ada38f472281a70b8a187c6d341a780ce069a2a9c009007a018a170c03b05c114ee3cf80271ae913fe32a83e510bd0f660ab86de867b00ec39192548147046436f80a286770aec05342e18a2e474c92a41ff8ac24f5a0d2c12d03c24b7445b417b846e2bc209dc6a1093e210a013c79f004d00063918000825b1c8c985409f952e05f453d407b8aaa1a1c41082dc804f009c03d80910a7a3abc70e807d012e129424f820d1c6a15042a28e3d1c8a14342d6809f02f61b7c074814d06520d9c09682e1172d027e2a28e450a8238f4017853d094a127c004804509fe238c6dc8e5123d2369c1b68053013e021c3f688671c1214ec3ac89952172432431d840b2646372204fc1cf03a64f3c6e4402780f6025c70e809f1c6a00bc19e8e09034a38f40ff813b0e8a015c04580270dea219a0ffc33d1c12015c03d8e1d013e38d4017807d012e02440ff833b011637cc4348731014e0ca413e91d705ca0fdc1fc8db90caa394a0d2c33d1c12015c03d8e1d013e38d40178097012208340d2800900e607fc19d8da7011637cc43488670652475c3d280e9193a160c96141a58a1a01ec105820d034a37cc12880470049069603d833d1c12387404b8057013e)))) (q (q (ReplayFast.packedGroup 6 0x37123e9c46d087919ee5f8838f030a2f5c50f8a231bfa2f9425f84470cf6243448888ef110e376460880eb131a1e643f5893f0326121c07687d3180637fe6f585549bfb2fc44248a4d182137ae35d8dea9bf3182c77f4df581d60d7455a4df3869612d45d28df189aa4d6a1a5c34b176d37b625a882c9bd71e0c4f7c7df10511a5e34b8119077227ba6e2c6bb245620b43be87831e950d2e1a583931b890d2e1a58bb69bcf1e542eb4dc9892a10fa471c7e110510d2e6e48697030a379c5eb8bc717e20bac2608de90cf6243455a88d501da238c1a54de9888e29345f24de79b9237766088dd990922fc26eac8491a09373e4248d589b93372425a84d709fa372e08c847d076d372626b936a9b8f1ddc3bd922b18050f2e1e58ce7099634126e2cb91178e27a44294dc386ba0ee26e0c4bf0cf536ee1af8a609b73119c05a49a7898e1e4c36489a69b6f13444b94dab879a129a442c32d008e1226395827a869b231c4424349869a12241a44da9927e4e842794da7807e061a464c4c911911e9e3d383d29a1b0684365841f25ae08625abcb571a1a115c5b04b5788a211245ab4d2d9b4e34342298d2c9b4f11242268d149ad704646b541859b4e061408c8d790d76298c30585f11dfd34ee4248d3a9b4f04640c28b3901cd369626a8da389722f726d0c4ad061525763cc895c861f12b41874d9d8012062213cd24704f1366e201804b08010396009800901c9328e3c4882a81c3007c00880e098af315c4864c998232039c5318efc96db32646968b6d08a2328a1b8c07506e1363e25f84f29b0f1cac39384049aff0e6c1c98ccc98c7066c0cb8c629adf4b5c20d4735821e4e7213cc3ff0e6a09e26b6c7ef106d330607885f119822fd262bd18f17e906f60de81b900492fd62648972973f0e641c98c7296ab0db41b3875312392ce635d8d7895cf00240884aaf81ce298c77d4a6b8d7620b22dac82d0b6a039a1f7c3ef1691298e9528bb694c3030495b4a55960e01fc5d249f5967201fc63949e18d7648ac3be8cb4933303b46c347c38f8602b24c7c8a11136079a4bac11913dd252e26f91208e6b0ffc39a8402916b137421e469794aa1a5c678485385d60f223e9c5e512951e262008731155d1a5e1c18379199919a63af82e2838701bc0e143f98b161f521f7c07f18f9051e2fe81468797131c2678d3a87931e5453043299b2a41b214bc5e5028506163f483290efe1e143f18297030a11dc1338853080a095c1e583c91b3a062438a803f0eba0b8c3ab882286531f8c14b8185096e20c435c847704ce12dc429840515ce0f24199804503110c6e3658668828703cc0a141859afe04640c2831b0c021ddc1dd8d6f17e20ca41f791a909c6149a194c1191afe0c6c30083bb0eee35bc19087e317e21dfc3c284b7080e095c24d8a2314c621244c78c1086370ca40c28d7f07f213dc5f8831b0a4f2124608431b8fc6418c3c487850eee12dc1ea84e312ea1fa418d43f986520bb40c284b7065a0fe441544f787360e6465143299afe26645f881850232119442489f518210c6e17c831b0652149c81c90570e4200ec13288b524fa1f4c3df881920c90c6685592491d8106166bf818506320a5c27b81190fc642a46b544f78d2e326427b8ca28d2f1f8c17684b7078e136c2008bf5064248da27bcb6d14d6328c25b8b550d3613dc04b4319830a35fc6c74185896e061418c8b550d36009c27bc7770fc620c218cc119030a0c6434b84f71afe27846518b6d1b3634b227bc2ed09ee2e5e033806b06cd1a5e6bf86970fc642a46a48ca302320e64520c5f90c16416a18cc1850936138426d82970632278664c8b9e863335fc08c8ca316da34b45cb8c56852f35fc34b8bf0830b35fc25b89991482061482a8dd10d2e278414b91c5078e1f8c69882710802100c18c88ab04de48dc923843e863312dc2538319080132d64c680eb0db61d3c6b64a419afe266424d849f20aa0a5c52087e70fd212dc3f186010802100c3bf825104de06249238023002a22ac4118893088129066bf899920aa0a5c26e81190d2e33c462b80ef19690a5e14b869719310a5e4cc8ca319e234b414b8a4093332664651837f19e135fe23a8d7e8a4f149c97a80490655367e383870d0f39367600880230311360608d8efc8fcf12dc3f38785105535fe05a84b709f6126c6a0c4b70fc61804190840093e70a044f94b9780fe065c2288fe51b023a6a536c2b3055243820f5c1eb114129ae2288d2c932b13244b988a3110e03c45cb44f7896e13dc9e280aa83d7226c0f547c380d226523a4c22700de464a27bc03d015506b603481c2830b061425b84f719e2328c1bf8297078e06b421f8757053201c42428f3b01de315a0d6c075035a0a6214bc297035b1d3482e4185896e13dc6788a6b14da061413382dd05be06b469683c7087a10ec42983ff0e9235fc03487c30e4e00fc0128715041a34c20d6c4b709ee33c40d681848b1f00f405641ad84ce0b7c08c87611a820e1c2fe9055208e416c208860f20ca203c2c78ae70b5a46e20c2c4b709ee29b408c8ca306fe290482a8dd1208e34b415583c708763a640348d81035a06126cdc07f08a23a6a6cccd9905620aac81b4d999d2e0a8c74a4d95a09e0aac7514d93a5fe4a626c7c1190775360625b8069015609bc6c04d1b8c324e7a668c0690391) (ReplayFast.packedGroup 6 0x25c25a84d9030a0a3414f822307d2096c6e691c506be3be4952922b0efa1e0c628435f812e12d426c8185051a0a7c1118dcd238a046407080e724560d263be8dfe8527025c26c84b509fa11ac04b8119051a0a7c1db84b509b20a4c447884125820d643509377105a10f48e2872d0f8e288c4ae42939006025a0dac09709b212d408c8209131a03ac36d936d156a13f411381b51b760a4c25383ef04db05cc19941b584da06d2199c7cb07a50c361e0829589923432149cdf5076d09b62148431094e0d7c24341b5885210c42538a61090d025e6088849012d038e26587ef1ada4a4c20e40bb836a11bc70d88ab0e2a0a4c220409797e2025c25a830d06ca09b472f83cb1cbe2f1c1c38793096a0d945f2811908fe4de405a849b075635045d28bd70502112405d80e3064a0a5408e834911b6268c6b682b78ce6303214acf1125a63c72071d14125a6438a05dc47f26f2126c05a8d410756127425a8dc11cbe37cc1b28777105602ec071829512f601d410140e39036438205dc3fd066602ec02280e284db025c18687a726f6231c25a8bb71b8e0d945f284cb104a04645e38793070e0bac15b8bd708e64dd405a849b076e2edc6e381190d2e1f8c41684010d0a1aec13684910c1e298c073878b0bfa1da479042b785d60f0425782b7023a427a463c20717211a5e5db81192456180453180e717ae364434b47a78b7e0c3604b88cf1cbe231c25a922f178e082426b879309fa0eac5d288d917ca0a0423a8dc117ae062c18688eb134e0c5c253881f105a1a543a48227052a05cc3d38fb2934f3ec49698fdc91d7135c25a877726ee20ac34a881d0e920a547d748d991d6025a467c8cf07262eda467c097118e12d49178bb709ae13f446783a5174a371c4758be508ea37045eb822303160c3412d88d9023a3cc43c8835d1f5923ae23588c6919f025c25a922f09ae13f46e588c7896a13ec26b922e8d2f12bc1e0909e8baf2fc41198b908b6b0bac4d343ef88e246320ddc6d90375025e04b8c108157096c1cc807f08ae02aa04bc09707d306145eb40979092025c5f8434d899635b204bc097069a12cc6e0915d051a0e640c2818b061a3e321a6c097074231e41a685bf07d20f2c1468399178e2f944f98b9087d312cc1b2834d896637041d0828d030a062c1868e0b069a39c45f283ef0f260a047cd92d31f150d36146897b1f162f1c1408be4861b37f458342e9a3de175a04bc849012d0ad69bf84fa84472234439882a815702ac18688cd118e0ad2055c7b5056a0d341114097830a2f5c34b8c7919322fc45db84b51b8213541468b9f030a046412d84af1b8e2f946048097078211242da92a51bd61aec13b882d0f9e0fa447588cf06160ba4253935907e6003400a936b08fe295458380ab02fa39ca2dac449078212d46e08c091b8e12bc12d8b57061a236443988cd02fa23a458383e908fe1f3c2da8f08993342545f84b57896a48ac41580e7111a3c3c3da860b01311a5e0c28bd718f22e7c08c83b7051a376434b84b508d22d5c23f8c9908922f9264cc4b5051a061464c922b10e6428c12d8bb696af0a340c28b5720aa2abc6b086bb10e636144164dd998f22e7c08c83b71bb22fc2707c79305d6430a6ecc28d030a046426b84b50b7e13e46e0818b1ac221cc6c2882d0d76298c0738ef51e0e0f9478c4d85903a2edc12d90aa9ac30464915882b14c6039c40e8f1498f30a7c14643eb89560faa349c3cd0d2527e60be91b08f9b228447987cc8fa70bac25788588f9b0f042258d848e6b15b45a8469388da1a4a2b1c4d308ce13ea1edc8cb10b20f6c185428d851a2e921a5c1190c163582146c563069637647078e1f09c604645f8839f0e6a1f341468c7910821a5417689f90fa6386e25d93e89ba3111c4ce4c7985da138c1cf89f90ff21f4a146c4e3107e1fe41464735803a005c39a49f9830a386c1cd8dd08fa70e7c4ae875f07364172146c1190f9a138c1cf82ed030a27e49c491cd0d420a34087801b07a637a23e6c39f09c60bb414584610f9a200c23687d30882095c0378c79073e138c176828b08c211b43e98441092a0f3c037895d251209ac1954e1f8ac60d2c6ec818509c6082470f80eb0f3226341cf82ed149a386c55a855506c609ac3af881905bd387e25d91c49c3738046f4c4bb094d36a613d832e8ac70d2c25d85629af705d43544a41888e36a22b1c34b0ac6300c7078bf1178e0e0c6bd8119148135ee08c8d7b1c3627a408985f10c163d026bdc3731c1e37640c28bd7178e2fc46f48a4d17ca12ac26084f3121a23bc46a84e51af5386e2b1834a996b139410491c5196a20ba70cd3591c2f006c00a81109c2715f43544e1189664a52707cdd9069638245d24e0d8896107a65ac77f1969382e25990349c1312cc1d584d9251d381e1cd84f29c0b0f3c21e4e0387820fa23e6c39f0516136c8e646178c2e1f32700c71100460f4a071c01b01c537665d28c1106964a5c6ec4d6d8d9235b26fec17d181137ce25d85629b831ae479645d78aee17942eb42698f221e5468240df84d2037c197493f896613f21a5c34b176d19ee0cc81e686972e946f9834b17e219ec49f4d71921a315e2238dc0955f0464557493f972206145eb893f17ca111c62b8dc0927f130c1c78a1f14460a2c26d8849182235c42368803257e10f43cd92a5092a)) (q (ReplayFast.packedGroup 6 0xdc0ca4617896621da1e8c3d10c2d1bc625280270eee1264198432780de1bc20cec03b064d016e02d819c91eb12bc9af433580de0cd2475c75d24dd198603b866091c70a8487648db93ce08c44e948d991b22df240bc65b102d23661188af2919f124c21f48b98d0a19cc29c40e980260024074489f8d861b1435f8c64911f130c32c40ef81de32ba40bc0770a71203e8838541221d1f968938541225d100624d849308011f360b881888f9712c494140c18182129a09cc6dd027116ee972831f0b750e563e58394886b1abc3568d4484cf01242de41a78e524caa0a0c6af0d5a2ffa09cd22f02721b749178a8e8273069c53d41378272099c92881370282399209cc13908691f2e5368eb7054e3b3206dc0db004918b63168e5a8f8f2e6c11b8b7c8f4f2fac11b8b8a82f705ec3d38b8702f708f40bd47a784622bf23c2c72f0a3d1a5e34b87851dfe046c75047858242049c73146ef913a086234bcf411dde04cc735466981962e2a27bc4f70cd20a8c1588eb68cd343841528ecc89ef42cc85082ab1d6106fe36e81bf245a2a6a09cc1391dfe04c47504139827204fc7314435a0b6284c74c4395a1b63b0415590fa871f1c1430c437fa4a62a6c11b8a8e86ef0ddc1bf438ba31e49021bfc38b06fe0e54635438b996231dc1c58ad086ef0e3c1bb44318e7e14da1cac37506f22af21bbc37715820e2455d438f871e0e0c1ca8c6886fb004c4cd437786ee0df455c437f86fe0dd45624215899a081c10a44298d96068410e41b589ca06d220ec6b911c5105e26c84b3262d0d161ba834484e70824139822a87d3232c185434789960e3425788251c1d0d161758346867f096c1c68fa0853b0d1481d4215a31e23bc14e8215067e106a1a9c7930d9e081c1e084cb104a0dec3e982eb133e227c46b8837043210641a343338f2a3d8a18cc7250e5a208a136c26d15910c5626487cc834b00bc0d2428d80de0712139c185094d043608681c284db318c58c426b88ee1f920d7c4e5149a0dbc0e441919c2e0cca0c2c43504d9028625f8a40812f025c08c8191030a0a3491685d71446287c050826b174a13dc36d919b01d62ad445c898d09ca089c3a487f9035e002c4dc827312b906be0d5874f035e2b841f49287017a4bfc37d91a31b5109ce13981f7102a0c62135c0a1030a0a3450f8a230bae48b404b86db233603ac55a88b909ca26340c8811909021fe41a982dd05ca09ac3b0895d0c1a17c464e8267a4a2399c09a8ebe81430a3408c81850bae025c6fa83bb032202844c680eb0e9e1b6c2728749156a12dc1338d9281430a3408c81850bae025c6fa83bb245a120451184e50db6089c0d5919b01d62ad445c898d041206445eb826d062a028418e835305c61d84407860d0be2026420b83e11e4604bc77144179e3604bc7654353812e061414685d7245a0d2e36d84e503ee089a050c48109ca08248e28d31094e0fa42aa8313014219a2146c1850322025c26c84b309f6397c27e837307561114235847f08ea2f5c5f28bc7245e2e941e084c7050226340758ab50fd61e3407688f4830b0d4c146829f09ee06140c88df306950fbe0058ae686a706140c8809709b224fa149c00b0012043a086c01b002a04320c2c119051a0a7c14983bb012e138c1f788410d2a06140c884bb1be620b440e835287df20640c243538232182c5584185812e0464146829f05260eec271818503220fbc41f835906ba1e643cd8353012e26341b78185087a110412b83cf079a105c14f841d063e10a46ca872b0e2a004413d44299e7a360474d441d9b32412481d82a51d36105e03481f703890fbe04b828d052606140c8880306a734b46f98d6a85270d4c1498191074204644f4811310423d0a1e5c7850fbe20aa1a9c09703220e8408c8a4d052611fc4c44293812e064425993648323064414983cb174a046404b85d706a62ad4075922d0db6466c45c84e5044e26346bf8417102e07d423c8319257609dc1f78deb0c15105e0c8829307962e9408c80970bae0d4c91686db233613940758d7f083a105c25c8601036a1da48f64417974a34b420b90fa883b175c55a80eb245a1b6c8cd88b909ca089c5db841d09721f8c3008405036a07bc81f8318883b2f5c696825b21450fbe9288ec087d32b840c043cb8232025c0c882930bae0d4c55a80eb245a1b6c8cd88b909ca089c4c6922d0232205424082e50d0a028491d43539bea0ee2149c1911afe04640c2828d053e0ef41a983cb155e37ac13b9039051a06146968d7f052633344898c3b14b226721e5c28d032206141a98d2d02320a7c1de8d7f012e2634075874f07960a3414f8185155e41546f5881704ee496a1e5c4e514a2257a1afc88d10e620a21a9c35f03220464146829f077a35fc1a98aaf030a025c6f5894b08de09dc35e90390796096c5eb43cb9afe333461785f1158627d4261834e86bf04640c883531afe0a3414f83bd20aa2abc0c280971bd64afc13b903912ea0ac43cd8e990dde41721a9ca4d012d06d610491c513c1064604b84d9036a06449bc922e8323025c26c84b5032213f2149c28d04b60fa20c8c293051a0e6414f81b5012e13640c88c2f198e26549bc89f48323025c08c828d053e0edc1498185096a088c26c83e904b637348e2835f107e21041a9879b0f321a542539377105a38043e3819086bf) (q (ReplayFast.packedGroup 6 0x1b441a986830cfe366481a881b103e071424889b1016a038405c891d075613dc28889d881c3275c37a80e101690eae747854320410d4e64c881f05ee275c64c84b511c21bd491c87070032004405a84fb09aa134c8f380e101721a0c33f8d9910360eac27b83af1af20d4a1d5c81b0bf9038638686ff07560ec4070878a93b71ba44ebcc99096a1b948d9849f26ad274e17b850d20fe3cfc2e3908290d721ac8d949cb81ba16e24e3c81f193126de15284628bfb0064008867f1bde13dc4db85fd149522ee45d91ae9387018c8d949c189da41ba4dac99d10ed041e0838d6c935717749c348db893220ba1b1cdc713cd0bde6cf83630d6e0bda1b1cd9f11b6288c369836291b7063c6cf45fd8bfa26c2435c50d0a162902070c50f0a1603843d0c6bb0b710bde511818f85ee063c27286db004600647104711820e2ad2127c24f210d0bde17b8671909a2822288cd8114ca066451842f78ce2136417b83a91a8219c417b83a9016a13640c7802300320dbc0e2886b11b614444e986c113ce280c4ff8a2b14310bde26c8da30ce2063c26c836f004600640e2886b0e1a1c1c3d088430d421c441e984b50e1a007c27e84a7075e0bda338c5ed109a279c362818f0ce2008c00c89ab138613641b781c5139621ac4e088c9231e258437186ad269a271a4d5c84d13ce03c450486dd1356183400f8019021e279c0c7802309b20dbc0e2886b13ae277c4ed81991369277e0d089b493af277c5328197136921ae26c880308d610fc24a886a936b15ac79b49ab93ce007c00c810f135603c42f6818f0ce23d024d5c5ed109a279c0c78671004600644d589c309b20dbc0e289cb03323faa435c70d0e0e200c95f846b21ae4a0422046718ce2275c11d89b48ce308d411889aa86c746cc24f84991c8621020c7c3631b961b740c7886b04f713649bc418f86c6372c2f68673143a19f451e86c10dc625848c7870d0e0e279c464818f0f424afc521418f8cfa28f436086e312c2463c49e89e711921a1438386ff0a1a008c0088a03100611bc5078a190a56184c338864713fe063c0c9938f0ec609ec7e6912f07be42fa338c46f06c61a1433891c703264314323852b14d128f63568a188bf717d42fd49b18a1a142c8a543639362345c51e801f00322ad408884e50db607e434286dd0c1a089c0fb85ed1c4603ac6fa8363072a0b945254e238a56388a68bc815131928f63398a1c94731434285907f20ee150475049b18d0a1b7430686730032007c08789b1139628e42f68235147926c634286dd0c1a279c68b82351361345e2f68685141e143468b4e238a1a457a710c1af044d296e25d882e949f08f44e94a41a76e359a288c0230022142c2888475103e20640c38a40948f1e342e84a4589ca0dba521d18914b5290631c869514a928fe34a8d78945705f4520489d913a1b8a1a9ca3f148a290c5158a4706a6293a6e5c70d0e0e2ad46e580ea9c3f096c1c490a28fcb1f947664e0f819238062f1932e9b9b12c46e641b389ca06ca338c3c709be19c26ffc5411d4537b674d90670a8241a26ecc4d726e9373626b8bdc9b97041c3d04dc7941208bc4e948e18d6e143c28888e09b531e440788f449b3b1edc77d497d926625f2470c20911c1366600c8011015a322c0584d9589ae42ba3e5c2d30ec511ce23987ca873b0c0c1ce830095771c7455d4d93860a0cf26c8c30512d936161b1811091c31b54354439d91c20e726c0c197033628e24cdc03b133535fe20092189adb13848c94d6b8b8642626b0c30312d9093e286850b20f214fc840424d849a093c42c4d4589c2089a6a0c4b109f9146e310851a9a5b1be49e84ba182fa2e82686c06b0fe533e608d8086999b015466641a380b200b40d14ccd805a076c158808c91db188432a83e311d90fd602a83f4901f203c76049258b1a2492562c71b158932be2e28f4698f31c7463c47c78f8e2e9264ed133055a4452435c86b13cd21fe3a28543027e21fa64cc6b71bd931e618282ad24a927ce10080b092430aa40988057124227ca562c035158931ae30992c723610b86205863b05c1251e4a386e2907715dc358883a98d3016401581e10119319611d86e298c7012c9a34c518ada07f45cfc15b01652d5e917813915492c6691681bf15492bae02592f695cf4a6c4f04ae182964a824c2c985077100a6014813301152b263c88cf8958b164c28b45d786fe175c5524ac382f62c1c560cb91045e2fc255ec65b082925b63a282a10fee25b419e4abb860a495255cc22509212ac68d586a8955f1b9c3274a6d859a02e22efc3e30bbd298e26184ab078213cc10a890c90a703ec4294a6189721adc7a44a5589b22102529c6d509ae089a520c1972482112c4c74519805e1c6c28c499b8e46266a132c0370e420992509c069007e4b8a458c8b1085522fe3fb93bf10f222fa001c003010d27d603380ac93d30b344f449bd805a26f24f9c0570552022a4f4c31f14a51f462b787d093c31d1493f40a785a6029a4dccca50f41269e1518eb4933f0ea405a499ba4c2146a2fdc5fb0bfe2baa4cac0151b392626258840109f525ee25a882a8377135c0dd497590962a9a1a4c41d069226324afc84d153520fe271883e927f1d2c96547758efa1dd21e4c0fb0791244e03893a4911f134410e4877845e223a1e5c4bb079510a62648428832b) (ReplayFast.packedGroup 6 0xa40d28f05143a3e726d5c7fd079e10fa6c1c00923e9343605f859d23551696291932b0b4a166431286a8996b0b0c0584b2387c607845914c9d801a00240e44aeb80823d6a56ac747042528d65798b7d045e2e6a470d1c911c10a4664e8098821f136c1768367052212ec08780d5041636aa087c4bb09b60bb4378921b021d27ce36d89f28a3700e428d485386f6214a4ecc0571469143e2b8850e911f0b0c68641f183e22baa132c3e504c9168e367888e8aaf168c4ec43db8aae3d4a05dc4af07b5005e00b80ba94e31d2456a45b5895e16d22ddc3210b75028625580a0912b00cc44a400185620002512c4bb1969287e36b8a05896a1364387ca7124691c0626c836e84af00cc71d925484ab1c8c514401d803a287c502870f0e02095412b84b526da136451c84a71026360a00ec01d108e289250fc84d003b007450f4d9f89863744464430d8fd60c321f5c44707820faa6ccc6190c55360631291da803b298400e4d69903220442024a779b023be41828efa947b1b14920441990322632208ca77083210448004419883228f486c4a77a20228f48054a5d8f2e285607d918294171b1411a80ee916b077c737402184a6005c0108257038a22d40e449fb844e138408849cf8cfe1822389cea3209e0a948204709898608cc4b9453981e235a214ac7ef052909463f78d6c803b1a0c4e786830cee19ac33f8a1504a2282c00b87090a721c04007932b0e26008430c818d0d6e297403e89fb1b2e367c6da801c94bb282c380800f26561c4c0108619031a1adc52e89fb82fa27ea52ec0170e1214e400780211b3229dc6da8e790162007437486d5038a3f347c082db03b23ee200ec70f003a297253bc0170e1214e46cc870f001e007453b8db31cee02c452e801700421ba436a81c51f8a3dfc16d81d91f6d29de00b87090a72003c01085150a7e29dc3018ae11b2e3f440e280b105b63e0c0ec8fba94ef14ac53b4d998e1e00747c88f931b5e14fc7ca8a5d8dca4c624d6c6cb03322972128c67f14161a0c01086770cfe003c00b80ad142a06344e7825113f605f46cc80811359367e2a08f911f8a078c4108fb69b3339cc73e8821103639d41f08e829b2f365c6cc8fcb0a8a3f026ccc5410a863f0a6cbce791cee14fc73d4a158cee28523b2c2070d9a1d926c2c6b10ecb15dc3b24d8186120c1c81c4d77892610ea6b6c3c11c190c36223830c9947178c8bf47f58e961fd25d0c0cb17712e665cc8e8d202207847c14b99973239ec0ed8fba973307540e98eca86a3135c36a874914a61c6410484b50dea24dc27d8351084d2b8636a89dc8eeb138493443838d8e17ac29585d885eb0bd43ba41438706050a564c7ff0f3620fa53ac613261d29c6504884086573344006923a821f0bb40c783a306ce470c087832a94df14ac3234a698da62952532c6d50a75004636a92690022089a52ec22f0986263e4c78218949f1b4c35b88411412210a4a2c9451141292e2a28028948700b409f854324cd290636987a2947b104c20790dc8823402c2088ffe947320b434a869b108247142aa4a3585522312518c0711b0928a6017854500ae4eea511c30701a1287605e80450021286625c87e31945283e25d8e1b079620bc3bf871494131d3c41787690a01072e40181ca8137014c04d4a0380e647d24ffd08b1e8e049c75549f389ca46d24f3c2350ddd277e30986bf0c8d277635a86030dd11bbe36286ef0dc5276e399883093b31dac05f858093af150c7a6401180223d3a1a4c011069106ee00881ba8177004405d41bd802206f24e1c0111b892576008895c937b00446bb49b1802229722aac0110aa9108e00884229157004445547dd80221f7206ac01101a9245e00892c4866b004419a48eb802223aa470c01124ed140600885008e2b004438a4025802200921fcc54507f121ae1928ae08f4f1b5c400883c815f0544057470d8096224a383d1710b7a148237fd1a117d119c6021852083df05b40f7803f06c10676022819c8a1f01ac1638b428053202448b80288a1b015c4de450b80322eda1d5c2c313e5068e2a181a286c71e543c88d0286a71e54564431b807e01a40f780ac81b7004406b80da85ef0bdc7f28e9b03a63e3a17bcdad1cea0744743424f97422e62087c0110e624f62070c00d259d008e3d38c02803f2dfc11b8bae80332dfc1188af480231c1c3418011003219c451140198022006447083628033008c00c801f11c2043c37280e0821f1adc01182f70a1a00648d98dd71bbe473c2e78d9681c3043c070418f85da0e8c1b640238e0e2384011801106c5008e011870d0dfe1adc0c786e5049e206c97c88290f16008c17b850f0a1616e418d814907560d4a18dc5e91471063e00c886b0dd2055c0ad89c28047004417b8023003226c40c78a230cfe19ac33b8a6913ba29c4537861311c228d40e284c303320c6c7f887eb106a29d44e9c6d3107926c64e989b11445274e33f88e10921038607082f706a5069615881a4936300445278a0883f307e495343998db648d20a2c39900fe05121a1d05321320d0c7a3401180221c1e511818f908e063c51445fd89a21962213c427094d0d9624a8364856b0ad405a4511896a4a3a1d5c14901c10d4e4e990890b9e3d02070c2f713a6170c2e28f4480231adc383850d0046006400886f511c212d464c89d713b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c84c8525053e0aec130904480cb0a6c78285610e521d1402d904505fa42c40038583060e22fc14f80648173000c657406180063d1c7ce80b9211601847558289022901867ce80030172422c7a38061026604546f1874b104241cc15582b120a6091c82241338aca3e740018f470172422c030807d0b8a421441087670aa2206c8398203213618045914061824e00ac029829f05ae0b0483990530266021c0308ff30ece04562e29084817315947a3829b10423c14839803102963aac09980b9053e0b34160904507be045205cc7290171052e2b2872905b2498c33e8b9e822b414c7a3805305363c1467c886910ce47fc3d2825f04c6098417c86eb000e0a149ef8342817314940d4909900f7173c84240658a4a01462e79098805b42142e2908a80073e74001806f00ce01cc0388ff31d564214829802d208a01448328009059a02e4003856515aa01ea028c0510aca4bb484d81ef00560aa41f1887f032a422a001cf9d1bc6000c8228c6d009e414c904908500ca1594972862f21360454832814b053e0b4c1688eab20e600ac09983e3032a422c9a989d6832b04cc14d8f0502624d520a5c003208a013c2b2811520ca4824842814b213235ac84581ff02f31eb4003414b8aca1ca42924115859a02e456a800700f71ea484c40039f3a01ec82990bd20ca000c845829b26423c1484280cd860600dc27f8eab055e04c402c8115058a41cc099817880073e7403d9053217a419401b8729019a159427f8eab055e04fc08a82c520e604cc1ef814b0c5e147c995858300923c14181825f116622dc43c92db0005052e7ce907307be3aac12c909b080a1704542805904061d9c842411589fe3aac3a6891d10362084205909b20e604cc0cf40cda17a04642ee90650aca13fc7558167055e3abc98e8007210a1c7418281a280f7016c832807b1d560a9406690850a9e1db422f93210c764264845873f0f56001c2a882d720e614dc32d8ff2819b016c832807b1d560a943948de3019a422c0a9829b0ac23c1408a800704c222bc3d28759066e183408886e50016169208ac56102a6481a066c05b20ca01ec75582a5019a150c08c814b0a1a170c7828869213247fc1ae8d0f04c2001a016c05b20ca01ec75582a5005a1ca4004806f1fe6159429992ed26563e7484d861b03a605ac06940cd80b64194848807b1d560a9406682d720e6045429e8543210a1db422f85330cb618ec84c8f9d08623fca08ad09100b6419403d8eab019a0b5c8398133054a00b402b808d10d2219c8ff87a50856426c0ca8f9d0b9a153c8428f550eb202f408a4195a122016c83280cd05ae41cc03d8eab005a015c1528133011a21b4907886923fe0f7c422826305f21bac4bf8337130904ce0f085331f39033684885650199045619b85c31e0a426408a8d0f000d0336848805b20ca01ec75582a5019a1ca46f18abf149204cc7828049017a16c49958523004a168430a86a910aa1db48428f55115e14cc3178f9d032a426a066c53d0a86421422f876d0ece14cc41090990c763fcc7ce843120e501ee033814f05b23fea02dc05b1d560334842806d265a424202dc0cd210a00b4120907d21221d2c13f8545211643249908ff31e8e01ec092805b1e0909fe848824120fa1c8c0168057019a421415088951e0a01ec7a39321211604fc6e38a2908c642642c1858b05f240fc003407b824a01ea120d091019a42142a787290e96015c15082411e8e4c8422f908b213204fc46288c30e82205c96d8f9d10be3fca120c0cd210a153c3a5802d102e3fcc12181ef904241ca03dc0cd210a0a8439181ef15760cf400382f90482424481f807b2132422c2a289d880f701f4066908506e6096413f874b00f509062c185ad1452422a0f7c33900ae378c45788b70f4a4b6c46282850136426439c853d0a8a422c68692cb0c9e2abc2d5860680b700ec19c82a1060202dc02d88ae819b096484880cd0a7a07bc755802d0a861504845907d05361ca42998f051f3a04c44108eab06e609fc83982dd03c214943f6909883df033429e90910e8a019415081ef20fa00ec29f908b0bca48948398241117a18fe8ff852988560a1a120c2850fee4c0419b8f471fe6019c4c0923a83df07bc2f287bb211507be8488729019a14f4021932b0c360a8491d922525c214cc7f9907321363e7401b816b03aa034a066d0910e8a0194150837304b218fc75587bb211617942b781ef20fa033414d8007065e3c1453b8261158e22bc3d28387050907be848863f1d561eec845856f0bca14a415081ef048118fe848874500ca00b4320908b0c7e3c1444a813112421c744ec8337000e343c84c4641805a42443a280650542170c09f90990a1a1d1c434886723fe1e9455d8285000e0cdc97f463f805a4244150829b20fa1c8c31f8867115e245404d92550faa3d1c17c85831b6918fe3a280650f4a231414287f721320cdc7a387a3029a02f40898f5500de4bc22f2c7450542055c0a88f051e8e0c0c01988bf12da160c83e86f3212107be0f78f9d05c30244143c81b213507be3a2806503de22f4491828705c22782120d085244a3fcc39182a104fe37846f290730882255c20788bd15ce2b7c8eb91ff0c7e19041ec87d51b2609042f28d849b8f04fc4ec4dc59e8e01c42e1930521092766286927113b136d60a680e69b67) (ReplayFast.packedGroup 6 0xaec16082c51d5641148329073005e00042a08545210a422c3b393211fe63d1c0ed817f0c7e21a2000c0011f3a000c83e802b0576411439182c71d5600bc16290730582419414f8253009e421402c88951e0a01c443491d723fe1f5463c833d00aa160c00382f9211640fc6b54071800641f4017809b199a01da02ac00320fa00ac15d90450e460b0483282c71d56013c8428059112a3c1401782c520e60a7c63c833d000e0be42d6903f1b6a0142027c00320fa00ac1638eab005e0b1483982c120ca0aec822829f009e21a48eb91ff0faa31e419e8583000e0be481f87b12131013e0008f9d000641f401582c71d5600bc16290730582419415d9045053e094c04d8ccd1e8e3fcc9908a1d211624947824001800641f401582c71d5600bc16290730582419415d9045053e078404488b725b605fc7a38047210a4c8484580d10a8a0002023c54118d100ae3a6800320fa00ac7ce807b1d56011c822804f20ca42f47a38053104241cc0d282b10a7a15043b190850e4e361c03c909b11722c8a027c047208a021c02a807b1d56000c83e802b1f3a04941578f47264242142a08059034a02440279072808f021c03d8eab1bc603048328131024a3c147a3804700e2224a060c08700f63aac85e89e91e8e046c782408780aa030403d8eab000641f40158f9d00721d3406690bd1e8e014c043886923fe20848398089208a15ac1094089856204b2043c089010e14f4109904510420ac483940cd818201ec755800320fa00ac7ce803920ca03347a380cf123e21c40bf82b303dd033e83280550e9a033c00381118ad61a1a067c07b1d5603347a38053018200ac7ce800320fa378c38d881b2136146c32a85c10b2615048228f05210a011c03c8892819b0154060807b1d56000c83e802b1f3a00e43a68a512642102c842854100b20224436920f018201ec75588210dda41ca02ad08b00aa09d484c81110b86033202ad08b00f6034402a90731d56033c83282b3000641f42a280c102ca058455f40cf80563e74001907d00f63aac845854501a201548398001208a030401c90bd13d23d1c7828053016e1634067808881a3422c755813f13fe42f4832405580f63aac4b78ff300aa000c83e8545018200ac7ce8039011221a48eb8655009d030603d8eab00563e740f081d320e625bc7f9407b800641f40158f9d00721d346f188ad1b1641140608f05022a3d1c05b811f21161634090813320ca4bac84c814b01a20c24003879f0aba01ea0a5c87912321eac40480070a7a1e7a099cf471e0a422c090800320fa163405b872306e60c0c0b18257055a4894839411f800641f42b78687000e164c1848133023e4192099c56f000641f45cf87d108de1c9c839909b07be18844cd411f8612000c83e859300724efc43e88b71036099484d411580d61d3485e827520ca426408a908b0ade1a1c0bc41158b860452060c06b007a047c06081490ae23bc208fc56f030503067a3803d00d6422c0608115a65a4212060c06b0ae20eac6f188ad208a00ac7ce9073050e000c83e853f01220ab483285cf25d64262015c02b0a1e3aaa015c1152116000c83e8de300fa00bc2a2802b1fe60154060904505961c341fe907300e2426c0ed89ff0e3e022443491d70a2e162c2c6800706763c12060c02b1fe6045484581ef000641f43918545005e0ac4666886923ae47fc1fc851724aa001c2c182f9207e42642e3800320fa00bc391925505f2151428b858307f2001c81f8dc5213100ae015863b0e9a01d406091df210903066f180750e1a41144b790730e9a324c060816d000641f408a908b0a8a00bc03e825300b2292c6d98f0513fe0114045886903e60d8208ac56b022901460288f46822b143c755802b0c761d34001907d1bc61a1c36f8007210a150440d909b022a3fcc09990450596084c386907320ca01c4159811f1e8d04ce001907d005e07bc66682b1116104563a6881b2136143c755800320fa00ac31d86df210a15043438de312de01d464990730e1a030482283e10c023212027c81d213500ae41081151e8e013c2878eab20e61d3401583ed192642147f981db02660ac4159904504264192099c00320fa15046538673165100ae83980c100561d343438007023e41941ac8050823f000c83e8541005e026c43491ff1b26173c822835b21310456027850f1d5641cc3a6800320fa378c03890bd04ea244c386906521320304822811121164c843439085000e150402c873d1b26497c298411184ea42642e1802a809f013c066c5592109013e0668913009d03362878eab00b214f4839800320fa378c060804f00e242f413a870d20ca4264822873d0e4614c452188951246422c78291d723fe05340ce404f8ad6013a060cde305620acc8229065009621ec244835507e246a205cc2d905a6419402d90448007000c299909080ef3fcc50e8f4680cb37ac995400380064242030c06d0059013e657908a8063044410f80c08057478c84240039f3a000c7a3806120ca00c4842854f05123aac0158125263a414c02d82a9208a013c90492e500ee186c7f981d302d6090c42f907310d20b4490288ff091100c6030906500063d1c3948f9d0172422c14d85611e0a00c40329053022a148c8588009019a411208ac06520a60a6c78280b7023e158439485830b4e001c511887d116e)) (q (ReplayFast.packedGroup 6 0x8bc0de86cd1092011c4e688a30da606ea0cec8490cfe17c41cd86830426090c369894b0cd6086c0e3819d046608e44ea419d897e091c0ce89d5146e0204227819b1d0a3f8c9798fe4843728bc1198240842719fc2f886830daa094c109839b0396086a109c9e314ce29cc0e084dd14f21b1c109425387361a0c2058a2704371b5433f85030a0a139455a92f101d626343a4845f04361ad4374865d14e20df42cc88272205091e1208a328487090c1198a3a842714242828507042624ac48d893d0ba6266432341bd837a26ea121ca3b0483130c0cec0f1033905860b0934e843f4bc4538837d2355084e2818505010215220fdc849144e07ec34189d083f719fc50685f30426130c2828507045e07ec4d7821f070a0e5c1c889f713d627c427182ed0d9a0674076818f024a1e3450085d123de490210fc213045e1b4c35b8d79129619ac4fe8a010062286a0fdc67f0b0604640fd421393ca160c33f82131092289a109d38701d626343a782130c11086e075898d0e9e07fc109cca513724bfc075876f0e161394978898d0daa082435b939f105246d432e86270c3107fe33f81fb8c124e1a0f7cd830a4106f607d819c8377218c52393888353138c05740a1833602820d2c1611292191a0d1c6d5033f1adc374419d8a0a141c36691f1043503561d180d4832b218c2e841838a1214140cc864682ff01fc22b81ec82f312e43f18d7482c3141c284890082971df402541338d6e207c40c882d09262302098c0730ed904961cf846082431b540448226823f046c4f7851e8237169c3c240d389b212d435d80d2822b11d49a6818a821f32747d2410d9f1e042e5e78aff02fa2fda084c3df249503961f287d704c5036e15c8aea80571cb43b5804a803b00740154021803a008206ac01d021d034e00e870e81a3007450240cf803a287a066c01d1439030600e8a08817300745074011803a0042057c01d149d026e00e80da812300741a4408d803a06ea044c01d0379021e00e89c280f700744ae4079803a155203bc01d115501c600e87dc80c3007406a405b803a245a02ac01d0669014600e88ea809f0074280404b803a1c52012c01d0049011e1179240807711e450c40318956367a016d1db0d5100ae25a89c280531aec41840218216042401281bd0d25003e172804105bd00060009090800707dc19540018002414c0078eab005200ac822805b20ca000c7ce803f004207ec4ad8f47005a1fcc5cf8060805b0004829802b208a016c832800f1d56000c7ce803f004207ec4ad8f470ade1574016402180564114000905320e60a8c0078eab00063e7401f8021005215c496c933f1fe5000e000905300564114010800320fa208483982a305c100ae410800f1d564c247f9802b1f3a05ac001907d0072008483981d511da0a1a015c00f1d564c247f9857105920084014800120a60b2c0fe9073088202cc2078b5d192211641538d25075e4192010c0210053003c75580010172414a010c53d001e3aac0109045008200a4842806d0e9622e40584029801e3aac010904500821cac29e800320fa14fc8458525015e0142010c82120e614f40078eab0002414c001907d04b2016c15190650042421429f908b10362e7c628909b080a19f47ce83e1190d0086001907d0076000482982a3001e3aac03687671686206c7f98f9d213607540b5862101a5003e0f7800120a6015c001907d005e37846f282ab001e41140148021117a230c8eb92db124e02340e781e103b63e747f9816d0ece18dc842909b13c21c7c3638517261a15dc358861d117500a60079045000641f4017800120a614f42a08545210a422c3a587672642084c0158ff28043000482982ab00ae000c83e802f0042245448f925d10e2023404581cf03b604640148ff30ece42144f0863b064d0086010908500621d9c7f940318042421400790450002414c1558057000641f4017840f260225a4141873f0a2e0cdc84c8d0f000e2b142c58f05211627a4990802ba0ca090c7a34021801e411400090530556015c001907d005e378c4ab87591fc23fcc19b840b004224a44388047011a022c7ce81cf0232012c0b6863721361c7c986861b031a0fc41fd802b0053003c822800120a60aac02b807d1e8e27fc01481250ad62b54832402b80de00c408640218002414c1558759066e255c4f08021000e343c3ca909880431b1c001907d005e37846f2871b0a32145c309883a801f000482982ab00ae000c83e802f1bc23794391802b034a3e74007886910ce475c8ff87a524ba1f541ec833d04c610ac35882f907ae0f74010908b009e4c8484287591fc22784175840d0c261b1c2bb8906809f426c39382f9000641f43ea858307b249743d2800120a6016c83287230496140c6f08de51e8e00a40478007158a0bfc3bc8f0502b203948fd90850e8a1d644f088510682184c48487c08053414c84c834326950086001907d0faa160c000905300b6419402b802f00520fe47828007008a40fc4359099266e3d1a007c00120a6015c001907d005606947ce82ab088a00bc03e8ccd011a022c7f981cf023205b43b39085009e422c4ff8db3001e00841b0863b12462782027c00320fa15ac29488b7240242743ea402b8002414c155800320fa00bc2a090850ece3fcc40d81db081e067c84d4001800641f4015829f058e) (q (ReplayFast.packedGroup 6 0x2ada041c4ff0836027c3538083058a37cc194409f813e4d3420d409f88361c0404184b3058a1b746f9860b0bda0ca41fc84d71b9a027c27d81151f29095e12b80988863226444d894312ca188c37143298862211c19444ff8e02106a218c84715b50ca655b827f15d9095e4719114834b1d2c17240838836397c20d866f07964a5c19492cd0dba106c339929706520fb43378df3010617ec30780b30cce095c1e5914b034a062c0858fd0865319bc6f9841b0dba19cc2598083016a17ec30792970166199c3808329103620ac190809909fe2624218432981060f2c19481a58c021f8c3bf81a510450ca63378df308361b7433980830bf6183c94b80b30cce1c0416283290863062c05985031cf6093c21840838ce619bc20d92971be61c0441085fb0dba183c05985051dba01fc0418afe8a0b02cc76e8503908e10c40408ca88a0303c40798c3c8663221419844ff89fe3b2c15290de89ff0ac44d344bd83b639c2046c3ef09ae1b641048227011a030c32b44898dfa1c143b14485a22a45cc239c7ad22e91186362889d1415117e5a58b0d05d22d12218c847165909860be82610dc510ae0be86e307ce21944b5441b883637cc162884d15c6211c5748a4527262acc13f8ad0884315dc07d84bc883737cc2f786dd0c16213419a82c5148a4e4c206c1130819103e6948d270a2a3492206cf41080f03c40798c3488071f8c2018d9b248d0ffe968924687fb291460543fb8d5a2fb21fcc84715dd0fc683c83dd9bfe42021ecc09f15410f5e3608ca287a71dbc0618580879f1e1c3c0804a8757101c40983fe860b1ab41824361815a48ec0338224860b1abc6a942c58dba0b142eb83050e020b5a1a8c847156d0d261e083438502106a182c2c50dba175c11a88470e022e4a162c2c5037e06cc182823f066b211c5f94305858a06fc0d982fd92ea2a6a162c6a70e020b1416bc847154d0b1611d82b9908e2c2215ac30715461b746f982fd0c160ae452682b4857303bc5518e5f060a044c7a042b581de136425a820906821b6c4c680eb247a0d6412c877105710aa64f682b4831b0054004818c84c348840bf40ef869203bc551868317de08e458241479e4220d479241438efa01da077cbef066a050c5f78aa301de0d246f98a6103960aa45da82d717aa2f8c8c78d7082872fbc19a80ef06922634075874f0d6e289436a82091bd619fc04883430ff201e497f857d273e098430c931123a103be5f7833506922a8c5f780ef0d6e0cf417f81cb14c20b140a181cb06a20e6c1b0814709e50b1625f8be2828f0e6c4888887028e19fc5fc40ef866a30040e5839b14c21adc2fc80ef02871a0c58240ef858a0d441b084f3121a24448c7888701de2e3c5e28a2505fe050a1b2d18f0956115447d4361889e1154685435b89763702174c0f10d9a36dc3c882e886b30f2c03c435580f220fa1a4caa30692025a1a8c4ab17a90d264268bee868703ac4c68deb06550d061e580eb0656263219ec3cb0172386c03d87ff107d0cee0658cc0866b2124607432b8ff201ea193c17d03cd0c763ca92b4862b1f240ba861886271e5465142c589820b1214ec44905390b361d0847285970b2c1664307908e303a182c0f101e630e2180c313063a129a17fcc0101962ed217ec5ff1ae50b863b78a7085af25cc5c742a989860aa2168c2d1115d0986130932a8207040c42b42d18206213a166c1030ded0b2e081885a8593040c3f840ef8d9a03bc9208ce4828f02040a342c5897e339215dc45908aa322215ccd3104e6385c1e942a9897e313a151c4d917b90a260cb86ee817b137409080bd24d10a1e26c8936850b135449b427f8d9a09fa141c4bb015d09fe3ca827581f646248f78ca284cb1b0c2f08577231203ec3cb90f684c70c549204261801a18620fcc6d509ae12d40fc835084bf1f9c4de82598e9e4bfc3004257897637cc28f87850e6620aa129c3a922b9091e211844084870f3c9f941a5900a1fec025419d9a5a4bfa0c1c0ff232505863ca84cd26e1040e0ce8a210486040c50d81610e02289a0b0c19d108e2882081c1830206281c0b085bf13c905860818a07048e067451086bf0306081c1298a27104a06940b0847f032606843f58a0109a60d9421f42538206281c26c93790305091e1238103140d091e0ce8a210d5a4d3450b4103833a213451040ff820603fc01241838306274210dc1030909060e10d8183142e4d34121c84d140d090635c80d0843706745104183833a2884423818313ca289c075878d131a1fac28485050a0e1b1c322894d10c6338c2ed41fb850210820c1c19d0a12141c10386cb0332060c4a88861114e07ec10c848b12a61ab451041fb833a08c4510419d8cd6286c0fd8a270482067491c821b14d1084e1758b1083f707ec36482410a0a141c121894d10c6084a121c1fb0d92067428485050c8a1fbc25a90351401090633f85e91419086e3c687eb043506760ce8a068437142428285070d8e1744444864482c31424282816084271e442e841fb8cd6286a0d2c8250d9206920dec57d009506962848505034906760ce884903f6284435a86031072289a0ddd2310c8d0676341867f033a27144d485e9109227340e589bf037626cc36a85090a0a141c2728a45108623044e4878d0fd61b1c0cd85d1111219320ddc4bf0cfe27142f485050a0e) (ReplayFast.packedGroup 6 0x11d4235847d05ae185c776884717722f645f38ba704e22f22044c0cf0d5e02242fa8847028a0c1c2628aa70d7e319417e8518828b211c2fa84b50d5e322c7769035060e1afc371896111aa2f245f38bb9174e1e541a24089819e099426b82090d5e185c15a86bf0bea211c3718967110e4d347088261011211d46bc87e30c02350434a8317064237a4202816f0312327411580ed154e05145d34261954e09845d342718ef61522132c265019e09c40bd8b870d5e17d45f781990dde13245ed8803257e0ca40004271819e1b74138823116ae14a41438ff9075e0ec45c0850b11b21dec2aa82a3170a15245c142718d5e033c13883c70bea2e3c35f934d0aaa1b8c5c68b8512c22594309819b127a226c32483270fd62e0c51f8a54878f033c13886af040e1b141e381990bea1b8c3778961091613249a6855514ea2f821e3c0cf04e217d42aa86c50d5e0f1c3714555896a252c6ba92bf0d2a1f7c047937684e313649b6844504e22e3c2fa82ef0d5e1afc371896511360d6c7058b850336079c28bcb8302fa2e32138d36d088a136435786c50a2e06642fa86e30dde2594264889b04e2382c177835b179605f45f04517882e0ad2194c78d06510996067889f0bea1abc42382650dc62fcc5c984b5206a145a2a8c4b12069153e2fb81f48a93066c1a14329840e1afc35785770bc21b8c37789610916246c19443e983360664624437583361fbc8d7434385d60f04257825b06860dd41f488f08a6f23dc8d744cb88ae3e8a25bc4cb0c01109e45289a506990b7e16f927487331b6c272874925e22ad410484b507324db46dd8426891b2f540be8c06878f25848c78b8f147a2f8a1a1c4c706850bbe25b87e30c020f2c3bf8a3881130f1c26e82091bd20bbc25b8d3101110e26255838904b6368424683e6868711441a142618bee08ec3578bd904c24d346054271846219ea044c4650fc609c46cd807701124cf2194c3290ba114a61188b8e865318f448140cf909a033c041852927260ca2294c0830a131c0421a45078a0e2ffa07ac25b061502ae11d8a9e810717b4055808301ea2914083c84d253d03d604187010571020e36e810701ea020c067860b27260e1c36e80e716323bfc0658536820f033c05586d9020e020c36e860b0e02039c16b823b0a1214664238bb8864f112c193450981963bfa1a8c25b15210bf64b1892f268903d605586d9020e033a055c0cf27260ae40678519015608c411d939306a102ae067939301ea142407a85190106033c26a934d096a368c6f882fd06a2032c4238c470156307a17ec6af155617dc29440f5819e4e4c28c80830dba0bf42fb80f5070e032c215c0e71bf10e1e423884d199d03d617e85f70d8a146404186af019e13549a684b51be242546d1842b108e1dec07a8c8d195a0c1464d40f5819617dc1c380f48857211c66b8cbf04c231d217ec51908560bf229bc4c510962a6a215c6c50bda14640418537019e12d46f884d5212a4d343578da3085514de4238aca8a630a2c17145299862308c6098c2b0d860982291ca9901962eb228dc101020a009228cc5190a35142642685088a37033c426939306691466067870107fa13541d48d410e021b14118934d08d2211c5f38bd91456302a182c2310609145e4b0918f24822f9a05dc8e711960e3405d88f484cb08c45c940cf84ca1c040674461960208c45c543f98bea131c36085770f2a0fe21a2c4c70689033e42380cf18090d161408344819f033c188434986f60bac26685770f2a4d8a067c0cf04ca0ae411d82d704620ff46ca80ed09ae1b641138193038212d44238be7098e1b043ca8ca3127623cc6458dcd09f611141a443fd908e2e4a067c2650e02033c188c84717910c163628a2a819f099418886ab019e0c44132934d108e0c12188c2650e02211c602884707fa118418880831771118642383fd154d0c462fb86c106210ff623083fd086b211c60243fd84ca1c04423826504fe17841fe8dcd17250ff69a684b516122e4c0c584d7086a0ff47ca434997b20d245d3450d8bde07d2283cbd114562f7a215ca9715322a8454884af0782112c12d842a83f711440fd450589660ebc86b4141a69a0502281c0cb16fd14061d88db8898313042c044cb89361e22262cba1154d13063b984a688e71e4461e44618e02099221ac4fd02a63652162c5ef0589027e280809e83eb08d4230410f83ea043a12ac2a504a90b7e1cd82de85db1ee4239412189ba0482128c4cb04a10ad604182b484871ff412142a389620a8a092c2ed024910862238a62802f0f2c00b42518336094220dc4c1098a130c61e43798bc2179c69e4071897201c441642658bda21341328379083633ac5a08c350d5e140c4058ce109920a22132c84d08420ca420d85070842099413f8d4a8843141c266841b06f21414405836f0926370421a84210512349a210c8010dae1082284c84718b1141e1bc8b868a0b2c4c5b3850504ca2dba282c6d71626200421044ff85de0bc42c043fd87fa05f45ec4379909a13fa188c6e306220a5e0658379052d140e4238cf289ff291419a441b89fe08f420d884b161113fe19a841b948a05ea1fcc2eb06f62c421c3c6af1106221c49789670b2e1a2c3714329908e352a16fc387072632c2162c5e115c5045616f82e5008202b2041c41b1cbe020a04fcadb01f6)))) (q (q (ReplayFast.packedGroup 6 0x34ea060c0c110810cf663d8d3886330d9432c401798062fc4424801717e1084e707821286270c4c27889c08627417c27790fc856f1b1c2bb85e3162109d65e381b3889a2eda00bc1b31822005c030c4e30631005e0a38017030a2f1c0a380611721061625d8209030901865f286cd01f60c4c4a088a708520ada00bc4bb09be11bc52688031aea4afc4a592c10fb21e3435e882f0efe108c6878017087a11041e6868503ee01843038167075a0c8427b8c7d183a1f1c13a430f8d9a0ba607d83128367051c5db81b318221dec1c885e30e224e4c5c88c0d06922f5c17480c9067a15dc35886130b2e1d9449a848f11a60c3a1a4d39309c635e430087db0d2a34b49c48841207e01ec398872f0d0a35a43038bfb259607f48a542e984862f943888b91272630344638a5905d20cf633e8c0885d3111c0d086cd0722178c2bb8613067a2e941d384810426385407682e90c3d0cf6358844707821dec256825b0692233446888e91216380c19e83e68693096c358877b072212b4185848f12a624144748931071223d419ec6210b29084e05283a702b906ce60885e30aee0cf436d81b3156a466c0768a2d181a2edc5e386c707221e54109433d976e2f1c2268b9086330cf434a938910821e641ac42439296200c95f846f0d3a1a543cd87990486012c3ef8319105106a61c28bc6828f2c1c0d480310cd6051a198c0f301e22c32174c8a704390a0e57881a115f5051e58091991612051c72f82830bc61e8c3c88c990dca206c8ba4147896a40d464c87d923322c2437a872d1a5a1e2c0738317101a1da414185e30dca051a018cb070cd606a45838031075e12cc17480b480630cc40d48b07006207e4645867f106612441a48b730a561e447fc86f50f4634b434392cb22d10d2625a8ff9206a1e441a48b3716162cbc50a8b32869317cc57b8af10d9e0d22198c1a9160e116c2598417075e2dec33f85051ea2185c72f8c8b09fa071c5b18b1d16962cb424e81a107020a048048fff0a3a0cc222dc1a9160e07e40d48b0708b646645ba445ba3322c745bd8b3b0d963fe42f1834916951046430864a85071adc28541a995fa117c58380310352141c58384e505050f1e3639390835306a42c241cd90922a320d4cafd0a0e12ec35b805b270e06a44168605105e07342488afb15ee0e14277866b0172386c4f688111036071c1e389d30822116c0ad87e488bf2c1c230845f0d6e1b54285c9cf0dd1117e57e8ca508be141a230cb01160e00c457e884915e22bf435b84ef16124e1c33581cb0cfe19dc0998b0515f6071c2488b03023e068428a900c88bf1b4c22f8493237e21043a7881125fe346222fc6b7105e20b4696881125fe274a226c5e30d9a0d22046c08d03f101de26d828b08da01dc7024427884e11348fe4427964a114c5a643c9884e23221a0c29313e90a5623092ca84bf0f0414a421f81d62634104825e80632c1c018919916120d04530934d096a40d433581f90792087c72f91990226117c3c980f30f463d121e4c1c703160f645458f788683087c72f8c9923320ebc05a87a3103a0c3684787b120b90ba635b89ec843f087c57a8af706f60bac1e482e8843f2c048cc8b091ff2087c174caf104b319ac0fc421f85d229ea018c34115fa00c457a41ff90922cea018c0310a0e072c1c886b715ee0bac1e48af1148a087c075403195fa00c412c884903fe2dd212cca6116a6329458b884916ea072c9c984e311822d7c1868b72806300c457a839b14c2141c0e5938b0f1a096457c8a7b18ae2bea12cc5e30ef624444bc87bc80632984652884900620e445858b311676072c9c984e316662cdc18688c0806321246528a6104b22c2c5988b3b03964e4c5998031166d09666528af1095a212453084c304b213cc28381cb15f2111c57d450790922c2212cc90d231e2c240e5825887370e441cd8a8086830d04580446194061182262cb1310922c721a0c3410cfe12ec6e086b7105e20b4396851f10361314283851520f1141e5b4884916ed13165b88b6488c31d448f1836a87f32d044248b4a868312ec35b8a2503520d021e3c4230eae274a1a0caf704fe2bc218bca7b01962bd217ecb3305022c7a12ccafb11924e4c582423d9002274a10fc6db09ca087a055c2610112033c12c80ab08c2051411e425981120344120c84d17d503461308089019e0bf418b86db131a034412087eb0d56300454f86bf149a17fc4a38258862f12d413084d90112033c6008b8b0d7e368c9a690350a0d0bf61308089019e05149a6831718021afc15182fc86530ec428843178a0a155212ccbdf04b22ffa11ec23d17d50bf62838b8a81cb1c8407242f18336066462642cb97a205f45ff42718a5a14bc1654261908e3014044c84d011109660cd91ae8457115425584f28113022413280cf0456211c12c81bf175e2fcc5268ab50e222f6c07683f91779096642385f50d5e2fcc4c687eb175e2fbc526877b0d7e2f6c371819b12c2258c4b2893d125e226c8d7864917da1a3c30887e90d721f842ca8bcd0a26112c8d386388457022413282090976211c5f9818586821394075898d25e209640c081851a610226067808904ca0e640a2816f81d626343a786db096a135c1048a4d05de0d641a092ff05e234c44bd8e1904e5051630b8398811312d413284d7019e022411d84fb060e) (ReplayFast.packedGroup 6 0x366c2018a6d05063fb2198c6fd0df2203217dc33105f50dd63b082e686cb2ce4188c0ab109a2bf2132cb8f04622c12041c0d30622020c1b28265108e4e0c60742658b06139c1328b0486cb0c4404183651672211c13d8d5686cb020c59c831916e50d664298bb481070d642c1867301050d661ac8310848f02d41d7824686b32ce428442898d5a0a221a4c1632286059a188c84d17de2ce433980ce81130c44044884d19b211fc423936d19bd0c760d086ee86230c7418842479916091a18ec2a306390cfe9a68ad6863b21345de421f8d5a2f0a044c089063a2cf40698c33269a336c4238cdf0e02337410bc61303321ab411886c5040e17b437186ef12c2258c245918f127a240410f8216863b02244268cd88113022418c8475108e4db45a54319967202aa044c84d16720222177c39117510a16321800081132d040448cea820f0dec18e40a18db6082405040d381a6041c42685bf1799034e0838af9050a1b6c05580d3020e21345e64285820e0672136c2e5001e48ea134c3ef13e906764238bd8820f0674083421f8b96277a083c107109a376419a41079b9a35e435d810681431aec05041b5813a059a0cec4b909ca1f8c177882b01d606d40ce41078156041a10ece17090d06a626181a8842b13348ad41b387820a0446481a11add06a611789b4830b054c55a411780de484c08b41778016002422e403b8016295a018c16d24f1005e01d8df3002e00ec30b803b0062005c10f8ddc82770cfc4a7834c802f00ec00b83af1ea200c200bc0171bba018401d4017802e073c561817681831a6c35080c1027500c601d8031075e0a1401d8031075e005c30b8469050e30445e38be518062e443c981970d9e03ec65191ef0b4505de6018bc704fe2e42018cbf1007600c4030852680632fc40188bd6808f13fc3544031802e00ec0188047158100c601d80311722011e0c285268063005c01881cf007612ec10781771b82062c6fe826d008e1e9c3e7882b1a1e3e5a0bbc01708aa00c40e7803b06b606a424183ad03660e146ea404782ee339c1f586cd008e23920bbc455095608741e083eb032e23940bb8214843b09fc69a403197e221240188c11149a2e42018c017007612ec0188d5119e234546a48dc1101635d42668d4d1a9e1b343e786b1033203ec4fc8945043900c600b822f04d2202c01842699a0a09fc6ac41a9839e09a45eb4031845e06a418c4017807637cc01d8031242e005a19fc6c906e90cf624a8d7685eb1b2412887ef033614da136c26d038e3de2134c18b1bfa3e3a0d9c18b1bfa3e3203cc4cf270900ee03c81b304a606cc03c82f5007606cc03c847f00f24db417a81b3096a16fc81a87a304d20cf465e8cb318e6331c6178449050203ec7b3937321c90cf6463833e836706cc03c82f5048f11d425a8da30fc612da0f3c1e703c6076474941e79d9e075c80a41b380f23fe45db807903ce135c0d986bb096a0cf20f3c1e700f212d44638bd706920a1c608934d1916062c111824706c90d2603c81b317ae231c0f386bb096a0dcc1d8935d269a062c1ac870118221e8c134836506922e921b2cb2b16920d1c5b04359838e09b41ac8ba51bfa096c7bd435996362d245bc8b6109920d5205dc0bb11ad06ce03c8ff9176e0bd40d980790f462c1c84a8269269a062c5eb8dfd1b7a0cfa1a4cdfd04b63eb219fcbc7174a2f5c608834717c90bd66458078836701e417a8b91178e06cc601433d93da13ea17ac701073100ee6d1849b007509d682185252081091e5d28dfd067d079e84a807980f22fc20c0d0b7134502864c680eb0ff2060433e8d1a80f32edc29380a10d76079c27286db048e01e40e78a45067902860508c02848f149c52681e780f202842738ac1048e0bd452c81e71b9e1aec13a890d231e0d64366834883cf0e4461d82b714b2139c5608c6103ce34d217ac24700f20284293817907220adc2738ac118c23474261822b121a463c32c880b1aa9091e03c84e715820bd45c840798a4e091c5268a4525e21b6c10484e7002e1aec1b281ab0cfa37ac4c680eb0ff2346c03c436589ca1b6c35d833d94e215f46f580791319091e5c88527048e0cf4273820f0ce62b0a123c4e7002e0cf4606824717ca0d9415b8bc686cb130c1c8835581f61e5421493612569091e15b8c0d0d96139c1078ac309860e445e384df0d76200c95f846f0f1a03ec95a88dd114a091c10e433d89ce005c15b82f590a62f1a123c1931b92091a15bc4e31bd60adc0438495067a01ec17a804a867b1f6491142b78e061e6c1aa424789be200c6ba8dab257e091c4174275872208ac4248d791a45079e22784f3121a463c63d40a1976e028429341778d1a011e8c7804681430e442738583002e0d9413a8a4509ca2634075878d014213a43888ab5181a2f1c07682eb056d02863f58391095a028430084b90fc61da451c87310fd630345f2819b097e113c279890d121e23bc44d841f03ce0efc0bb83aa81430e445eb8c0d01422f9213acb9109ce160c00b8365067a4e4c13a433d89ce160c00b81cf158229641c884ad038e09b47f18389079a0e9c19e8b6d13390f362738ac1076a11dc7f2844f17c90e2652c8391095a08bc19e918f121a13cc1159284867b196419e436589ce29340bc880b15822e441c8831989862f5c18c8c0c86b321246334349808e)) (q (ReplayFast.packedGroup 6 0x20e0418bbc814303ac4b8876f131a1ffc97f8385148a1b6c10486bb014220a415e821c81e7006436e85ff0226101c206860b1be60ee416f8f3a81a30304067c0191535030600c8701018205bc1cc40c189b2006409c80cf00321b7406084b31c120ad47bb83a11be603442f681130c16382c079847f05f63d02079c12d17022e145be844901e63d92096c14103ea0512060c0190dba12d47bb80c126da11f41db82b701a2039c2f6860b1dfe0c5c58040c18dba006425a84d90182033c38083d508fe06ac5648243056e37c40a080e70bda182c111809903620e2417f812d099206844f341b19e360f7c1f08ef71e461f7c3ec83f3136105169a6821f0289033e0d88e090966006438084d902723ddc1d08a8f1c16033a09cd379027106ce03481c4836300641ea86dd035612d415b8df10bda182c111809906a22a4a0d5c019096a3ddc1db847d26d905ee1c982350d5e032c4ac8a5f0a7105160d58bba819f2a8c54a8a9903662a42041c2c507f61b043718967110e2ebc14b8bea803f12ac6c74019803e322c00f80cf016a007c10b814500320ea4041819c819f007c25a817b042606c40674217803e12d40bd8213019e1aec41683d51be637ac13b934d028a207c1ea8847042d08c64238ba6842719cc0bdc019060e051600f80190e02084c0bd8145056e37cc5e2826504370d645c74213803e1c0400c817b01562c120bdc27b003f213419a817b003e00649c9808306de124c6e08d13148a31044058d070bda0a243398b4e82f70cd400f880b148a0dbc2498dc102f62bf45c38bdb060a2fb20bdc673003f21345f7801980323fe400f807b909a0cd200fc01f1ff2006200fc01902f619f400c817b109a007c00c8711048617b403d809187f61afc0488b8680f7018415b84e30dba08dc6bc86010fc61f6c23c86952712210403d903f0e5e1cc420286850e6e07f42488607229506ae264831c82f70adc188409188b61b8a00fc019109a007c7fc8afd056e02aa00fc01904a6213400c801f0cfa2fb200fc711170e090c5ed81a1099201845d782b717d61dec35786bf003e02444ef852b0d0a2fa2048cb871292254449788a7271a084a00fc24317b60f0403082b70bda0f5427186dd17361174224801f0fd620fc42087990d2a024403d878b0fb220a2048c7df105221cc3429330803f4bf443a4019803202440bd819d003e12d481a81aa842f062c5848c0b174e10740be84ca8357024400f8019108e4d3425a8b0917922f9c60580ab03360c146f9922b17262ee43bb84d706860ca45d340198032425400f416189920d5200cc01901a6007c048817b269a2be45c1821717a5006600f809102c200645dd934d17022f0c1828af68033007c26c83291b1a02440bd934d031605849b68287075e006431d81c7170a2f8457d819902fa08c47bc4019803e12d4048817b04464d340c58019035602ac0d8c6bb13d906ae57981b315e1006631d81c70dba108c00c828104b63e7c7fa81d10505058600f80910c760512048c01f26fa0244423801f02c2091c5ec4161803e45741d7837308fe0244423847b07aa16fc25a82231792211c5c983d5177210745f38ba7095e0bac1e082810539024613d801f803e0584426884702f62bf45de8bf3179a02ac6f98baf10a62e1c526898d01222f6c3f58bed0336131c1938d891ad9058600f863b0dba2b0c426884715fa2fcc0558a4d0db603ac27289710d760b8200fc84d066a2ef400f81ab170e09fc42982411be62eba011c495119d007e42686e10dba008c42381b117e6252c40192bf08de007c34a867d1be60f2c05c86850a3e1d4c3a887470922181c2308440803f2ef400f846f0d7e137c40192bf02f21e3411b837b05d62e1c10384cd01f6058458888d711ba1a443e988a5077e357c10a41b1908e008c370863b0dba31fc0d8821b19e61e8c3ca86851a8647d429591630c0e054c6f9911306f60e1a011c6bf0dba0de41078bbd17b606842398df300460ba48f7821488e72f6c5de84cd041e0d5400f4379970e211c5f981ab8c764bc433e81ab014203ac9788193156a03b43c6898d0fd61a141bc41b3889213340d9446183ee452a22fc17d17d91046208893a87af26340758ab525e21fac3c680ed03260f5a22ecbaf179a096c5cd445b92c2463c4648bda88a701cc0ae444d84c24aa21bcc37907af1afc226894d10c60f5c2ec852b1a79113635f864b10ea14ac69f44318d1e174220ec41d1771038e1e080e2884723645d243998b7e0e62144c231051101de37e807681a3073c06840c1893203020bdc3d502f5020e1ea808284c3073c13040ab839e02aa206c11908190b463568430823f157c08f40e58abe169201bc03701c904b62918bde807300e412482d10259107e3ca8472883b2f6412d8ba6882f114c70f440386f6058211bc2371799050e35d88111bd6050c4144237846e2e0a1c2c0eb12e21da420e40e38892038a177c38505dd0d561bd83548713140c3348c2886cb44b4321913885e70f541c48da506c904064248b6281af130c2648b5a818f0bcc080857f01ae031a1f5d1870f390a36932828c8513132414443e7872e0e3459a43cd8b0235ea1d5c81b08090c660ea84bc82f7034c1c4817b05460c6415c424788ea091a1c4c08301a60d9418c934d0c021f8c23a84b11b4602d424d84d30802) (q (ReplayFast.packedGroup 6 0x32945e4417ba70e4bc40c98ab501da32942ee860502f615dc2a9852b177d05ee3018ca51781051657080188277329436a813b09ba0704113926919de064c07681cb19e61e8c412879102f633ac301867f19d22af40a2417b8c261b1c35885e30aee328c2a989390a5605ec480413b8d0632945a08ce103ca4bc46798791027605f20f4c6b50c061a220f2ca61194a33843418b410c36336422581e519e62ad435b938715c226343028535023e054440c88150fca33a20f2c683194a2d046708cd905ea05f63358cee82f733a43028e4881a7329433f867719ed02be2958cfe81231b5435b86e90cd6207c23689ed1a32124c1148a710186166c9cb401f81222ee40bd801f16fe09644248bae812305ec8cc8baf02f6072c5d684bf003e2dfc5228bb501222bd40cd898d0fd603ac3a784e50daa1adc53080af175612a46b688f3121e034c54982e11371034e25f844f0472381a00fc01f15ea0246341817a803f05ec33580d3177205ec00f8baf176a06640f28a93191619fc5ca8bb1010a02440fd889703d2084c5d9817d048e2eaa109c67702f507ee47781fb1756094484a8bac83f7322c5ca84b108ea15449b78bad17521fbc0fd409188ae114404841e5976a06640698bb90d9e134400f8baf045a0864450889b02f64d345308bb3175605f40f280810cfe2ec2069c01f175e1c041098bb4803f007c4248bb8803f05ec369894b01a62eb45da939317520bbc00f8a611755007e0cb822f003e1084486868d0715085e22a817d1359084e0bd80d323322eba069c17b0da6252c5d684c90d9608bc43b918f121a29845d5826304561fac09682ee81232eac2a88bac811b0e941d88091074a034c1d8808d170107d6341801881a70e941d884b503ea158c8cc80d3045a084c3418b4a842719ac10786830f220bec59f9183168d034e3358a6123322b6c567833f159a2a8c3c8834d03420bd44d08a8310c21a040698ad283eb46641d283b103ea2b6c3c8919915b612d42b18acf079219ac55141f5874a0ec4107811323321e8c6d48bc8811b1adc0468718837f0bdc0df88b51d0906fe0f08dad1ef106de8f583ea8363358c6d78d6703a636fa0d5c1e720e1069677081d72051067617684850f6645f2049c093014a0a620c8d2cb0dbe0692088c2a520a20a7c088813f8f6a424a091c56900864caa088cddf02221e7c410906120e20ab41599043115a3a9a088c74d0222422429e85590aca15c4841907b1d4e00bc0919061027e0642091c5711d4e159483d853d1042206c40a9071212e000415887bf2086177c0918f9a83231c9415782b3208641c42e28c6312de3d147cd8ff1085e074c1fa8000828f171484140198032051a0bfc019048905ee00c8bb682f300645fd416f80322a920a2c52b0bd2458a0a0c6c7106e26844d1886110c610c43224139932e16e209bc5e9229503ce079812c81731adc05c412d89c62302079c32b2715039e24981b681a71b1c3098a6e81a31cac3e540178032005a067c0190d06005a065c8491725030635a89ca815716a499c4097a0623dc4108908e8123006404b8ad88113006404b408380a209b203dc17d1815018610d8bc4803321340448335109a0224041801900c22eba00cc091011201ec00c80d306fe03ca041c0910106022403d80190dba0be42ff80ab1672039c1208b870726032c06980eb156a0d743058f128157022403d8bcc812302240674083909a020c0448334810717b442680830032030411a82f3041e02240bc87e90ce602440774083909a022403d80c1046a020c10780f31a22018465c80cb01550306044812c81072ce41078089056e020c11a884d01e502ae00c86dd046a0be42154089815603040448b3901a2373422640d1811203042df83fc811302ac3008b3901a208d41798089059a03043bb8847177205ec602408981560344060807b011235e43558b390a9e10d2068c01905ae030615180ab8182034403d8137056e02ac5c185bf15f104de068807b01a62e0a068c08301a237cc2ff807b028207d472f808881a3030409b80d100f60adc0558af8826f01ec0ce84b501a2135423f84f906e6020c03d9095056e2eac11a8bcb06762f42068d34d010601ec04481ab108e17fc69086ad03e9030603d819c810701ec00c8a9680f7020c03d934d02de04dc060823b01a211f41ea81390316020c84a8f8f0896211c5f340d181824d3425a8083028a05bc130823b026e37cc35d80d1105a1f3c0c8817f108e31d20c8c5ff05a10516060816f0476020c0b7934d026e0f5409c818b046212d40a2416f827205ba09bc17d026d05be04182b8828b0f5417c825b04463e2209cd37b108e020c9a681370d5a16fc0608bc90a1a2e4a09bc083108e302a068c083108e335a060c08300320b5a050cbf50e1234ba00fc447003d020e00c86dd0182020c0508061056e0dfc0df860b01ce37d4096834b026d028604180d1047e1b84060801906fe06fc5228385014203bc34283d681a321340684083909a0304041806100320adc09686dd0c1617b409c81451bea416a0a2c393175d04e6060808300320adc9c980ef0bda0c44121867d012104b600c895e8107213406083d501a200640798a4d09ca03ac4c686db041225c41c287710142020c25d8de9032209ca050c0eb12e21dbc5268a4509ca1b6c35d80a114e1) (ReplayFast.packedGroup 6 0x22e017878d13a61ffc05c40598f2a31da029c795170208bc5de402f8cfe05140298235075a00bc04583a318420164369803b0cee27749c380cf075a0e8c1d785dd02b6061451a8075014608bc0af8bbc814702145c685151da5022e029802f0da600ec0a283af014608f407589dd011619fc11a821903f6056c8ba40a3805e20544e940598cfe1492029c02f135600ec1d683a300a641ec83b8c210c0a149483c4053805e4e1c1d18059184200bc0a280cf075a04640ad815902a6180c302818500a5015e25d89ec80a714947518f011e86014c05183dc80a71494751805305f2015c2c9908d0642198c13a871308c5028e9138f0d157a19944ca823680b300bc369908f102a20f202bccf501f6316a017c03b028a0e8c3d1802f0d3e1b4436a80c10152015c372908880af00ec017869f0182032c02b805907461e8c0a286d10daa02a475382f90146410c190813e814715140518111211d032e0a2802f0da21b5401d869f018202a402b83a30f46032c844858b0b1a424c1928f0281971b9401740a9875e01d404580a88183180c06040a9875e0e8c054822f17de2ef40cc8c1880b319fc02c40a981962e1a045c5e300eb08c45c54059805e056c0a780570da20e8c3d1814525aa016484481471e89016636892d502b60e8c3d183ad046a01648ba881b25f1016629f805901b244c202bc02f0daa1b441d187a30076051406783ad075e41ec51a80571dae056c0a7914f1ed219fc96a85c52291015e0ee81d7010a3f1c80e8235255619d44ca402f87461e8c01d8145019e0eb40178057011601d4894408b83be07640f18fc7203a022c76b407580ae0e8c3d1803b1042454a02bc02f07461e8c0a280cf075a015c0ad8075015219fc11a853f01b244f4939913081b3077c0ec80d914263f649398fce81b340c49399022815344dc0ef81d91fa640a4045c16d007e284c33a818880eb015c0ad83a30f4601d4410917480eb015c01783a30f4605141d6867f046a14fc02c927325aa01b43f9865b1fb207448184059904245a202bc02f07461e8c02b805900ea19fc11a40758a8a02a202cc14503ce016429e85450a7e2af476d4059828a079c2ee803b019e0eb41d182350cea01641f68075243a15ca02cc1e7023201640ee81e31f7e43940b68189031603641378f1d216a163412a405983ce0be475c8ecf03be3a040b68189031603641378e691d6616345544057805e0e8c3d1803b028a033c1d6805900ae022c09d8605046904ee0f3853d02ee2054993813b1d9e077c740881b0cee19ac0b68189031626540e4826f1afd04ee0f185412261015e1d183ad028a00ec3d1802f00b20be409d8ee1034a43bc0ee8fd300ae14f42a08abd22c5015e02b8119046a19d40f889b7013104ee01783a30f4600ec0a280cf075a0ebc0a986050276086c11ac17d0921086e41081778a6a07ea09dc225146a124404280a990423b9a02cc3ed00b207ec90e80751042079a02cc05914fe06940a98605157101660f38955086e0164045cee103c644da02cc1530c0a16da017c3a30f4600ec1d682f9023241ec6ef8177015241c402c908902b6054c3028ea71e8a2af402990830a8200bc828895500ea10cc21b921d06024af40454059a0e2377c1d683a305f2046409d8ea70a8a00bc82883ed12aa01d42198437243a420c18092bd00b2022e2319042805f00bc17c80570556022c23188692086475c18f83211e062b1484940a982ee00ec1d187a3019e0eb41d78235211202a409dc14f043502a61d187a3075e0eb4067803b02ee08d483d90891d4e151433b80a90cfe05f2054c13b1f3619fc33580a8846b11143d1815b02a618141218535046a04ec33b866b1f3602a6054810a827704ec05484650cca0ffa121d26909ba2984241417787461e8c0a28ff1048605dc838424383b63a9c0ad814f2112086e7a2908f24e6051a0bbc3a30f46208484741558ab64b5201dc67f0cee00ea08fd01303a23ef201dc11f00760554021821b0a4100ee08f8243074619dc01d8521267205da08fc6030dce19dc08f42518cca3272121cae10cee090c123c67f0a3d090e37c80b8806318c40184145819e006430186b501ba04e406781450485091621392b9169d090e12180cf0032180c06e83a30cee19fc93181772655090e06780190c061ad406e8787043a16f2120c4931ac908fe07092d884773fbc11d8ea483631d0c0d8423b83a63e6211bcfed03a63e5a11ac3f1104237b2118c22f17d508ae178819718bd088e3c8879519f9057e1b987950d9a0ba448d89770f7a1ddc35b8a5a8077180c06e8ae102be00ec10d421f8f221e546794047894a011a014d1710a42465c014421d8d32265a10dc6b513ba357434f924284334b2c3aa875113a5084e0a88ab482831fbc0a041fb9dce45a42a0915282fb084c0fd8017019e05f400c4213802e07ec0e581cf002e07ec55a86d509ca2914570884307a61adc53841fb83f621245fe41fb802e034c5f441e595c2005a0e0c66b002d04ee33b818a815f02bc069c4d70e321b5449b8153033d02be057813b194a19dc680884919d902be33b92f103262ad4076866b0276329467f86c702fa33ec2f1857701a602bc4c685d30fd610420bdc1e9003104ee09d81c102f619ac65288491a0507060bd8ca5148a2f120bec603233905ee09d884902f6))))) (q (q (q (ReplayFast.packedGroup 6 0x38e96a8a0302c902ee33f827a8077079c0d58ea703b63fc2019c02f07620854044867f2332096433583a90f46098c64c888d0dea1ddc33b909501c60dcc019803b0176081c3ca827b0d9a03ec0a08107061e379c34884f518e207e41408603003a43bc3a69174820f03ec3ca83c1098e24ec4a088f3114e237c8c48107028e31c20a0c6cd0c2606840df81bb085102ee26387950176052c13d8140829730b414e8c1a828306fc0a040bb898e30c460f82eb04b60d142248df71bf602ea01dc03b182a311c622814b184500ee01d8cbf14ba32ea01dc27b0f2a100c46a89770f7900ce4468795006630fc6858cb701f609ec0df82a5080500ce0198c25189e305c0df825b218224fc868403384f603ec0198cc5037e1ef44be8236806703ec36684cd040e0bac25784031622235c46e86910af215ec465824d10b224cc9a1803b06160f141e182370066325c12e827081c700bc1d88089193222348cc83a90f46096410a8b8d01c61e546618c951a1209ec07d825b1eb2054c04c40e3840e05840718a5d1a3d05866ad816119ad038e3c982ad18de038c66a42ad8b6a0d1c6554215811246641d48bc901a6022433f83a9170219ac84a84d1178a2eec13d81bf0f22050209ec683011104ae33b867f22e101e6175821526c201e2093c099084a04ac09e81271e7104ae74a812b1cd9052e175828102950aae0d28b8c854b2374499823685470204742429d868e096c6fb4299837e407a0a5c6c70f2e1fbc0a5429790922e1a144d10f21d20a8485f4287a1ce441c15090ba80ff151c03f427f8a9601fa13dc5e900fd09d62a2807e84e7150c03f426f8a8201fa136c53f00fd02866db80a0807712bc01d421981962bf20c8c565032107ce11e8218815f073c057403183e600c203bc70b00ed01c60da807084cb197c18a41238e52048a069c0d3002d098e530808884c3116422a844f190109162138245164d09565908b2f167a105c5a04253808e1e2a123c10b1b4d090e8cc80ee847b19ac04442378bb21a2c2ea4231a5ca04da115c3b5005e0eea10fc6770111070633b86e70dca4d220c8c0190cf2432a0adc21f0472015a08fc4c10d510206040807e81eb17ac03f40d5870601fa057c20900b74a340ad8a9a80af1e443ca8ada808f005c34184bb01ea02bc00b882d0dca07040ab86050c0600bc02b8633132a011a02bc4bb1b82005c53084bb01ea005c0578603038220b440d8019045605440c8802f00ae016c06a811e80b7015c00b80af0c0600641158191005e08c402d811f8cd6071c08f4235819607542768fe2823f047c11a905d1f2e13b4065423583be07647c2411f823e41b2118c7a3046a08c487d42358f4608d484781df1fb108d63d18053061908ae07a84bb015e005c417877f0dca180c0e0802f02ae1bc40a89269044a13740fb866b045508c63d8913c8457080c1be83cc808f00fc02380b084470e04675420380d2334493681c48383070402b8017015e180c07a802f09761b94417882d0eee1dfc01380c30d5218b492691db0c3205c4101817d0031015e07a80568187155c2c080c302b9085e316924d23b5064607a802f097627b405a4181a1121ec482d410b801a0054058404783161f3402391b88147028c03f40b9883e06641b140af897603d44f6801714c20d6c3418df3003212ec33592f9079602e401780af103600bc05a8247039e062c08586350cfe01fc96a82170301042e0e7818b021619fc03f40af802e03d43ae8c8b0cd62984341867f0032062c03f80af02164b540c8421b8be601fa085c10b0596032c2f9911509da44ca03dc07b17b1085e1ca824e83f701fc0c0876d1b2d06d607a86b7036907e63358cd2811302240b7c01702dd07c6407807e83d71cbc93141bf8a5601fa051c0a31d923b1c2a19122810b021403f41378ae604dc03f41b5811205ba0d2c51500fd06768ec818a830b1edc82e4013a5961c143818012830339f47e285451fa1004e8fa8013002a36620bec2f7037e076418c41799f263cbc2e78f9a82ef06640cb8c9682bf1144683410b9fa23f3429f8fc4811719ac077407f82f229845e7867702be2a740858b8904b21a0c5f486ff15fe062c22a808b103e024468c92f9173a21cc059807f1d51042e0bc86770215057e0bc867702fa2e24085c68315fe05e43358bf914c22f3c5fb810b042e2fa2085c17914c2062c57f866b212a07e4085409b874e026a0adc22f151d0566242819d0f6a445a0a7cca5002d052e2678181106d051e1c08281089245ea0a2d2f100de2ad209fc2c706d5031e06284a68137031c437809b036a009209dc22b05e234ca085c1c70216124462e8f7882231ebc3dd87b520c2417c92b905c821b075c73f40f58d6e005a06cc46b133d033e89d90cf055a445a065c45f1799030687c905b03be3ed2057c51f0f0a276a054c58f15b9028e892912d0a823b2a045c6ff021901663c1814a80770e3407a402f802e0e8c1d78145005e00ec02c8052807700ec02c802e80770e8c0a2802f0076022c20f83af043e106c22c867f0cd60d4c1b18085033207ac32c403b805e033c1d683af00b228d401d40598f2a02ba01dc677075e0e8c1d6802f00b200ec0a280cf0116107c10386b709764be4530882f0cd61f3c0c5824f1be60c941b18f911b623bcc11186cb0b0e16444248c6b1959) (ReplayFast.packedGroup 6 0x24c6c58313066e102c002405d82a23dbc0ab8f270042445c08c80db0112433c0ff93cd03b23f5c447913a806b055c0a8856d00ba00d40fe80210232445c8468f271ede459c9b390f1016e1d144c382a7053e0a8489d90cf07ee091a02ec05d00be3dba02ecf6d00ba43aa01ac0210232454488b8f271ede43c48178fd7006a02dc19c824b02d6040c440908d26ce03f210ac02102cd081e3d681f4833f067c77041f583ea44120ffc0190c0629f20f6c1ed2299067e0cf914e813f20d404f41f99a3207cc30641f59d7e09bc88641f39a32005a0f6d16104de3b7a0c8cea104de41fa0a9c9d3025a30820a0ce9d04e641d2042c0610f721eac88582751d890186030826d04e63b52030d14704ea3b62019c28704da0a22017cc55032e34aa010c21f005e08f40108153032200cc0e68085074e0182042c1f30042054c11e8b8f098600bc0a0819100660734044837317461164279890f113619fc0428263091a07b20f9c021047a00cc5f741cd97de08bc5c741c380ea1dec00f41bba266449c13a8ecc8353409413a901a833f09bc13a91628043098c01040cb8112032c37c867f1b064caa065c67f259501e641083aa8043087c0cf81a9011206440dd8199006600bc1b9867f00420e9c00f80791779008601981910196073c0c584d101121adc0cc86cb0c76054c017835f039a263c0e18613004107360e78a3508ba02147bd823f1ce50086019819102a600840e78a3508ae2f32010c1990d9617f445088610041070e68984571941067e0d4863b011206440dd8199039e054c01981c3039a072c10f81c70316032c0cf41cd835200cc5f941c38352070c0198bf30322112c019808903962f6a0e1c033179906a60dd8191005e0dcc0a081a9089e115442481c30112072c5e541c388aa2f620ddc2630c7606440e78153006602245c38b8308aa06ec5c981cb043e071c5c2818b0a2e066c0cf41bb8066054c14b41a384de407a0cfc1331ef90646044868302fe02240c88603006619dc33f80830342098c1d3821903162d043c9819f148209ec7e9417f9092020a002c211000a22a40bf419183ea0222063c0c70d51054e044802f030e180c0a992e7045208f4015c6d504121adc6e0882f105a34b43ec802b0579061e0d18088828705b4101410d847604340ee81d11d2104360868f86828312b400f4125971a08bc5f64109a67219c40b340f1a10e41e4136908081bf4934411408d811a022206bc83301072c240418087011102865ad8b1316d203c40a040878da600644ee808681072c2404484e50db61d241138ab5047a006435a81cb0cfe20e40758c9d039229c41be8ae11182106468b882714621f0c0ba81730afa020c1ca8af2801f0e7c0074021837e191a007c46d024a01dc145802101be003c3ae83ce810720640414087803237cc04681911bd6021c33f80f3047a090c0f983b905f6044c0df8f5c810f06ec19b80191be602340c88deb0342098c0a180ed24ca0a4c13e81f9038619ac07786c7010e12a42c28187039a13142f880d701420d3c8c7807d121a07fc222810906ae18d41ba81bf20b10426222829f05c60b743b087f50a9a06fc7c99083209640f47f4873f021107fe06b84f316de2d3c12f8b5a810f023400c8143052619ac0778263034206ec0fc86c71bd637cc13e80ed03224bbc043875d051e16140e684c50be2035c1a7807d103e0b8a0fcc46d0516136c0fc866b051907e621d8441092a201c04341438376006404681a103f2021c24a84930cd607fc236828b028610f20ffc0ef0b0a071c0e684c501e20a0c79941f9811a06843ae8585039a13140788f42839b073454441e789264c920ddc0191be602340c883b907f21e8c17d81130665023600c81a1003a12d412c9199191637c43ae92910f46023408982fb0f2a3dc20d0c26315f22bcc00c81bb034200cc25a86bb1be60aa20ddc019011237ac0d0822b01e6141c00c8089034237cc1de8deb045603cc30182630d760d7c59a825b013219dc10c818b0f6a1ebc7d58fad24ae3ea20d0c0890032098c6f98deb04ee07e40f382070376120c0e581a110922d620d0c0191be606840ff4207938e07e20f3c1f9138e098c59381e7090507e657980b5003237ac1318df304ee06ec1cb81f90116072c079842704aa2c5414082fd04b62d320fcc0191bd6098c6f98277072e022c4248b3b04b62d620f3c1cb10922cb20ddcb27166a2d3c0d0c38d034106ae3be8d188343096c045419187362a241c98b3482bf2fb40d28bea825f09140978c8f0896320a097d2b902bd02fe05f812e82c30584751416f85ca0b9c36f823082c341e41379080825f16742c041078c0a0222045c08b215502c6220840e8117041c853812f1d5a15c4044808b013209b4852853302464b840218fa10cf21994856842500ce02c481c82db214610140ef83e315f1022e044812f1d5a15c408390a7027a208405a81610032180c0df808a82c304bc7568821214604f404490390ae207640ef8ff71f4205b401f831b02a2080c3329246825f06440b08099020e429c2b5826f214a0a6c7839039025e05ba0c8c1610132041c853856b04de429414d8f070a663e8481c81dd025e0644301868314f5058608390a704e6052e33f8088828f002499541078ab21d2c40d8089020e1a1c68c4107a4e6156441091e305b9)) (q (ReplayFast.packedGroup 6 0x1d40d881a50489055e09e8039047a00ac00b802102ba05f41e981c081d304040158017020e0084290800b001246ac03180e901ae1aa2074c107002e148400686fd01d104fe0a782130f450446015810703f902fe015810703e5024e09c80d7001600242c080630d5101f62368c9c808b00840a8813e805704e406b8107005602fc3818045047a4b2a022c02b002e00840ab807d0222041c02281f10f6e00840ab8017005601f48c0804522fa1ec488b4045903620a2015c23d005608140498044821b48340b44045827a055c08682050072087c410817d008a1f32086c2050d4a04440ab8107021a05843278216821b08f40158205021a024e41486a50125043609e8039005608140ab824d021a18a40ce424d8042055c3db8ec103ae402210bd2cb23ea1c1400a821f0c3104b611b812d10b900ae10282170056008405a84b513d9085e00b81570e4a04f4410803901fa0536385825281fb087c11e86a50382476c0be402b808e00aa074c23d0c3103263528149044a085c41640938c4e0af2015c777020e005c04d80e923e6055c0888161022205340648017020e04f411e821f007200ac0e68125036201d435881a51c0215dc7188e2d01f900ae0a4802b0449014e01c8017020e04940d8807500a6024a102c0210d52009c3bb88db0d51044600b81070042172499c90b100923abc37d8111017e04e431286a909321294102832d01d1081e7f582071fd1065e0cd8197171d092e0d28c4c840f09b47f341b1837e0732069c1cf004209ec20a80d3043e061c0e380e1006a045c0df81cd248e098c2468f94822f44343db87b122c2458c92b915e81a7034c0e38021016a3fe42338117047e0592042c1b100310186042819f00c2021410341b983be39ea0d9cfd103be44ca07fc20301fe06ca0c1c4dd0372060a123d17722aa09b48b54245a02e07447e040738412058c1138073140613844c1864e82630084110813102c9016e02d85848447030c10691c0818302ec01084eb0182069464f8223071a0dac664904d065d024e0d291488113024c044405f80be0222015c02b0111054e0a98088814b0294044405d80ba0222095c12b011106ae0d580888407080c04441c183820222121d2ef0111087610e80888123024404440f381e60222096c12d011102f605e8088847720e4044423793a60222090c121011104ce099808884633464044422fa7160222116ca690111004600880888453299404441e98eea02220c7ca53011105ee64c808882d349a40444163a5ce02220a4c2290111050e91c808882731b9404441238cda0222088c6b301110406369808881f31b5404440e78dd2022206bc6e70111030e35a808881830084650838d0702332c67680e7031d02ee343809b808e34b203ec76b0185015604484450042078c0ec80c11d7e401c01f8055028500e606b803902223fe404480210032180c03e814b161200e40888089109219ac14a8b6b04f606fc8af408782022d6a03fc089109219ac33b826316d6086449f818b037e3f3a03ec08900fa00e400c8603004201fc83087af20b501fe3dd808900fa006401c86030042060203ec089003201f40a7860301121d1c00c86b50cfe19dc04381b70f3a47ac0d3876f04cd01f601c80d7022100e6044867f011200640f480890032180c010803902ce059407680bb01c6026c03e915f003201fc06e819f01ef1e4404140dd81124e1c0db40a781120874448407f8a2616cc03f916112561eb448d82368137022400c86030042038c04d4039811219fc0bd92d500721edc04dc089017600643018021013500e6044817b25aa02ec00c8603004200e404dd10d00fb06fc58240398112006457080890042009c0bd92d5017600643018b05037e457c8b0803915ee343c3ca9162807302240bd92d50032180c05d8b05037e457c03e86b5004200e428981190b66048c2cf827f02c624ac076851b1236185411b86a90f221b4c5844039811205ec58281bf25aa02ec00c86030d6a451401c8149027100e6044808d01760064301802102c63dac06e80a707ce08b404c8a351626025404d82db01ee03e41088169225a00e480f92ab1f9508b61c88af482f705ec04440bb817602220dbc0890d6a1d1c0db411181123ff43d180190c06008408890888457455c774827522f104be0978056841f0d9c470836c8403273c04440b7816e09120ffc0f504362a7a0fec75103e747cc010806d08a507b63fe8e048397069c08cc021008604620b5c26d1d1504be116841e823f47240ac41198092059a081c99516a1029603480a481fb0f1c49640fb837e3b6a067c0210169031e063811e816f0984097406180c207b2052c2510159024e35a8990800b001440d81f280bf1d1c3b18c4b102a054a02ec66b0dca1b9c101801b02ea2ac201ac1cb01110016083800502a2423401a91511ede00841ed911721e207dc034815700ba264c79391671ac2433a02ec1f700ba0f6c878806902ae04647939167227602dc3a282a703be261c7eb820f2556005c335860680bb006400bc603002d00d600281f7211a01a40ab81510ea6036c02e8021065e445c8a88f271ede022486784f1006a4834934405d85864d4201ac3030042046405a80cf184e03ec1ce400587b605440108119006a01ac3a9888b020e42347b79367205e01740e780a50402) (q (ReplayFast.packedGroup 6 0x2a60a0826d04ea3a7a052d10704da443a04dd12704da44ba04bd06704da41a204ac005004205ba049c00502324caa047c0c301cd022e045826d04ea3af2045cebb04e6440a01fc1b3007e44cc0d981d92546409203acecb03723a82038c0711f76078c7ca407183ba0784835406b80f20f6202fc0d702720c8c02686310b32039435486fd00be05c4091861880c7206c0fc406181ae04e4290851f00161bf437d8d810c55017e02687cc80bb47d496586f9028d01568fa92cb002a0e3a029c5670ce1009e7e6826d1f89007e01092f2800f45b40038ee904de455c00081d703ba40cc0188fda800f45b4003801f000a45e413691570086087c8b8401f800e45b40e780b3003e455c13691790002009c81980690636163c7ed8f2903be44fc16a911d09e204d454d847108ce02941ec40278002073c059819303a207647ed913f0e6a00fc16a802700ce44748798f7302c604a419c84f104222ab455981e71be1007e0219171247618c481980551fb5001e8b681cf003e45e413691570086001c4fa85c51ee5001e8b6801f22f2014c003405583a20002029c0210f72447200fc007039e0014059800100a6455c02a9033063601a491d8fdb0b1e01040ef8f2921a644fc18482d50152007a02ac001039e001405981d103b23f6c89f8735111e0b54167806721e644748698d911ee5014e06b92e11051013e24f849909f602ba025c12d0f3901160028021043e012c0228119039604ac0c2908c80970014010823d01c604f401c804b0186079411d81b104f6045a025c13d007208f400280d30042038c13d804b0f621edc027917522be45cc04d92ff037e053c0e6404f827a00e4002882100a6076481390290136013a029d137226a1d1c027c72525fe03cc8f5404b847a04f4002802100aa011c41090f8808f00140109114808b04f401c823d000a034c01080e301e2208440a804504f6000400280f1040e087c01090770302416c835819100be13b420982c7016101160028021047a038c07880dd04f60602015c00523920084015872900c100ae01091c90115009e0358cb480372c140cb8be2800b087c09e8005002f098c0c5400584c6009c01c81070036017c6458747009e01c400b851f00560084023804b008a001409f80d1065e070c6ce90571f1a164c165404b804e00e400d8017005600840254047804e00e400d801700560084023804b809605741e9806f00c6035c09c8821102a1aa407e812d2395012e01381070036017c00b802b0042054404a806300b9011e083801b004e013c03880170a3e01d4022c82102f9009e02380170136013c047804b0ed6041c00d80bb191600843bb80270a3e02fc06b8139102a04f411e882100721aa40e080fd23b60544068804502c601e40298179000208d424690690c863f92047c0170299011e0838017009e147c0108047011e024c88f9109222209bc76181510b9e3d82049c08f008e00840838017009e147c00d802b0f52442c78b911320c2164c41080b521fe13bc0df823d1a8d023e3db87b1008e00840838017009e147c00d802b22de4564795909304de3bac0a888211eea02d48a080c1058e0b4c87a8d6121a9011e00d802b004249cc990815c80370084023801b0222022e04780c7222d006e0238107002e013c28f80210036023c04587b71dca45441379166811f031c3d8917c8117006c0838017009e147c02380758f6e001200dc107002e013c28f80470056008488b8f15220e07c4887905d018e164c0a8813f1ebe006c0459009042206fc11e8c5e803700840a88f5f008e445c063813f00563c540838017009e147c883859320ba387409c80d70d524e7c8d58093003640241088b8a8037006c00b810703ee110c0d680390a0201d2023c107002e013c28f8021013601c40239119017e07c488781510b9e3d7a045c1f70ca605d41014047802e026c05f80470f62013c038810722d2005c28f915304de3b9c0a8813901ae008418684f10eee009c3c5870b0ed61aa406491db012e2e340d28c5318523fe41bd8c3680e3005c023808e809f041c01080c52392013c03880e90202031c045917c82031cb40bd40e9804203148e48071018e013c00b8107011644648be811b22a6423c278815e81171be438b87b1223a445c39d88350e621cb4045911b04921efc3c782c90c7606fc965910e818f1ea43db911880e31c943938230809f031c08386fb0dfa00ac00b802101d204e40278493018a08f419880710df61bf401580170042089c0c191db012501c601088150dfa1be4062823d066211a40278819027a00e424b849323921bec080820f06d201c40a88439020b062c0be40e98a4200340748092818f1be405f404f8df61be40da804e818b03140a980c7020e205411780eb0286005c11e813d0812206401c81010ce243340be41018042014c18640c7820e1cda062c0d7004230840628105002e054c00a84e302021bf4015815d172e128424b84a5018e03a63288618818b041c786802b0042018c0748c2109c6053c37d86fd002e054c7fc823d006a206409e8815081200e40ab8151033a1a8c2c080c50126006c5aa81890249067637e802b0042018c0838f0d02a62064610814f027a10240ab8039102a08f47fc80d701d2040435481c10c32042c092c26b024a41b411a8f96824b00e400b8107024a) (ReplayFast.packedGroup 6 0xfa2017c063102a206c016813d0032007411e802f0047008c12140638172002c0a580f10296002c05c809b005a04f400c81d900c309ec812405f83aa3fb2016c0b90059011e06b8139047a087c023402d827a052c11e802d008248ec0c380e08093009c0ef80f080873eec7db826d1f71010600e803b82960112016c13d0032002c0a5823d014600b4010821502ca0334037807103f6077c054402d829604f403a8017827a087c00b4029817e4082008c79100fd002e014814b047a04f410f80110236017c005802d0082018c01d4041803219c40be403b8022035c09c8029047a087c2cc86a90076003430c93410f8a208a01dc21f02960192016c0d70272038499585210dfa1664016400b8022035c09c8029029608f410f800b09ba089c0b4803b00c21664023403b81ae04e4002814b043e069c86587290b320fbc35491db0e0a01dc3b1400b802204e4002814b047a04f410f800b0076069a005c13d0296004400281390086087c055811b25ca007411e8041009201ac0058009193a27ea035c01101ae052c11e813d043e4cac8cb85211046166419889f325e205140d74049a326058c0a481e90936090464e827906ee0ecc05b90fa8087010c1b040418022052c10f92e5047a04f417182e7008201240b18c9d11f20342024c0050296087c2c4882307de465a020c35703d100460a5821f25ca08f402480f900d6023c044801125e201044c680eb00060b8c47e82e6802304f411e8049011203e4035801100773274112822709c20fba008c21f027a08f40a580290092004404480f9011e01ac01d92e5003a4cac8cb91710a421be420280bd2392031c3a4853b04820ee40ac40c7815a032405b82e305ce479c1ab810c817b030c37e80f90b42487c53891db0c32138470b8224802303e4972804d0b9a433499591710dfa0044999921e8023030c4c880110802062a044c04901f2023c035814b043e0222047c14b043e023c86540898112010c07c84dd044e05a497280310a620fba044d1710a42048405e808880d70124010814b043e0794084405d81061fbc5434049827a007402e805b0076052c10f92e5047a032c0248043009a038414986971536031c0358f931ce209cc7ca40c7829604f4063817e8197052c10f932b1bd6148202ec0210296087c08480c3047604648b880930396047a014c23d041204f401481c70d421a6c01d801d242a039c01fc209000a03bc02d8dbf050a375a014c4990412052c10f823d027a00fc0708028807f126424f84a3087e2044121403b847a087c065401d829608f410f80d300ba03a4067803f007600740a580d9018903a606980e5847a052c49f40d981a6033c01f801d027a08f4046814b043e05ec131881b037607540ed8e7d031a47d2069c0cf007e007406980d9026d0306060901903463a32060c0c104e609d480b40d381a6036640d817a81a7052c10f92e5019e00fc01d801d027a023406385cd031649e42588d7c816b06ec0628441045605dc2098c1681331eec3d8819e806f02d4069902b1f06406404c902d0f7e188401b40d381ca09b47bf40b5a03e03947c0403f816a00fc0a5813d016600ec00e823d011a087c1d282d904c603640aa80d2807f04f401d814b007e02ca072c0f507b1034e0c5802701360f640ea80f5204900fe05a82bf01a500ee00e813d047a02340a5821f01ca00ec07480f909ae02d407384fb0042030c0ff84950166000c338866105b200fc07840e981c2071c11f85012475039609e801d029608f410f80b5007600840c580750186039c07c9095038d007625a801c81bb3e447c9826f1ce1007600e823d027a13ec81a84d7038d02e60028200807708f409e8dcd0aa2071a00ec13d011a052c10f801d016a001426a83a509f602cc2588104803b0074408817a803b063c002813d047a02340a5822d003a1e8c01d80b900ae04bc151401d845a1e8c002814b0c1202d409e823d01660b6415f81550eb6007206cc23d043e498c97086fd0df2308441181431019034e19e8562810306fc0408e9e818f031c05d40d1a32e208a064cecd225e09cc89940c7818e2e640e981e104e6403a063c0bb1d9a07547474031847a00c205dce7d1f9a09cc7e84031843e04f401980bb0062207c1184031827a00cc018898b034209ec0384075803207fc038c07100e902ee09585af0175011e35482bd04ca208a020c035047a011c10e8040808f00cc10f80c30a4204f464e4041808200cc10f813d193a1c1a020c033043e012499c932b0dfa476c11e8047243e03e402040478412010609e81c680573abc0154033818e0324010821f03ee110c509804101a20064069814f157a011c01380f103be026c53f80d9006611d412740338066095a06cc1f7043e0364232823d021d0366278821881a707dc22180c9004200f411f865b008e03645098027021606b4221804101a5036600580211ff20d22068c1f7088600f4005810b0192008406881ad01ba03641a440dd83ee034408581ad1426110c55e80c90082009c023802101a703c451a80d304ae4ea414840d381a6026c216803281a713ac0ef8afc81a307940644027804e3f42064d229018f2af409b40c583523a3a060c16b1d1102fe1399024815f02bc6e940bb81c202c607c80e68137026c89940a5800a0084045c08b03e9011e01080a5008d)))) (q (q (ReplayFast.packedGroup 6 0xd40b08103005d00d6011801b047a052c00a801d000a03bc09c80c3027a087c36f8155157a01cc8fa8755132a1104000817d00ba020c42480a0805b00440118047005a00be13180150022007409e821f20da3e5c10c805f02fd00b601181390036030c3548011047a087c0224015805e005411c8023000a013c016878d0022007411e80ef027217740a5813d043e016c5f692450d8e06fc3098034802b008c002802f009e00b43c68011003a08f407781390bba052c09e821f002a2b9436381bf0c26016c92280358326011c3238575032a253200ac023000a007411e80ef029606fc00d8023027a052c00e8015002213bc897402f804600b409e808310661e8c008801d047a001407781390bba052c10f803516d200bc104924503d2064c02380ed0aea00da01ac13d02fd00b600e823d00460014077814b037e04f40a5801d0036008c00a801122d200b40a58023000a04f400e801b002a013c00887a9225e459c0ec859b008e4082016c13d01ed005609c800501862af4039805a8023007411e8023000a03bc0a5813d102a24fc0168237002a00d401f804101f604f400e8023000a20540168237002a00fc020823d029624fc07781bf2262078c008403f806a00b411e814b127e002c01f908320f609bc753403f8046205401a8015005a08dc11e814b127e007400280ef027a03dc0408056806b00fc00a8023000a052c09e8269006a058a020c15b01ed00d601f80150036008c002814b047a04f40598269006a080a01fc023102a04f400e801b005a08dc00a802f00020014020803f1be60ee2020c01d0036008c00a80051be60b7a01fc1131e76027c830402f800a016a00ac023027204f411e881b102a00541e8814b091201dc0178d45000a007402d813d0296008c002802d002a122409c823d103620541e88077005e351401f893f003a002c10f8263002e03740be817f043100fe03282c706820daa017c1c70452072200ac815005a08f40a5801b004624fc40d801d027a0054017859b046100de0df8552802b00b411e814b0046001400e813d043e1a8c35291db0c3207040068015015a05f4008c011010500be09c800501861aa41118209093e082c252803f237a0dc40e2402d8e8e205440d801b0046052c0fc81ab00960162011c02d1036002c00e814b047a04f410f893f00460104077802f16d22a240df80f5228a459431080171f9500be09e817f0047010400d80c3047a008c09e802f0162071a01ac0f90412030c0ba81731c260142017c14b001608f4016893f004600bc00d8035006e010c16081b70132022a021c02d006e1d340a5800b00361a1c0534037805a205440d801b006e10f424a8a6a806f00b440d801b092629aa017c02d0036002c0a5823d027a01a491d80030166163c07084dd058e1d7c3ae87a103da06f2011c23d029600b449f88150016007409e821f005e01040778263009200dc011804303a2025c1b24037801600b4017814b027a01040598815043e098c02482d3053e007411e80ef127e206c01b81d504f63f2c3218fd4809306345a8402f847a052c016893f0016005c05180c103b607545cc8e7904da39da016c00b029600b409b8abd018a018c0a5823d001600b409b86df005e0b8c00d821f05ca16ec8fa92cb00121be4131827c805f04f40d0402d805e00b4005814b047a0554030809b00ce04f411e814b0016055404d802d00c200bc018809d009205b407f406786360122017c13d047a052c005815501e2020c00e802f16d61b2410f8b690c2600b40308069037e191c4a68863007209ec3c8858f15123c7c08e80d4805f052c005809b09de03c2016c02f00da019c0a5800b027a00b40418193003a08f40788163007203bc4248a89162603d40df82111ed500be09e802d029600bc01c858e805f006c005821d0f4100b6005814b047a055404d81d901e1006e005814b047a04f400c801b00de00bc01680d700d60554031c1bb03b60764751402d803608f40aa802d02720014037802f003604f400c801d029608f410f8013015e013c0ed8d66805b006c0a5823d0eaa018c037802f029608f400d86df027a0064005801d043e00b4038820901f2004a038c1bb03b6110409d8071043603bc7688199055501c60108095072a02d2037c14b157a006a035c14b047a006c3b68221027a087c06b8995026201d2017c23d005e052c49f801a80c7039400d402f803604f400c800b029608f410f802d018a001409c80d7005e004a022c1c102e24d0406f402f809e36fa016c01b047a055200dc14b005e002c016801b008a06fc80b4045827a052c03180b9005a002c00d80c100ca00bc02287bb02960a62032c02105b202ca022d00704da4012017c14b001600b405c801b0046018c40a813d0032007411e821f01de00845f78065089e13b42208d371a6606948014023a022403c136900c8037018c40a80b9005a04f400c823d005e008c035804500ca110400d40658296002c00e823d01de019409e821f01b60b1c2878079091a0aec0214065814613b40524045902a002c00b8064804700740a5823d004601140774023827a00640a5821f0332066c011806b04962e32035c0b9030d008e0318815103600b4011406580ca190c89181d51f81019689581d51f9100be05c818700c6205440d802d027a006400e802f0046) (ReplayFast.packedGroup 4 0x208409e821f000205ec1318133002e3e5c10c884900f5003e002800b1042052c11e813d188600c2006c0291d1d001e12383e5004d000609e8083106600e411e808d01de002c40c80010fde06842368086800b002c40f8231043e04f411e814b0272035c003800b02aa00348fa8055000a20842cd86a9132a00546ed400da3ea0024009820d041602144ca8024800f0014005814b027a003c00380b308fa016c002814b027a001c00181391a8a09a40b140078016207c0a5821f001a002c0078005027a001c046805b01220682003c017001e001400588191042052c11e813d043e001c00d805b0832008c232802d003a3f32016c21904720f62011c0ef004608e45f987ef17b5008e55387ef1531007673e826f1f89006e005881f02f50056005823d027a082402d808d08d6071c6b140118016052c09e821f016611dc024400f8016206400080051042052c11e813d001e0044059847d01de3fb432190808023002c40f88210296087c0068160801f001410f814b001620840018161103e003608d82308007002c0a5823d027a02cc23680028017052c11e813d003a002c00d8023000a004400a8ddb005a166c01a8161211a02cc0178069000648ec00680e1040609a4007828b022a370c3d4908e805f087c09e814b0046001400a80110016)) (q (ReplayFast.packedGroup 3 0x24c071802a800f000c002800b1042052c10f801f03d6498c02980c30476047a001c001000a002c40f8821029608f409e821f002a006c00880b3000611dc236847d059e005c077821d0032030c0aa87a101ce018401e80f9151627d405081270466001c587401b827a00e401d8015000200140058821029608f409e821f08ea11f4019818b002f055403081d1004d0056002800b1042052c11e8137002a038c005881f02f6005c0028186802b002c0028821026e0054010814b047a002c40f8a0302c605ec00bc001027a016a00ac0050016208409b814b1579004e002800b1042052c11e813d00fa00c2000c00b103e) (q (ReplayFast.packedGroup 2 0x498a000c001000a04f400380190186039c07c8083106608f4046814b043e000c008805a800f000c0008005001620840a5823d043e001c00481ef0a424334009800c8013001c001814b000a0004005881f104208f410f80c301ce03e4007800922e208c2004c009009a47d4006c0bb03a20032008c02102ce) (ReplayFast.packedGroup 0 0x21f027a052c0058821000a000c00380831066000400f81eb023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34937 : (runProg 6 (evenMask 217) (s34937,get4 s34937 0) p34937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h39 h52 h56 h64 h78 h80 h103 h108 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3031 124),Z7332,(R u1 Z3 1)⟩,⟨(R u108 Z611 108),(R (R Z4143 u14 14) u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1355,(R (R Z5159 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2069,Z6406,Z2069,Z2069⟩⟩,⟨⟨Z159,Z3385,(R (R Z7455 u52 52) u80 80),Z159⟩,⟨Z941,Z4736,Z941,Z941⟩,⟨(R u124 Z1459 124),Z5340,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u108 Z2286 108),Z6760,(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z329,Z3591,Z7641,Z329⟩,⟨Z1106,(R (R Z4912 u14 14) u78 78),Z1106,Z1106⟩,⟨(R (R Z1658 u80 80) u128 128),Z5571,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),(R (R Z6940 u52 52) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z483,Z3842,Z7844,Z483⟩,⟨(R u56 Z1208 56),(R (R Z5059 u14 14) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1920 u103 103),Z6046,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,Z7179,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 (R u108 Z3098 108) 124),(R Z7364 u52 52),(R u65 Z31 65)⟩,⟨Z768,(R (R Z4171 u14 14) u78 78),Z768,Z768⟩,⟨Z1384,Z5208,Z1384,Z1384⟩,⟨Z2156,Z6494,Z2156,Z2156⟩⟩,⟨⟨Z181,Z3463,(R Z7495 u52 52),Z181⟩,⟨Z990,(R (R Z4761 u14 14) u78 78),Z990,Z990⟩,⟨(R u93 Z1493 93),Z5366,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R Z6785 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z357,Z3642,Z7680,Z357⟩,⟨Z1134,Z4938,Z1134,Z1134⟩,⟨Z1760,Z5637,Z1760,Z1760⟩,⟨(R u49 Z2531 49),Z7012,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z531,Z3883,Z531,Z531⟩,⟨Z1229,(R (R Z5081 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1957,Z6130,Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),Z7203,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3260 u125 125) u128 128),(R (R Z7405 u52 52) u80 80),(R u65 Z64 65)⟩,⟨(R Z798 u14 14),Z4258,(R Z798 u14 14),(R Z798 u14 14)⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨Z2207,Z6586,Z2207,Z2207⟩⟩,⟨⟨(R u65 Z232 65),Z3503,Z7535,(R u65 Z232 65)⟩,⟨Z1022,Z4799,Z1022,Z1022⟩,⟨(R u29 Z1555 29),Z5443,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6823 u52 52),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z373,Z3688,Z7723,Z373⟩,⟨Z1165,Z4968,Z1165,Z1165⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R Z7074 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z4004,Z557,Z557⟩,⟨(R u29 Z1255 29),(R (R Z5106 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6238,Z1976,Z1976⟩,⟨Z2916,Z7248,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3333,(R Z7430 u80 80),(R u1 Z102 1)⟩,⟨Z906,Z4472,Z906,Z906⟩,⟨(R Z1439 u60 60),Z5280,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2235,Z6694,Z2235,Z2235⟩⟩,⟨⟨(R Z294 u78 78),Z3546,(R Z7582 u52 52),(R Z294 u78 78)⟩,⟨Z1038,Z4849,Z1038,Z1038⟩,⟨(R u93 Z1593 93),Z5521,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2455 64),Z6859,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z402,Z3758,Z7771,Z402⟩,⟨Z1192,Z4997,Z1192,Z1192⟩,⟨Z1856,Z5958,Z1856,Z1856⟩,⟨(R u124 Z2674 124),Z7113,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z579,Z4104,Z579,Z579⟩,⟨Z1322,(R (R Z5131 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u39 Z2032 39),(R Z6341 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7294 u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3035 124),(R Z7337 u52 52),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4148 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1359,(R (R Z5173 u14 14) u78 78),Z1359,Z1359⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6426 u52 52),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩⟩,⟨⟨Z163,Z3399,(R Z7464 u80 80),Z163⟩,⟨Z962,Z4740,Z962,Z962⟩,⟨(R u29 Z1474 29),Z5346,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6769,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z340,Z3596,Z7647,Z340⟩,⟨Z1114,(R (R Z4920 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5591,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6948,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3850,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1212,(R (R Z5063 u14 14) u78 78),Z1212,Z1212⟩,⟨Z1935,Z6062,Z1935,Z1935⟩,⟨(R u126 Z2780 126),(R Z7188 u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7373,(R u1 Z36 1)⟩,⟨(R Z774 u80 80),(R (R Z4188 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨(R u108 Z2166 108),Z6514,(R u108 Z2166 108),(R u108 Z2166 108)⟩⟩,⟨⟨Z186,Z3469,Z7504,Z186⟩,⟨Z995,Z4768,Z995,Z995⟩,⟨Z1500,Z5381,Z1500,Z1500⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6790 u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z361,Z3651,Z7693,Z361⟩,⟨Z1140,Z4942,Z1140,Z1140⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R Z7025 u52 52),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z537,Z3975,Z537,Z537⟩,⟨Z1235,(R (R Z5088 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1963,Z6150,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7209 u52 52),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u56 Z3273 56) 64),(R Z7412 u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4274,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1415,Z5247,Z1415,Z1415⟩,⟨(R Z2212 u44 44),Z6613,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z247,Z3527,Z7542,Z247⟩,⟨Z1026,Z4804,Z1026,Z1026⟩,⟨(R u29 Z1565 29),Z5455,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6830,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z380,Z3718,Z7737,Z380⟩,⟨Z1171,Z4974,Z1171,Z1171⟩,⟨(R Z1840 u44 44),Z5720,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2603 113),Z7082,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z562,Z4027,Z562,Z562⟩,⟨(R u93 Z1286 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1989 39),(R Z6270 u52 52),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),Z7255,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R Z7435 u80 80),(R u65 Z116 65)⟩,⟨Z921,Z4516,Z921,Z921⟩,⟨Z1445,Z5313,Z1445,Z1445⟩,⟨(R u108 Z2273 108),Z6727,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R Z298 u78 78),Z3566,(R Z7599 u52 52),(R Z298 u78 78)⟩,⟨Z1042,Z4858,Z1042,Z1042⟩,⟨(R u64 Z1616 64),Z5532,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6872 u52 52),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z406,Z3763,(R Z7783 u52 52),Z406⟩,⟨Z1196,Z5005,Z1196,Z1196⟩,⟨Z1860,Z5974,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z7133,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4126 u14 14) u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1329,(R (R Z5138 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6354,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u126 Z2991 126),(R Z7298 u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R u108 Z3081 108) 124),Z7345,(R u65 Z23 65)⟩,⟨Z729,(R (R Z4155 u14 14) u78 78),Z729,Z729⟩,⟨Z1369,(R (R Z5186 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2083,Z6442,Z2083,Z2083⟩⟩,⟨⟨Z167,Z3422,(R (R Z7477 u52 52) u80 80),Z167⟩,⟨Z979,(R (R Z4752 u14 14) u78 78),Z979,Z979⟩,⟨(R u29 Z1483 29),Z5353,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2309 45),Z6774,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3617,Z7655,(R Z349 u103 103)⟩,⟨Z1121,Z4925,Z1121,Z1121⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6960,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3856,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u56 Z1216 56),(R (R Z5068 u14 14) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1942,Z6081,Z1942,Z1942⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7192 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 (R Z3209 u125 125) 126),(R Z7384 u52 52),(R u1 Z40 1)⟩,⟨Z784,Z4208,Z784,Z784⟩,⟨Z1396,Z5221,Z1396,Z1396⟩,⟨(R u108 Z2177 108),Z6535,(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨Z191,Z3489,Z7514,Z191⟩,⟨Z1003,Z4772,Z1003,Z1003⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),(R Z6800 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z365,Z3675,Z7701,Z365⟩,⟨Z1145,Z4953,Z1145,Z1145⟩,⟨Z1789,Z5666,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z7039,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z544,(R (R Z3980 u14 14) u78 78),Z544,Z544⟩,⟨Z1244,(R (R Z5092 u14 14) u78 78),Z1244,Z1244⟩,⟨Z1968,(R Z6175 u80 80),Z1968,Z1968⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7222,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3318,(R Z7419 u80 80),Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4314,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1421,Z5253,Z1421,Z1421⟩,⟨(R u108 Z2218 108),(R Z6658 u52 52),(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z270,Z3533,(R Z7553 u52 52),Z270⟩,⟨Z1030,Z4815,Z1030,Z1030⟩,⟨(R u29 Z1569 29),Z5464,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),Z6840,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z386,Z3724,(R Z7754 u52 52),Z386⟩,⟨Z1177,Z4981,Z1177,Z1177⟩,⟨Z1848,Z5746,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z7086,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z566,(R (R Z4051 u14 14) u78 78),Z566,Z566⟩,⟨(R u93 Z1299 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1998 39),(R Z6302 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7266 u52 52),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R Z7440 u80 80),(R u65 Z126 65)⟩,⟨Z927,Z4568,Z927,Z927⟩,⟨Z1450,Z5321,Z1450,Z1450⟩,⟨(R u108 Z2277 108),(R Z6749 u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨(R u39 Z309 39),Z3574,(R Z7618 u52 52),(R u39 Z309 39)⟩,⟨(R u93 Z1077 93),(R (R Z4904 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u64 Z1626 64),Z5537,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2494 49),Z6887,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3771,Z7789,(R u65 Z441 65)⟩,⟨Z1200,Z5020,Z1200,Z1200⟩,⟨(R u108 Z1864 108),Z5994,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2720 113),(R Z7159 u52 52),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z594,(R (R Z4131 u14 14) u78 78),Z594,Z594⟩,⟨Z1341,(R (R Z5143 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6370,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z3020 u60 60),(R Z7303 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 (R u108 Z3088 108) 124),Z7354,(R u65 Z27 65)⟩,⟨Z747,(R (R Z4164 u14 14) u78 78),Z747,Z747⟩,⟨Z1380,Z5198,Z1380,Z1380⟩,⟨Z2133,Z6458,Z2133,Z2133⟩⟩,⟨⟨Z176,Z3433,(R Z7484 u80 80),Z176⟩,⟨Z985,(R (R Z4756 u14 14) u78 78),Z985,Z985⟩,⟨(R u93 Z1487 93),Z5358,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R Z6781 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z353,Z3635,(R Z7674 u52 52),Z353⟩,⟨Z1128,Z4931,Z1128,Z1128⟩,⟨Z1736,Z5610,Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6979,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z519,Z3868,Z519,Z519⟩,⟨(R u56 Z1220 56),(R (R Z5075 u14 14) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1951,Z6114,Z1951,Z1951⟩,⟨Z2828,(R Z7197 u80 80),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3254,(R Z7399 u80 80),(R u1 Z44 1)⟩,⟨Z794,Z4232,Z794,Z794⟩,⟨Z1406,Z5229,Z1406,Z1406⟩,⟨Z2187,Z6554,Z2187,Z2187⟩⟩,⟨⟨(R u1 Z206 1),Z3496,Z7523,(R u1 Z206 1)⟩,⟨Z1018,Z4784,Z1018,Z1018⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5432,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6814,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z369,Z3682,Z7710,Z369⟩,⟨Z1154,Z4961,Z1154,Z1154⟩,⟨Z1815,Z5693,Z1815,Z1815⟩,⟨Z2575,(R Z7068 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z550,Z3994,Z550,Z550⟩,⟨(R Z1251 u120 120),(R (R Z5101 u14 14) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1972,(R Z6210 u52 52),Z1972,Z1972⟩,⟨(R u56 Z2856 56),Z7239,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3323,(R Z7425 u80 80),(R u1 Z92 1)⟩,⟨Z883,Z4336,Z883,Z883⟩,⟨Z1430,Z5267,Z1430,Z1430⟩,⟨(R u108 Z2223 108),Z6678,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z285,Z3539,Z7567,Z285⟩,⟨Z1034,Z4821,Z1034,Z1034⟩,⟨(R u93 Z1583 93),Z5510,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6851,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z395,Z3738,Z7759,Z395⟩,⟨Z1181,Z4990,Z1181,Z1181⟩,⟨(R u108 Z1852 108),Z5810,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2617 113),Z7091,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z571,Z4060,Z571,Z571⟩,⟨Z1315,(R (R Z5126 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u39 Z2002 39),(R Z6318 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7279 u52 52),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,(R (R Z7447 u52 52) u80 80),(R u65 Z130 65)⟩,⟨Z932,Z4691,Z932,Z932⟩,⟨(R u124 Z1455 124),Z5330,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2281 108),Z6755,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨(R u39 Z318 39),Z3581,Z7635,(R u39 Z318 39)⟩,⟨Z1095,(R (R Z4908 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1654 u128 128),Z5550,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2506 113),(R Z6932 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z462,Z3829,(R Z7806 u52 52),Z462⟩,⟨Z1204,Z5042,Z1204,Z1204⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6014,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2744,(R Z7173 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4136 u14 14) u78 78),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1348,(R (R Z5151 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u56 Z2046 56),Z6386,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3026 124),Z7310,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3032 124),Z7333,(R u1 Z8 1)⟩,⟨(R Z612 u80 80),(R (R Z4144 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1356,(R (R Z5160 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2071,Z6410,Z2071,Z2071⟩⟩,⟨⟨Z160,Z3393,(R Z7457 u80 80),Z160⟩,⟨Z957,Z4737,Z957,Z957⟩,⟨Z1460,Z5341,Z1460,Z1460⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6761,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z331,Z3593,Z7643,Z331⟩,⟨Z1107,(R (R Z4914 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5576,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6942 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3843,Z7846,(R Z485 u14 14)⟩,⟨Z1209,(R (R Z5060 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u126 Z2777 126),Z7180,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u124 Z3100 124) u128 128),Z7366,(R u65 Z32 65)⟩,⟨(R Z771 u80 80),(R (R Z4172 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1385,Z5209,Z1385,Z1385⟩,⟨(R Z2159 u44 44),Z6498,(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨Z183,Z3464,Z7501,Z183⟩,⟨Z991,(R (R Z4762 u14 14) u78 78),Z991,Z991⟩,⟨(R u93 Z1494 93),Z5368,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R (R Z6787 u52 52) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z358,Z3644,Z7688,Z358⟩,⟨Z1135,Z4939,Z1135,Z1135⟩,⟨Z1761,Z5646,Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z7013,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z533,Z3884,Z533,Z533⟩,⟨Z1230,(R (R Z5082 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1960,Z6134,Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u120 120),Z7204,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3261 u125 125) u128 128),(R Z7407 u80 80),(R u65 Z65 65)⟩,⟨(R Z799 u14 14),Z4260,(R Z799 u14 14),(R Z799 u14 14)⟩,⟨Z1411,Z5237,Z1411,Z1411⟩,⟨Z2209,Z6594,Z2209,Z2209⟩⟩,⟨⟨(R u65 Z233 65),Z3505,Z7536,(R u65 Z233 65)⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨(R u29 Z1556 29),Z5447,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6824,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z377,Z3708,Z7725,Z377⟩,⟨Z1167,Z4969,Z1167,Z1167⟩,⟨Z1825,Z5716,Z1825,Z1825⟩,⟨(R u49 Z2590 49),(R (R Z7076 u52 52) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z559,Z4008,Z559,Z559⟩,⟨(R u29 Z1260 29),(R (R Z5108 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1983 39),Z6242,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),Z7249,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3335,(R Z7431 u80 80),(R u1 Z103 1)⟩,⟨Z907,Z4476,Z907,Z907⟩,⟨Z1440,Z5298,Z1440,Z1440⟩,⟨Z2241,(R Z6716 u80 80),Z2241,Z2241⟩⟩,⟨⟨(R Z295 u78 78),Z3547,Z7583,(R Z295 u78 78)⟩,⟨Z1039,Z4850,Z1039,Z1039⟩,⟨(R u93 Z1594 93),Z5522,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2457 u44 44),Z6860,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R Z403 u80 80),Z3759,Z7772,(R Z403 u80 80)⟩,⟨Z1193,Z5001,Z1193,Z1193⟩,⟨Z1857,Z5962,Z1857,Z1857⟩,⟨(R Z2677 u120 120),Z7114,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z582,Z4119,Z582,Z582⟩,⟨Z1323,(R (R Z5132 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6342 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7295 u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3044,Z7341,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4150 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1360,(R (R Z5177 u14 14) u78 78),Z1360,Z1360⟩,⟨(R (R Z2080 u103 103) u120 120),Z6430,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩⟩,⟨⟨Z164,Z3413,(R Z7466 u80 80),Z164⟩,⟨Z967,Z4745,Z967,Z967⟩,⟨(R u29 Z1476 29),Z5347,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),Z6770,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z343,Z3613,Z7648,Z343⟩,⟨Z1117,Z4922,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5592,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6950,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3852,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1213,(R (R Z5064 u14 14) u78 78),Z1213,Z1213⟩,⟨Z1936,Z6066,Z1936,Z1936⟩,⟨(R Z2783 u120 120),(R Z7189 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7374,(R u1 Z37 1)⟩,⟨Z776,Z4192,Z776,Z776⟩,⟨Z1391,Z5215,Z1391,Z1391⟩,⟨Z2171,Z6518,Z2171,Z2171⟩⟩,⟨⟨Z188,Z3471,(R Z7506 u52 52),Z188⟩,⟨Z997,Z4769,Z997,Z997⟩,⟨(R u29 Z1501 29),Z5397,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z6791 u80 80),Z2329,Z2329⟩⟩,⟨⟨Z362,Z3652,Z7695,Z362⟩,⟨Z1142,Z4947,Z1142,Z1142⟩,⟨(R u39 Z1770 39),Z5657,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),Z7027,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z539,Z3976,Z539,Z539⟩,⟨Z1238,(R (R Z5089 u14 14) u78 78),Z1238,Z1238⟩,⟨Z1965,Z6154,Z1965,Z1965⟩,⟨(R u56 Z2843 56),Z7210,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3274 64),(R Z7414 u80 80),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4276,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1416,Z5248,Z1416,Z1416⟩,⟨(R Z2214 u44 44),Z6614,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z263,Z3528,Z7543,Z263⟩,⟨Z1027,Z4812,Z1027,Z1027⟩,⟨(R u29 Z1566 29),Z5457,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6831,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z382,Z3719,(R Z7742 u52 52),Z382⟩,⟨Z1172,Z4978,Z1172,Z1172⟩,⟨(R Z1841 u52 52),Z5724,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u113 Z2604 113),Z7083,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z563,Z4028,Z563,Z563⟩,⟨(R u93 Z1287 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1990 39),Z6274,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2934 113),Z7257,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,(R Z7436 u80 80),(R u65 Z117 65)⟩,⟨Z922,Z4534,Z922,Z922⟩,⟨(R u124 Z1446 124),Z5316,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6733 u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3568,Z7600,(R Z299 u78 78)⟩,⟨(R u29 Z1044 29),Z4859,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1623,Z5533,Z1623,Z1623⟩,⟨(R u49 Z2490 49),Z6874,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3764,(R Z7784 u52 52),(R u1 Z408 1)⟩,⟨Z1197,Z5006,Z1197,Z1197⟩,⟨(R u108 Z1861 108),Z5978,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2713 113),Z7137,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4127 u14 14) u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1330,(R (R Z5139 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u39 Z2037 39),Z6358,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2999,(R Z7299 u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3082 124),(R Z7347 u52 52),(R u65 Z24 65)⟩,⟨Z732,(R (R Z4156 u14 14) u78 78),Z732,Z732⟩,⟨Z1370,Z5193,Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z6450,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z172,Z3424,(R Z7479 u80 80),Z172⟩,⟨Z982,(R (R Z4753 u14 14) u78 78),Z982,Z982⟩,⟨(R u93 Z1484 93),Z5354,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z6775,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3620,Z7656,(R Z350 u103 103)⟩,⟨Z1122,Z4926,Z1122,Z1122⟩,⟨Z1712,Z5601,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6974,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z512,Z3857,Z512,Z512⟩,⟨(R u56 Z1217 56),(R (R Z5072 u14 14) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1943,Z6082,Z1943,Z1943⟩,⟨(R u56 Z2796 56),(R Z7193 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3211,(R Z7386 u52 52),(R u1 Z41 1)⟩,⟨Z785,Z4215,Z785,Z785⟩,⟨Z1400,Z5222,Z1400,Z1400⟩,⟨(R u108 Z2178 108),Z6538,(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨Z192,Z3491,(R Z7516 u52 52),Z192⟩,⟨Z1006,Z4773,Z1006,Z1006⟩,⟨(R u93 Z1528 93),Z5426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6802,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z366,Z3677,(R Z7706 u52 52),Z366⟩,⟨Z1146,Z4954,Z1146,Z1146⟩,⟨(R Z1812 u103 103),Z5674,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7053 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z545,Z3983,Z545,Z545⟩,⟨Z1248,(R (R Z5095 u14 14) u78 78),Z1248,Z1248⟩,⟨Z1969,Z6194,Z1969,Z1969⟩,⟨(R u56 Z2850 56),Z7223,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3319,(R Z7421 u80 80),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4318,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1424,Z5259,Z1424,Z1424⟩,⟨(R u108 Z2219 108),(R Z6662 u52 52),(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨(R Z273 u14 14),Z3534,(R Z7555 u52 52),(R Z273 u14 14)⟩,⟨Z1031,Z4816,Z1031,Z1031⟩,⟨(R u93 Z1580 93),Z5475,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),(R Z6842 u52 52),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z389,Z3733,(R Z7755 u52 52),Z389⟩,⟨Z1178,Z4982,Z1178,Z1178⟩,⟨(R u108 Z1849 108),Z5801,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2614 113),Z7087,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z567,(R (R Z4052 u14 14) u78 78),Z567,Z567⟩,⟨Z1304,(R (R Z5120 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u39 Z1999 39),(R Z6306 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7268,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3366,(R Z7442 u80 80),(R u65 Z127 65)⟩,⟨Z928,Z4587,Z928,Z928⟩,⟨Z1451,Z5322,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6750,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨(R u39 Z310 39),Z3575,(R Z7621 u52 52),(R u39 Z310 39)⟩,⟨(R u93 Z1082 93),(R (R Z4905 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1627,Z5541,Z1627,Z1627⟩,⟨(R u49 Z2497 49),(R Z6902 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R Z7803 u52 52),(R u65 Z446 65)⟩,⟨Z1201,Z5023,Z1201,Z1201⟩,⟨Z1867,Z5998,Z1867,Z1867⟩,⟨(R u113 Z2726 113),(R Z7161 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4132 u14 14) u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1343,(R (R Z5147 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u56 Z2042 56),(R Z6378 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3021 u60 60),(R Z7305 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 (R u108 Z3092 108) 124),(R Z7356 u52 52),(R u65 Z28 65)⟩,⟨Z748,(R (R Z4167 u14 14) u78 78),Z748,Z748⟩,⟨Z1381,Z5202,Z1381,Z1381⟩,⟨Z2136,Z6462,Z2136,Z2136⟩⟩,⟨⟨Z178,Z3434,(R Z7486 u80 80),Z178⟩,⟨Z986,(R (R Z4757 u14 14) u78 78),Z986,Z986⟩,⟨(R u93 Z1489 93),Z5362,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R Z6782 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z354,Z3637,(R Z7675 u52 52),Z354⟩,⟨Z1131,Z4932,Z1131,Z1131⟩,⟨Z1737,Z5611,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6984,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨(R u56 Z1221 56),(R (R Z5077 u14 14) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1953,Z6118,Z1953,Z1953⟩,⟨Z2831,(R Z7198 u80 80),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3255,(R Z7400 u80 80),(R u1 Z45 1)⟩,⟨Z795,Z4251,Z795,Z795⟩,⟨Z1407,Z5230,Z1407,Z1407⟩,⟨Z2189,Z6562,Z2189,Z2189⟩⟩,⟨⟨Z218,Z3498,(R Z7525 u52 52),Z218⟩,⟨Z1019,Z4785,Z1019,Z1019⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5437,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6819,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z370,Z3683,(R Z7718 u52 52),Z370⟩,⟨Z1155,Z4965,Z1155,Z1155⟩,⟨(R Z1817 u103 103),Z5701,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),(R Z7070 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z551,Z3995,Z551,Z551⟩,⟨(R Z1252 u120 120),(R (R Z5103 u14 14) u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7240,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3325,(R Z7426 u80 80),(R u1 Z99 1)⟩,⟨Z894,Z4376,Z894,Z894⟩,⟨(R Z1435 u60 60),Z5268,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u108 Z2224 108),Z6681,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z286,Z3540,(R Z7572 u52 52),Z286⟩,⟨Z1035,Z4825,Z1035,Z1035⟩,⟨(R u93 Z1590 93),Z5514,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),Z6852,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z398,Z3739,Z7760,Z398⟩,⟨Z1182,Z4991,Z1182,Z1182⟩,⟨(R u108 Z1853 108),Z5842,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2626,Z7092,Z2626,Z2626⟩⟩,⟨⟨Z573,Z4076,Z573,Z573⟩,⟨Z1316,(R (R Z5127 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u39 Z2003 39),(R (R Z6326 u52 52) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2976 124),(R Z7281 u52 52),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z139,Z3376,(R Z7449 u80 80),Z139⟩,⟨Z933,(R (R Z4733 u14 14) u78 78),Z933,Z933⟩,⟨Z1456,Z5331,Z1456,Z1456⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6756,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨(R u39 Z320 39),Z3582,(R Z7637 u52 52),(R u39 Z320 39)⟩,⟨Z1096,(R (R Z4909 u14 14) u78 78),Z1096,Z1096⟩,⟨(R (R Z1655 u80 80) u128 128),Z5552,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),(R Z6934 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z469,Z3830,Z7810,Z469⟩,⟨(R u56 Z1205 56),Z5046,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6022,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2750 56),Z7174,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z605,(R (R Z4138 u14 14) u78 78),Z605,Z605⟩,⟨Z1350,(R (R Z5152 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u56 Z2047 56),Z6387,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3028 124),Z7311,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3033 124),Z7334,(R u1 Z12 1)⟩,⟨Z618,(R (R Z4146 u14 14) u78 78),Z618,Z618⟩,⟨Z1357,(R (R Z5164 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2074,Z6414,Z2074,Z2074⟩⟩,⟨⟨Z161,Z3394,(R Z7459 u80 80),Z161⟩,⟨Z959,Z4738,Z959,Z959⟩,⟨(R u29 Z1470 29),Z5342,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6764 u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z332,Z3594,Z7644,Z332⟩,⟨Z1108,(R (R Z4915 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6944 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z499,Z3847,Z499,Z499⟩,⟨(R u56 Z1210 56),(R (R Z5061 u14 14) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1925,Z6054,Z1925,Z1925⟩,⟨(R u126 Z2778 126),(R Z7182 u52 52),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 (R u29 Z3121 29) 45),(R Z7371 u52 52),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),(R (R Z4186 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1388,Z5210,Z1388,Z1388⟩,⟨(R u108 Z2164 108),Z6502,(R u108 Z2164 108),(R u108 Z2164 108)⟩⟩,⟨⟨Z184,Z3465,Z7502,Z184⟩,⟨Z992,(R (R Z4763 u14 14) u78 78),Z992,Z992⟩,⟨(R u93 Z1496 93),Z5373,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R Z6788 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z359,Z3645,Z7689,Z359⟩,⟨Z1137,Z4940,Z1137,Z1137⟩,⟨Z1762,Z5653,Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z7014,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z534,Z3885,Z534,Z534⟩,⟨Z1232,(R (R Z5083 u14 14) u78 78),Z1232,Z1232⟩,⟨Z1961,Z6138,Z1961,Z1961⟩,⟨(R (R Z2838 u103 103) u120 120),Z7206,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3263 u125 125),(R Z7409 u80 80),(R u65 Z66 65)⟩,⟨Z802,Z4264,Z802,Z802⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨(R Z2210 u44 44),(R Z6606 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z3506,(R Z7540 u52 52),(R u65 Z239 65)⟩,⟨Z1024,Z4802,Z1024,Z1024⟩,⟨(R u29 Z1557 29),Z5448,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6825,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z378,Z3710,Z7733,Z378⟩,⟨Z1169,Z4970,Z1169,Z1169⟩,⟨Z1831,Z5718,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R Z7078 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z560,Z4011,Z560,Z560⟩,⟨(R u29 Z1261 29),(R (R Z5109 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1984 39),Z6246,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),(R Z7251 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,(R Z7432 u80 80),(R u1 Z104 1)⟩,⟨Z908,Z4492,Z908,Z908⟩,⟨(R u124 Z1443 124),Z5302,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2269 108),Z6719,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z296,Z3563,Z7584,Z296⟩,⟨Z1040,Z4852,Z1040,Z1040⟩,⟨(R u93 Z1595 93),Z5526,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 Z2466 108),(R Z6869 u52 52),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z404 u80 80),Z3760,Z7773,(R Z404 u80 80)⟩,⟨Z1194,Z5002,Z1194,Z1194⟩,⟨(R u108 Z1858 108),Z5966,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2681,Z7120,Z2681,Z2681⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4123 u14 14) u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1327,(R (R Z5133 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u39 Z2034 39),(R Z6343 u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2987 124),(R Z7296 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3051,Z7343,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4151 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1365,(R (R Z5178 u14 14) u78 78),Z1365,Z1365⟩,⟨(R (R Z2081 u103 103) u120 120),Z6434,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩⟩,⟨⟨Z165,Z3417,(R (R Z7474 u52 52) u80 80),Z165⟩,⟨Z968,Z4750,Z968,Z968⟩,⟨(R u29 Z1477 29),Z5351,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),Z6771,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z347,Z3614,Z7652,Z347⟩,⟨Z1118,Z4923,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5593,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6951,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z509,Z3854,Z509,Z509⟩,⟨(R u56 Z1214 56),(R (R Z5066 u14 14) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1937,Z6070,Z1937,Z1937⟩,⟨Z2787,(R Z7190 u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7375,(R u1 Z38 1)⟩,⟨Z782,Z4194,Z782,Z782⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨(R u108 Z2174 108),Z6533,(R u108 Z2174 108),(R u108 Z2174 108)⟩⟩,⟨⟨Z189,Z3472,Z7509,Z189⟩,⟨Z1000,Z4770,Z1000,Z1000⟩,⟨(R u29 Z1502 29),Z5402,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6794,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z363,Z3671,Z7697,Z363⟩,⟨Z1143,Z4951,Z1143,Z1143⟩,⟨(R u39 Z1782 39),Z5658,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2553 113),Z7029,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z541,(R (R Z3978 u14 14) u78 78),Z541,Z541⟩,⟨Z1239,(R (R Z5090 u14 14) u78 78),Z1239,Z1239⟩,⟨Z1966,Z6170,Z1966,Z1966⟩,⟨(R u56 Z2844 56),Z7211,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u56 Z3284 56) 64),(R Z7415 u80 80),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4296,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1418,Z5249,Z1418,Z1418⟩,⟨Z2215,Z6618,Z2215,Z2215⟩⟩,⟨⟨(R Z268 u14 14),Z3530,Z7544,(R Z268 u14 14)⟩,⟨Z1028,Z4813,Z1028,Z1028⟩,⟨(R u29 Z1567 29),Z5459,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6833 u52 52),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z383,Z3721,Z7743,Z383⟩,⟨Z1173,Z4979,Z1173,Z1173⟩,⟨(R u108 Z1846 108),Z5733,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2605 113),Z7084,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z564,Z4047,Z564,Z564⟩,⟨(R u93 Z1292 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1994 39),(R Z6294 u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2942 u125 125),(R Z7259 u52 52),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3355,(R (R Z7438 u52 52) u80 80),(R u65 Z118 65)⟩,⟨Z924,Z4536,Z924,Z924⟩,⟨(R u124 Z1448 124),Z5317,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2275 108),Z6734,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z300,Z3570,(R Z7606 u52 52),Z300⟩,⟨(R u93 Z1070 93),Z4875,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u64 Z1624 64),Z5535,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2492 49),Z6876,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R Z7785 u52 52),(R u65 Z434 65)⟩,⟨Z1198,Z5007,Z1198,Z1198⟩,⟨(R u108 Z1862 108),Z5982,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2714 113),Z7140,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4128 u14 14) u78 78),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1335,(R (R Z5141 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6359,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3015,(R (R Z7301 u52 52) u80 80),Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 (R u108 Z3086 108) 124),Z7349,(R u65 Z25 65)⟩,⟨Z745,(R (R Z4162 u14 14) u78 78),Z745,Z745⟩,⟨Z1374,Z5195,Z1374,Z1374⟩,⟨(R u109 Z2116 109),Z6451,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z173,Z3427,(R Z7481 u80 80),Z173⟩,⟨Z983,(R (R Z4754 u14 14) u78 78),Z983,Z983⟩,⟨(R u93 Z1485 93),Z5356,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z6779 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3632,(R Z7661 u52 52),(R Z351 u103 103)⟩,⟨Z1124,Z4927,Z1124,Z1124⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R Z6976 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,⟨Z1218,(R (R Z5073 u14 14) u78 78),Z1218,Z1218⟩,⟨Z1945,Z6086,Z1945,Z1945⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7194 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3216 64),Z7390,(R u1 Z42 1)⟩,⟨Z786,Z4216,Z786,Z786⟩,⟨Z1402,Z5224,Z1402,Z1402⟩,⟨Z2180,(R Z6546 u52 52),Z2180,Z2180⟩⟩,⟨⟨Z193,Z3493,Z7518,Z193⟩,⟨(R Z1015 u52 52),Z4774,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5430,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2357 109),Z6810,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z367,Z3679,Z7707,Z367⟩,⟨Z1147,Z4955,Z1147,Z1147⟩,⟨(R Z1813 u103 103),Z5675,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z7054,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z546,Z3984,Z546,Z546⟩,⟨(R Z1249 u120 120),(R (R Z5096 u14 14) u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1970,Z6198,Z1970,Z1970⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7230,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3320,(R Z7423 u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4330,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1425,Z5262,Z1425,Z1425⟩,⟨(R u108 Z2220 108),(R Z6666 u52 52),(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z276,Z3536,Z7557,Z276⟩,⟨Z1032,Z4817,Z1032,Z1032⟩,⟨(R u93 Z1581 93),Z5488,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z6843,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z391,Z3735,(R Z7756 u52 52),Z391⟩,⟨Z1179,Z4985,Z1179,Z1179⟩,⟨Z1850,Z5802,Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R Z7089 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z568,Z4055,Z568,Z568⟩,⟨Z1307,(R (R Z5121 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u39 Z2000 39),(R Z6310 u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2970 u60 60),Z7270,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3372,(R Z7444 u80 80),(R u65 Z128 65)⟩,⟨Z930,Z4588,Z930,Z930⟩,⟨(R u124 Z1452 124),Z5326,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2279 108),Z6753,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z314,Z3577,Z7623,Z314⟩,⟨(R u93 Z1083 93),(R (R Z4906 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1637,Z5542,Z1637,Z1637⟩,⟨(R u49 Z2503 49),Z6905,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7804 u52 52),(R u65 Z447 65)⟩,⟨Z1202,Z5028,Z1202,Z1202⟩,⟨Z1871,(R Z6006 u52 52),Z1871,Z1871⟩,⟨(R Z2731 u125 125),Z7163,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z599,(R (R Z4134 u14 14) u78 78),Z599,Z599⟩,⟨Z1344,(R (R Z5148 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u56 Z2044 56),Z6382,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3023 u60 60),Z7307,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3093 124),Z7358,(R u65 Z29 65)⟩,⟨Z750,(R (R Z4168 u14 14) u78 78),Z750,Z750⟩,⟨Z1382,Z5203,Z1382,Z1382⟩,⟨Z2144,(R Z6470 u52 52),Z2144,Z2144⟩⟩,⟨⟨Z179,Z3460,Z7492,Z179⟩,⟨Z988,(R (R Z4758 u14 14) u78 78),Z988,Z988⟩,⟨(R u93 Z1490 93),Z5363,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z6783 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z355,Z3639,(R Z7676 u52 52),Z355⟩,⟨Z1132,Z4936,Z1132,Z1132⟩,⟨Z1751,Z5620,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6988,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z524,Z3881,Z524,Z524⟩,⟨Z1222,(R (R Z5078 u14 14) u78 78),Z1222,Z1222⟩,⟨Z1954,Z6122,Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7200 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3258 u125 125) u128 128),(R Z7402 u80 80),(R u65 Z62 65)⟩,⟨Z796,Z4254,Z796,Z796⟩,⟨Z1408,Z5234,Z1408,Z1408⟩,⟨Z2203,(R Z6578 u52 52),Z2203,Z2203⟩⟩,⟨⟨(R u65 Z221 65),Z3500,Z7531,(R u65 Z221 65)⟩,⟨Z1020,Z4788,Z1020,Z1020⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨Z2382,Z6820,Z2382,Z2382⟩⟩,⟨⟨Z371,Z3684,(R Z7719 u52 52),Z371⟩,⟨Z1158,Z4966,Z1158,Z1158⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z7071 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z3996,Z555,Z555⟩,⟨(R Z1253 u120 120),(R (R Z5104 u14 14) u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1974,Z6217,Z1974,Z1974⟩,⟨(R u56 (R Z2863 u52 52) 56),(R Z7242 u52 52),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3326,(R (R Z7428 u52 52) u80 80),(R u1 Z100 1)⟩,⟨Z901,Z4382,Z901,Z901⟩,⟨(R Z1437 u60 60),Z5271,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2225 108),Z6682,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z289,Z3542,Z7576,Z289⟩,⟨Z1036,Z4838,Z1036,Z1036⟩,⟨(R u93 Z1591 93),Z5515,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6857 u52 52),Z2435,Z2435⟩⟩,⟨⟨(R Z400 u80 80),Z3741,Z7761,(R Z400 u80 80)⟩,⟨Z1184,Z4992,Z1184,Z1184⟩,⟨Z1854,Z5935,Z1854,Z1854⟩,⟨(R u124 Z2663 124),Z7109,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z576,Z4084,Z576,Z576⟩,⟨Z1318,(R (R Z5128 u14 14) u78 78),Z1318,Z1318⟩,⟨Z2030,(R Z6330 u80 80),Z2030,Z2030⟩,⟨(R u126 Z2979 126),Z7283,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨Z141,Z3378,(R Z7451 u80 80),Z141⟩,⟨Z934,Z4734,Z934,Z934⟩,⟨(R u124 Z1457 124),Z5335,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6758 u52 52),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z321,Z3585,Z7638,Z321⟩,⟨Z1101,(R (R Z4910 u14 14) u78 78),Z1101,Z1101⟩,⟨(R (R Z1656 u80 80) u128 128),Z5558,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6935 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z475,Z3831,(R Z7833 u52 52),Z475⟩,⟨Z1206,(R (R Z5057 u14 14) u78 78),Z1206,Z1206⟩,⟨(R u109 Z1905 109),Z6030,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2768 126),Z7177,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4139 u14 14) u78 78),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1353,(R (R Z5156 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u56 Z2049 56),Z6394,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3029 124),Z7312,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3034 124),Z7335,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4147 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1358,(R (R Z5172 u14 14) u78 78),Z1358,Z1358⟩,⟨(R (R Z2077 u103 103) u120 120),Z6418,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩⟩,⟨⟨Z162,Z3395,(R (R Z7462 u52 52) u80 80),Z162⟩,⟨Z960,Z4739,Z960,Z960⟩,⟨(R u29 Z1473 29),Z5345,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2290 108),Z6768,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z334,Z3595,(R Z7646 u52 52),Z334⟩,⟨Z1111,(R (R Z4916 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5587,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6947,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3848,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1211 56),(R (R Z5062 u14 14) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨Z2779,Z7183,Z2779,Z2779⟩⟩⟩,⟨⟨⟨Z35,(R u45 (R u29 Z3124 29) 45),Z7372,Z35⟩,⟨(R Z773 u80 80),(R (R Z4187 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨(R u108 Z2165 108),(R Z6510 u52 52),(R u108 Z2165 108),(R u108 Z2165 108)⟩⟩,⟨⟨Z185,Z3467,Z7503,Z185⟩,⟨Z994,(R (R Z4767 u14 14) u78 78),Z994,Z994⟩,⟨(R (R u93 Z1499 93) u125 125),Z5376,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2326 109),(R Z6789 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z360,Z3649,(R Z7691 u52 52),Z360⟩,⟨Z1138,Z4941,Z1138,Z1138⟩,⟨Z1763,Z5654,Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R Z7022 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z536,Z3886,Z536,Z536⟩,⟨Z1233,(R (R Z5087 u14 14) u78 78),Z1233,Z1233⟩,⟨Z1962,(R Z6146 u52 52),Z1962,Z1962⟩,⟨(R Z2839 u103 103),Z7207,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u56 Z3272 56) 64),(R Z7411 u80 80),(R u65 Z67 65)⟩,⟨(R Z803 u14 14),Z4268,(R Z803 u14 14),(R Z803 u14 14)⟩,⟨Z1414,Z5246,Z1414,Z1414⟩,⟨(R Z2211 u44 44),Z6610,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z244,Z3510,Z7541,Z244⟩,⟨Z1025,Z4803,Z1025,Z1025⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6829,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z379,Z3716,Z7736,Z379⟩,⟨Z1170,Z4973,Z1170,Z1170⟩,⟨(R (R Z1839 u44 44) u52 52),Z5719,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u113 Z2602 113),(R Z7080 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z561,Z4024,Z561,Z561⟩,⟨(R u93 Z1281 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1987 39),Z6250,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),Z7253,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R Z7434 u80 80),(R u65 Z115 65)⟩,⟨Z920,Z4511,Z920,Z920⟩,⟨Z1444,Z5306,Z1444,Z1444⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6723,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3564,(R Z7591 u52 52),(R Z297 u78 78)⟩,⟨Z1041,Z4854,Z1041,Z1041⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R u108 Z2472 108),(R Z6870 u52 52),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z405 u80 80),Z3761,(R Z7782 u52 52),(R Z405 u80 80)⟩,⟨Z1195,Z5003,Z1195,Z1195⟩,⟨(R u108 Z1859 108),(R Z5970 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2682 49),Z7124,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4124 u14 14) u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1328,(R (R Z5137 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u39 Z2035 39),Z6350,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u126 Z2990 126),(R Z7297 u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3080 124),Z7344,(R u65 Z22 65)⟩,⟨Z724,(R (R Z4152 u14 14) u78 78),Z724,Z724⟩,⟨Z1368,(R (R Z5182 u14 14) u78 78),Z1368,Z1368⟩,⟨(R Z2082 u120 120),Z6438,(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨Z166,Z3418,(R (R Z7475 u52 52) u80 80),Z166⟩,⟨Z969,(R (R Z4751 u14 14) u78 78),Z969,Z969⟩,⟨(R u29 Z1481 29),Z5352,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2306 45),(R Z6773 u52 52),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3616,(R Z7654 u52 52),(R Z348 u103 103)⟩,⟨Z1119,Z4924,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5598,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6954,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3855,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1215,(R (R Z5067 u14 14) u78 78),Z1215,Z1215⟩,⟨Z1940,(R Z6078 u52 52),Z1940,Z1940⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7191 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7383 u52 52),(R u1 Z39 1)⟩,⟨Z783,Z4207,Z783,Z783⟩,⟨Z1395,Z5217,Z1395,Z1395⟩,⟨(R u108 Z2176 108),Z6534,(R u108 Z2176 108),(R u108 Z2176 108)⟩⟩,⟨⟨Z190,Z3488,Z7513,Z190⟩,⟨Z1001,Z4771,Z1001,Z1001⟩,⟨(R u29 Z1505 29),Z5419,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6798,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z364,Z3672,(R Z7699 u52 52),Z364⟩,⟨Z1144,Z4952,Z1144,Z1144⟩,⟨(R u39 Z1783 39),Z5662,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2554 113),(R Z7038 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z543,(R (R Z3979 u14 14) u78 78),Z543,Z543⟩,⟨Z1241,(R (R Z5091 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1967,(R Z6174 u80 80),Z1967,Z1967⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7221 u52 52),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R (R Z7417 u52 52) u80 80),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4312,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1419,Z5252,Z1419,Z1419⟩,⟨(R u108 Z2217 108),(R Z6654 u52 52),(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨(R Z269 u14 14),Z3531,(R Z7552 u52 52),(R Z269 u14 14)⟩,⟨Z1029,Z4814,Z1029,Z1029⟩,⟨(R u29 Z1568 29),Z5463,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z6835,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z385,Z3722,Z7744,Z385⟩,⟨Z1175,Z4980,Z1175,Z1175⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z7085,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,(R (R Z4050 u14 14) u78 78),Z565,Z565⟩,⟨(R u93 Z1293 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),(R Z6298 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,Z7261,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R Z7439 u80 80),(R u65 Z125 65)⟩,⟨Z926,Z4564,Z926,Z926⟩,⟨(R u124 Z1449 124),Z5320,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6748,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z308,Z3572,Z7608,Z308⟩,⟨(R u93 Z1076 93),Z4888,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u64 Z1625 64),Z5536,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2493 49),(R Z6886 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,Z7787,(R u65 Z440 65)⟩,⟨Z1199,Z5011,Z1199,Z1199⟩,⟨Z1863,Z5986,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z7158 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z593,(R (R Z4130 u14 14) u78 78),Z593,Z593⟩,⟨Z1336,(R (R Z5142 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u39 Z2039 39),Z6366,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3018,(R Z7302 u80 80),Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3087 124),Z7353,(R u65 Z26 65)⟩,⟨Z746,(R (R Z4163 u14 14) u78 78),Z746,Z746⟩,⟨Z1377,Z5196,Z1377,Z1377⟩,⟨(R u109 Z2128 109),Z6454,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z174,Z3432,(R Z7483 u80 80),Z174⟩,⟨Z984,(R (R Z4755 u14 14) u78 78),Z984,Z984⟩,⟨(R u93 Z1486 93),Z5357,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R Z6780 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3633,(R Z7673 u52 52),(R Z352 u103 103)⟩,⟨Z1125,Z4928,Z1125,Z1125⟩,⟨Z1735,Z5607,Z1735,Z1735⟩,⟨Z2522,Z6978,Z2522,Z2522⟩⟩,⟨⟨Z518,Z3866,Z518,Z518⟩,⟨(R u56 Z1219 56),(R (R Z5074 u14 14) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1948,(R Z6110 u80 80),Z1948,Z1948⟩,⟨(R u39 Z2807 39),(R (R Z7196 u52 52) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,(R Z7398 u80 80),(R u1 Z43 1)⟩,⟨Z787,Z4231,Z787,Z787⟩,⟨Z1403,Z5226,Z1403,Z1403⟩,⟨Z2182,Z6550,Z2182,Z2182⟩⟩,⟨⟨(R u1 Z195 1),Z3495,Z7522,(R u1 Z195 1)⟩,⟨Z1016,Z4783,Z1016,Z1016⟩,⟨(R u93 Z1531 93),Z5431,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6812 u52 52),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z368,Z3680,Z7708,Z368⟩,⟨Z1148,Z4960,Z1148,Z1148⟩,⟨(R Z1814 u103 103),Z5687,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R Z7062 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z548,Z3988,Z548,Z548⟩,⟨(R Z1250 u120 120),(R (R Z5097 u14 14) u78 78),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1971,Z6202,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7238,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3321,(R Z7424 u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1427,Z5263,Z1427,Z1427⟩,⟨(R u108 Z2222 108),Z6674,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z277,Z3538,Z7559,Z277⟩,⟨Z1033,Z4819,Z1033,Z1033⟩,⟨(R u93 Z1582 93),Z5493,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6844,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z392,Z3737,(R Z7757 u52 52),Z392⟩,⟨Z1180,Z4986,Z1180,Z1180⟩,⟨Z1851,Z5806,Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z7090,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z570,Z4056,Z570,Z570⟩,⟨Z1309,(R (R Z5122 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u39 Z2001 39),(R Z6314 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2971 u62 62),(R Z7278 u52 52),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3373,(R Z7445 u80 80),(R u65 Z129 65)⟩,⟨Z931,Z4598,Z931,Z931⟩,⟨(R u124 Z1454 124),Z5329,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6754,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨(R u39 Z315 39),Z3578,Z7625,(R u39 Z315 39)⟩,⟨Z1091,(R (R Z4907 u14 14) u78 78),Z1091,Z1091⟩,⟨(R Z1653 u80 80),Z5544,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2505 49),Z6909,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z459,Z3826,(R Z7805 u52 52),Z459⟩,⟨Z1203,Z5041,Z1203,Z1203⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6010,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2734,Z7165,Z2734,Z2734⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4135 u14 14) u78 78),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1347,(R (R Z5150 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2045,Z6385,Z2045,Z2045⟩,⟨Z3025,Z7308,Z3025,Z3025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u124 (R u108 Z3094 108) 124),Z7362,(R u65 Z30 65)⟩,⟨Z767,(R (R Z4170 u14 14) u78 78),Z767,Z767⟩,⟨Z1383,Z5207,Z1383,Z1383⟩,⟨Z2145,Z6474,Z2145,Z2145⟩⟩,⟨⟨Z180,Z3462,Z7493,Z180⟩,⟨Z989,(R (R Z4759 u14 14) u78 78),Z989,Z989⟩,⟨(R u93 Z1491 93),Z5364,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R Z6784 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z356,Z3641,Z7678,Z356⟩,⟨Z1133,Z4937,Z1133,Z1133⟩,⟨Z1759,Z5632,Z1759,Z1759⟩,⟨(R u49 Z2530 49),Z7001,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z528,Z3882,Z528,Z528⟩,⟨Z1228,(R (R Z5079 u14 14) u78 78),Z1228,Z1228⟩,⟨Z1956,Z6126,Z1956,Z1956⟩,⟨(R Z2835 u120 120),Z7202,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3259 u125 125) u128 128),(R Z7403 u80 80),(R u65 Z63 65)⟩,⟨Z797,Z4256,Z797,Z797⟩,⟨Z1409,Z5235,Z1409,Z1409⟩,⟨Z2204,Z6582,Z2204,Z2204⟩⟩,⟨⟨(R u65 Z227 65),Z3501,(R Z7533 u52 52),(R u65 Z227 65)⟩,⟨Z1021,Z4789,Z1021,Z1021⟩,⟨(R u29 Z1554 29),Z5442,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6821,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z372,Z3686,(R Z7721 u52 52),Z372⟩,⟨Z1160,Z4967,Z1160,Z1160⟩,⟨Z1819,Z5710,Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R Z7073 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z4003,Z556,Z556⟩,⟨Z1254,(R (R Z5105 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1975,(R Z6234 u80 80),Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z7244,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,(R Z7429 u80 80),(R u1 Z101 1)⟩,⟨Z904,Z4396,Z904,Z904⟩,⟨(R Z1438 u60 60),Z5279,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2231,Z6683,Z2231,Z2231⟩⟩,⟨⟨Z292,Z3543,Z7580,Z292⟩,⟨Z1037,Z4839,Z1037,Z1037⟩,⟨(R u93 Z1592 93),Z5520,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2444,Z6858,Z2444,Z2444⟩⟩,⟨⟨(R Z401 u80 80),Z3756,(R Z7770 u52 52),(R Z401 u80 80)⟩,⟨Z1190,Z4993,Z1190,Z1190⟩,⟨(R u108 Z1855 108),Z5954,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2669 124),(R Z7112 u52 52),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z577,Z4100,Z577,Z577⟩,⟨Z1321,(R (R Z5129 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u39 Z2031 39),(R Z6334 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7285,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨Z158,Z3382,(R Z7453 u80 80),Z158⟩,⟨Z936,Z4735,Z936,Z936⟩,⟨(R u124 Z1458 124),Z5339,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6759,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z328,Z3589,Z7639,Z328⟩,⟨Z1102,(R (R Z4911 u14 14) u78 78),Z1102,Z1102⟩,⟨(R (R Z1657 u80 80) u128 128),Z5566,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6938 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3841,(R Z7835 u52 52),(R Z480 u14 14)⟩,⟨Z1207,(R (R Z5058 u14 14) u78 78),Z1207,Z1207⟩,⟨(R u109 Z1906 109),(R Z6042 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2769 126),Z7178,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4140 u14 14) u78 78),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1354,(R (R Z5158 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u56 Z2050 56),Z6402,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3030 124),Z7320,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34937 ok34937)
