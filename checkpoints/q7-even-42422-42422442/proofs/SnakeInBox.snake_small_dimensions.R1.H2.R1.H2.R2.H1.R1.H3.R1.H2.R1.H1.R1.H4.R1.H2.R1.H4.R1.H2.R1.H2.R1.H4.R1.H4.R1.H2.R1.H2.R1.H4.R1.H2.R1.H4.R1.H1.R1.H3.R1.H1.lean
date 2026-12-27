import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s31760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 846771849111306380) (lf 112160655638556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040681671) (lf 137998104625160) (lf 16040681671) (lf 16040681671)) (node (lf 9298226494919463764140) (lf 140753326931976) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 900814488306475052) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 116558836432926) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 1062934733740933134) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260759) (lf 8707908129171172032550) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 46732801187861) (lf 1144000076923781148) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 7896071249239915102252) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 891803996086911014) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 1144030863249358932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 105565330604086) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 130852286480472) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 1335431) (lf 95668451541038) (lf 1335431) (lf 1335431)) (node (lf 855780147877691534) (lf 7527028273677414498334) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 184724396580940) (lf 10402594824) (lf 184724396580940) (lf 184724396580940)) (node (lf 17114718443) (lf 1153012773601722382) (lf 17114718443) (lf 17114718443))) (node (node (lf 95117487743109) (lf 954862087988478004) (lf 95117487743109) (lf 95117487743109)) (node (lf 94905178124558540946620442) (lf 8264916056523206393896) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 16845045780) (lf 778333) (lf 778333)) (node (lf 1144050110474928310) (lf 1098986069003272260) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1269899) (lf 819747500822282280) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 140754334040102) (lf 17248821457) (lf 17248821457)) (lf 3211535)) (node (node (lf 6715398561535624495238) (lf 8264852999531353325596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 9371846814931498893376) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1099008061853302892) (lf 16040911015) (lf 16040911015)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 878297595318222876) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 7379481342685233922078) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432081) (lf 85221546557452) (lf 14027432081) (lf 14027432081)) (node (lf 17248886993) (lf 17180590102) (lf 17248886993) (lf 17248886993))) (node (node (lf 25840603750407) (lf 918844288233209928) (lf 25840603750407) (lf 25840603750407)) (node (lf 9224227824150015983770) (lf 8265006128515753967656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 138002668584982) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 1062963868517204048) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286289) (lf 11543904300) (lf 1286289) (lf 1286289)) (node (lf 97926681115943859833552900) (lf 7822320302841473335342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 140754334285892) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 11342766245) (lf 9297933718055750565916) (lf 11342766245) (lf 11342766245)) (node (lf 1925323) (lf 9371954901322555981888) (lf 1925323) (lf 1925323)) (node (lf 15638012073) (lf 1062939679260966920) (lf 15638012073) (lf 15638012073)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 819747502097350696) (lf 4765048839) (lf 4765048839)) (node (lf 134702322573477) (lf 8264961087021922041886) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1071941932861472780) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 9002947946860493013028) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222791) (lf 1144030862041055299) (lf 11745222791) (lf 11745222791)) (node (lf 12685058205) (lf 138549740404776) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1130517866685792292) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002305) (lf 8781713156148537688168) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 29140078370853) (lf 900819990696493110) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504451858498) (lf 7822284277342989189172) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 114359611883600) (lf 7315693637) (lf 7315693637)) (lf 3457325)) (node (node (lf 8633859947400709554314) (lf 100066027552796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 138552156323916) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845393964) (lf 1044943972181000200) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3162479)))) (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 116558702215196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 16844488712) (lf 14966907023) (lf 14966907023)) (node (lf 1648378493627318318) (lf 738667310608580620) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7453250302387237781643) (lf 1135001672419213347) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405033) (lf 9298122870339612098590) (lf 12282405033) (lf 12282405033)) (node (lf 135804653068487) (lf 1098963530759962638) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 1153052357631524902) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47830836371475) (lf 810734804009386014) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 91269867700262) (lf 2089183) (lf 2089183)) (lf 3547567)) (node (node (lf 30239724216359) (lf 17046831230) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 17180876888) (lf 7047274535) (lf 7047274535)) (lf 3178821))) (node (node (node (lf 1597579) (lf 109960827043875) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 9297915704756752678942) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206733) (lf 129752774836232) (lf 15101206733) (lf 15101206733)) (node (lf 140203773452463) (lf 8707908115977032499214) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 918839882200670272) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548443) (lf 7379481348182792060968) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 138004547862548) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 1153051260133146692) (lf 2089211) (lf 2089211))) (node (node (lf 85837127663780156267462668) (lf 954855489643642920) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1130517868833275972) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 8486322024707295297670) (lf 6641584557038233780252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 9371864829330008408128) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 140753327317100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 1144003926019784732) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 9297942726354516951070) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571)) (node (lf 140753462198480) (lf 747687704002871332) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96216999387275) (lf 13423108168) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362575901) (lf 7822320299542938452008) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 129752774836246) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 8707908152260916215888) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1843345) (lf 900815592649981998) (lf 1843345) (lf 1843345)) (node (lf 125908377215173) (lf 7822338317239982850094) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 138001997561926) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 127554691580068) (lf 8264925057125391384604) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162635) (lf 112163608428616) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 1044926379994693640) (lf 16040960235) (lf 16040960235)) (lf 3228003))) (node (node (node (lf 108862792384647) (lf 918841537642201128) (lf 108862792384647) (lf 108862792384647)) (node (lf 1098981675319574692) (lf 7379562407478526738462) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269653364932) (lf 85221680791566) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706483601589) (lf 1062939679261392932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697059469) (lf 1135030262339436640) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091037) (lf 7379481350381815316524) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 1130531060825522212) (lf 14832738461) (lf 14832738461)) (node (lf 17249050817) (lf 9076870070726705397868) (lf 17249050817) (lf 17249050817))) (node (node (lf 88255274414894044026257412) (lf 900825488254632000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430052551) (lf 9371810779537410097204) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 1062963871671484496) (lf 6778560549) (lf 6778560549)) (lf 3244337)) (node (node (lf 59926403964941) (lf 8265006121918684200988) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 9371954912317672259668) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 1044949469739221000) (lf 139104127639757) (lf 139104127639757)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154436111) (lf 9371909845535072895004) (lf 3154436111) (lf 3154436111)) (node (lf 999913480043151502) (lf 91269867290632) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958123) (lf 8707800028486463782924) (lf 1958123) (lf 1958123))) (node (node (lf 24740957888517) (lf 918829992434565166) (lf 24740957888517) (lf 24740957888517)) (node (lf 12953493673) (lf 139648580960286) (lf 12953493673) (lf 12953493673)) (node (lf 135254360342726) (lf 90170355646484) (lf 135254360342726) (lf 135254360342726)) (node (lf 140204310323415) (lf 1153030369411907652) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256777031044682629126) (lf 918821195066474526) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325167) (lf 9371846803936382615596) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 1062940781927301158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 88859811084653856798556166) (lf 6420178592157042720796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 9298113876334496874550) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 1071984265065775208) (lf 7986798663) (lf 7986798663)) (lf 3293509))) (node (node (node (lf 872488965) (lf 1335440) (lf 872488965) (lf 872488965)) (node (lf 4362461225) (lf 7084324430306089467934) (lf 4362461225) (lf 4362461225)) (node (lf 1712329) (lf 134150821412872) (lf 1712329) (lf 1712329)) (node (lf 17248936173) (lf 114355115524116) (lf 17248936173) (lf 17248936173))) (node (node (lf 6346382602072256233604) (lf 1008911876090232867) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1564827) (lf 95668786282536) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 17181138964) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675216444) (lf 1153035867104346182) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399830) (lf 1144006673993547816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 7527136368864564609070) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 1130531062973005892) (lf 843843) (lf 843843)) (lf 3326231)) (node (node (lf 57727112241189) (lf 9371702679952213475356) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747652) (lf 9298113881832055013440) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282128667113555558440) (lf 1130538762373087342) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342681))) (node (node (node (lf 1543577607) (lf 864780749256523806) (lf 1543577607) (lf 1543577607)) (node (lf 1482805) (lf 7527082316872943042590) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1130512367516958732) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 1153012775078117412) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 1008918477656555596) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107765) (lf 7822338313941447966760) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 747687708499165220) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953183) (lf 1062977062656868440) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 319523) (lf 11678122030) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 116559910174766) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1130533262130511942) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 7181017131) (lf 7527082315773431414812) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162629) (lf 9298167929425630068808) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 936856480001851400) (lf 16040943787) (lf 16040943787)) (lf 3178857))) (node (node (node (lf 9740205152082650513412) (lf 1134999476013858856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437260579116744491030) (lf 105563719991326) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269653364932) (lf 882790748645785614) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 1153049058962374692) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1204243) (lf 1144052852273938499) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 95669054717996) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 99517145063557) (lf 1135012668878323776) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 116560312827956) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 1130537660848177232) (lf 15638241445) (lf 15638241445)) (lf 3424565)) (node (node (lf 59926403915789) (lf 7527172387765978988572) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 123159664394326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 127550328864776) (lf 15906676909) (lf 15906676909)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 92368640958504) (lf 1335429) (lf 1335429)) (node (lf 91277957943849737030778894) (lf 9372080982320913285148) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978770662473870) (lf 108862053597192) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 9003056020057410568204) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787531) (lf 11678277678) (lf 112709673787531) (lf 112709673787531)) (node (lf 105565331554472) (lf 7084324435803647606824) (lf 105565331554472) (lf 105565331554472)) (node (lf 53332287348809) (lf 107762541953044) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 9002947964452679057476) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 253979) (lf 1144001176435408926) (lf 253979) (lf 253979)) (node (lf 175926223028284) (lf 116559775957036) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 1130537658029604902) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178765)) (node (node (lf 127005338443943) (lf 7379409283991684235292) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 9372080996614564446262) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 1108013062084804712) (lf 15638257863) (lf 15638257863)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 139648916652158) (lf 1409392645) (lf 1409392645)) (node (lf 167130062749736) (lf 7895981169550786134046) (lf 167130062749736) (lf 167130062749736)) (node (lf 1712273) (lf 17181138952) (lf 1712273) (lf 1712273)) (node (lf 17248936145) (lf 1108015258624950292) (lf 17248936145) (lf 17248936145))) (node (node (lf 7527046286980775231620) (lf 1135012670153392192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056371) (lf 98967321215016) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 107762541953046) (lf 1728715) (lf 1728715)) (node (lf 141304224719069) (lf 1153049061244076102) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302685) (lf 900814493138354220) (lf 1302685) (lf 1302685)) (node (lf 97926681115943860034904130) (lf 105564793733166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 1130534361507938372) (lf 1892581) (lf 1892581)) (lf 3473693)) (node (node (lf 2751766537) (lf 7527046286976412385308) (lf 2751766537) (lf 2751766537)) (node (lf 12175328511995280900106) (lf 9298122889031309770816) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638257865) (lf 1062926485121237000) (lf 15638257865) (lf 15638257865)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 1134996726899245086) (lf 2617368583) (lf 2617368583)) (node (lf 11363716799950764785700) (lf 9297969747952281223198) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1744981) (lf 1044920335097200652) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 936838888352776228) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671480971) (lf 1144026463994478659) (lf 10671480971) (lf 10671480971)) (node (lf 12953559221) (lf 7896161319033439420456) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 891802896575283236) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 1108015258624950360) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368227) (lf 12080775220) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 138550143057966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1130538759688732742) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 15772000427) (lf 7084369465202851627036) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 116561923440716) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429645) (lf 1098986069003108360) (lf 68726792429645) (lf 68726792429645)) (lf 3342697))) (node (node (node (lf 1006739467) (lf 878297596391964716) (lf 1006739467) (lf 1006739467)) (node (lf 16577388723) (lf 9371846796239801221150) (lf 16577388723) (lf 16577388723)) (node (lf 48934106488855) (lf 1130517865209397262) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 1044926379995103270) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004465171) (lf 819740903752515612) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228309023) (lf 7084369473998944649260) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 140748495478820) (lf 6376054815) (lf 6376054815)) (lf 3260675)) (node (node (lf 125905692565637) (lf 13691387980) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 7379562420672666271798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 127553751547992) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 130303739125901) (lf 9298059818845317169180) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027415695) (lf 9372081019704308629600) (lf 14027415695) (lf 14027415695)) (node (lf 139104127590605) (lf 17180590088) (lf 139104127590605) (lf 139104127590605)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 1062952877763674276) (lf 9298077833243826683932) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13624729743) (lf 85221680726024) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 140746883760140) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 900827139401121836) (lf 11476770955) (lf 11476770955)) (node (lf 135802505322663) (lf 9298113863140357341214) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1130533258372415502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 65428660084791) (lf 9003056034351061729318) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10182836931262867980292) (lf 756691608480841758) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953575599) (lf 105564659515436) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1130512369261789222) (lf 1827031) (lf 1827031)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 14362476630) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 9298023804341949300790) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 138004682096728) (lf 7449944167) (lf 7449944167)) (lf 3506497))) (node (node (node (lf 1597575) (lf 100065222246435) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260774) (lf 7822176178857304195102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 184724396580936) (lf 16845045768) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773485231) (lf 8781587005880947834894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112709673787525) (lf 1135006070465912884) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564861) (lf 9371720700947792756776) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 127553751547924) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 140750642413636) (lf 1024123) (lf 1024123))) (node (node (lf 1286173) (lf 864783497096069160) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 138550008840236) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 891820488761327684) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244303)) (node (node (lf 8486322024707362447522) (lf 86871887822876) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745161) (lf 7822338327135587500096) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959)) (lf 3244363))) (node (node (node (lf 4630814725) (lf 864780749122306076) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 7822203200455068467230) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 137998104690700) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362330144976) (lf 1062977062656868374) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 9961448981879698046982) (lf 954873085252239432) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548349) (lf 105564391079976) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 16845045782) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 1098992666073038928) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1581213) (lf 1135001673762045996) (lf 1581213) (lf 1581213)) (node (lf 117111747322053) (lf 7896107279136445759534) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 936857584546742342) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 128104447402149) (lf 9371720694350722990108) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663115) (lf 138551351017536) (lf 1663115) (lf 1663115)) (node (lf 1049465172316979368) (lf 1107975676205760520) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 864783498371137576) (lf 11208351879) (lf 11208351879)) (node (lf 12685058213) (lf 100066161770526) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632900) (lf 1130534357749841932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724904574675183108148) (lf 9076734923155465437220) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11745353871) (lf 14362001475) (lf 11745353871) (lf 11745353871)) (node (lf 16980091061) (lf 139649252048936) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 90170356072484) (lf 16980353237) (lf 16980353237)) (node (lf 17249067233) (lf 9003074085033454960744) (lf 17249067233) (lf 17249067233))) (node (node (lf 88253503491431971867082756) (lf 12214992950) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027664485213765386246) (lf 7896071253637961613364) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 138002668650576) (lf 7315693605) (lf 7315693605)) (lf 3457327)) (node (node (lf 1417261) (lf 9297978754052024352796) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 139651667968076) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484331) (lf 1062958370958917640) (lf 16980484331) (lf 16980484331)) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 1062952877763625100) (lf 9298113862040845713436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040648847) (lf 10402054152) (lf 16040648847) (lf 16040648847)) (node (lf 1648386740300103726) (lf 9002749775282748817420) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1155085) (lf 1144008874291871788) (lf 1155085) (lf 1155085)) (node (lf 1499317) (lf 9371909846634584522782) (lf 1499317) (lf 1499317)) (node (lf 1108007568553951430) (lf 1107970730014720014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 7674737355146901635140) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832446984211) (lf 819742003264143390) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819292319) (lf 7822320301741961707564) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 137999850078246) (lf 1826975) (lf 1826975)) (lf 3383707)) (node (node (lf 25841275035655) (lf 1144052853481914492) (lf 25841275035655) (lf 25841275035655)) (node (lf 57730333745223) (lf 8265060179407863906358) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 17181925464) (lf 7986864231) (lf 7986864231)) (lf 3195205))) (node (node (node (lf 1335443) (lf 112161125957708) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 9371702681051725103134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712333) (lf 138004547862536) (lf 1712333) (lf 1712333)) (node (lf 16040911023) (lf 9076861011850404134926) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 954868679756505152) (lf 112710479093893) (lf 112710479093893)) (node (lf 2056381) (lf 7527055300772736909352) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 130852286480404) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 936857580050448454) (lf 2056435) (lf 2056435))) (node (node (lf 14832345229) (lf 963862688898400296) (lf 14832345229) (lf 14832345229)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 107762542116932) (lf 827459) (lf 827459)) (lf 3162391)) (node (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 7896161332227578953792) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 140754334613612) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 107763146522757) (lf 756694358199435294) (lf 107763146522757) (lf 107763146522757)) (node (lf 16308953267) (lf 9371729702649489375262) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 1130494775330652172) (lf 14430150867) (lf 14430150867)) (node (lf 140753462165712) (lf 8707610890496253411364) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9731956875) (lf 13422362691) (lf 9731956875) (lf 9731956875)) (node (lf 8389140541) (lf 7896107275837910876200) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 138004547862550) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 9003074071839315427408) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1843393) (lf 918829991159496750) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 8265060175009817395246) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1044943975603830854) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 116561655005256) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 1062940778772611080) (lf 15906726091) (lf 15906726091)) (lf 3260771))) (node (node (node (lf 1188972292462395396) (lf 954870334661230632) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1499191) (lf 7527136360068471586846) (lf 1499191) (lf 1499191)) (node (lf 120960574963908) (lf 738675560569667598) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104664461525) (lf 1098968476817227812) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026940559) (lf 16912449603) (lf 14026940559) (lf 14026940559)) (node (lf 9298023808193998979228) (lf 7527055302971760164908) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353181) (lf 1062939682415673380) (lf 16980353181) (lf 16980353181)) (node (lf 17248821441) (lf 9076897092324469669996) (lf 17248821441) (lf 17248821441))) (node (node (lf 99517413531813) (lf 954868683783176256) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 7527172400960118521908) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 1130533262801600592) (lf 15906709733) (lf 15906709733)) (lf 3309873)) (node (node (lf 3020201997) (lf 105563585773596) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898132676) (lf 138552693194836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 1062963868517138440) (lf 130307900154029) (lf 130307900154029)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 89620802043934) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 1071971074081079438) (lf 137999849668616) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040943791) (lf 1062926485121859596) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217805837) (lf 918841538044854318) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581237) (lf 9372080983420424912926) (lf 1581237) (lf 1581237)) (node (lf 135254830145734) (lf 137999715434516) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204310323383) (lf 936856480538820676) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777044238822162438) (lf 954849992085504030) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325151) (lf 7822338316140471222316) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 1130533259983028262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260681)) (node (node (lf 88859811120682653817520134) (lf 6641539521041959993372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 117659958689846) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1130534363923857512) (lf 6912794663) (lf 6912794663)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 1179715) (lf 1409359877) (lf 1409359877)) (node (lf 4362444841) (lf 7379472335485979164702) (lf 4362444841) (lf 4362444841)) (node (lf 14027399313) (lf 138005084798984) (lf 14027399313) (lf 14027399313)) (node (lf 16040960209) (lf 129749620555796) (lf 16040960209) (lf 16040960209))) (node (node (lf 7526974222789667537028) (lf 12886237248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2056383) (lf 9297942731852075089960) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 17181925396) (lf 1827019) (lf 1827019)) (node (lf 14020088513050138345532) (lf 1044943972181147718) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399822) (lf 783720902826508332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 7822284274044454305838) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 1062957274601717828) (lf 843811) (lf 843811)) (lf 3375389)) (node (node (lf 2751782921) (lf 6641602571436743295004) (lf 2751782921) (lf 2751782921)) (node (lf 127556839325892) (lf 9371900858127027437632) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282128667113555558440) (lf 140754334629998) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 864777994370547742) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 7822230222052832739358) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 936833944040112140) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 7674728330355460833316) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671497359) (lf 1008918479804039244) (lf 10671497359) (lf 10671497359)) (node (lf 4094009373) (lf 8265060171711282511912) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1130494776941264932) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953151) (lf 140753058463832) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 352291) (lf 1135002773273673774) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 8265105211006091182126) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 1071965573368102982) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 7181033515) (lf 7822230220953321111580) (lf 7181033515) (lf 7181033515)) (node (lf 44535388872717) (lf 138551887888456) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 107758045659144) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625))) (node (node (node (lf 1188989886728839174) (lf 1144006675268616232) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11437512784544503578662) (lf 9298023791147809767454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134155184283844) (lf 1130511268139532302) (lf 134155184283844) (lf 134155184283844)) (node (lf 1135041812513980628) (lf 9076861023945032040484) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 711654512695427100) (lf 1543675923) (lf 1543675923)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1130537657895387172) (lf 8523620447) (lf 8523620447)) (lf 3195139)) (node (node (lf 125905424130181) (lf 1144019868133081152) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503909063) (lf 123157382692916) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 1130538760359821392) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 90673421238057828838834188) (lf 7822320292945868685340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 139652339056726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 129749620555784) (lf 16980484301) (lf 16980484301)) (lf 3277175)))) (node (node (node (node (lf 1597573) (lf 107213659177000) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 6346436652957855711262) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 138001997414408) (lf 1712209) (lf 1712209)) (node (lf 2089199) (lf 9076861010750892507148) (lf 2089199) (lf 2089199))) (node (node (lf 95118293049483) (lf 1135002774548742190) (lf 95118293049483) (lf 95118293049483)) (node (lf 516157) (lf 7379472340983537303592) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 138001863180308) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365750) (lf 1153035866970128452) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1286299) (lf 774711504548495400) (lf 1286299) (lf 1286299)) (node (lf 1581247) (lf 117659287601196) (lf 1581247) (lf 1581247)) (node (lf 1585320401323098192) (lf 1107976778201088038) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195149)) (node (node (lf 100616656707719) (lf 7526983236581629083676) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 7822320312737077985344) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 140754334580840) (lf 15638257831) (lf 15638257831)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 734173611149213724) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 17181925384) (lf 14027432137) (lf 14027432137)) (node (lf 17248919785) (lf 936838887815544854) (lf 17248919785) (lf 17248919785))) (node (node (lf 7527046286980976582788) (lf 1135012667535679552) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1400987) (lf 7084369471799921393704) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 138001863180310) (lf 2056403) (lf 2056403)) (node (lf 141304224653533) (lf 9076861042636729712710) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302673) (lf 918828891647868972) (lf 1302673) (lf 1302673)) (node (lf 97926090784102505085681668) (lf 9298023799943902789678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 1130537660042870852) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 7046766629) (lf 7822194192156302082076) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 9371909865326282195008) (lf 1679563) (lf 1679563)) (node (lf 15638257833) (lf 1098955282677071880) (lf 15638257833) (lf 15638257833)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 1144003926154002462) (lf 4764852231) (lf 4764852231)) (node (lf 11363716799950764785684) (lf 9371756724247253647390) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327403610181) (lf 1130531059214909452) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 8560226089090658467876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 963886881576763476) (lf 11745222795) (lf 11745222795)) (node (lf 12953559213) (lf 116559507521576) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 140753326932056) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1400995) (lf 1135006071808557108) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 139649654702126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 140750777180230) (lf 7047258181) (lf 7047258181)) (lf 3260711)) (node (node (lf 11745452171) (lf 7527091322972686172188) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 9298113888429124780108) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 140750642249736) (lf 68726792429613) (lf 68726792429613)) (lf 3195245))) (node (node (node (lf 5033271307) (lf 810742501865848876) (lf 5033271307) (lf 5033271307)) (node (lf 12819292327) (lf 7822338308443889827870) (lf 12819292327) (lf 12819292327)) (node (lf 65426915254295) (lf 85221681332238) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 1062940778773020710) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46731190509587) (lf 864776900026302492) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341879) (lf 8264961094718503436332) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 140754334023716) (lf 8523603999) (lf 8523603999)) (lf 3285391)) (node (node (lf 125906229436549) (lf 1135019265948090444) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 138004279394392) (lf 16443547813) (lf 16443547813)) (lf 3522875)) (node (node (lf 130304812884133) (lf 9371846795140289593372) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730823) (lf 139654889193596) (lf 16040730823) (lf 16040730823)) (node (lf 139104127590573) (lf 1062977062656868360) (lf 139104127590573) (lf 139104127590573)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 9371864809538799108124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040681615) (lf 137998238859272) (lf 16040681615) (lf 16040681615)) (node (lf 69826438324271) (lf 7305649320498383061004) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476787339) (lf 918828892922937388) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161190) (lf 9371900839435329765406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038389123694614) (lf 1071941932995690510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975162455) (lf 1153049059096592422) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10182981059645083369476) (lf 774706006990356510) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953575583) (lf 9298023798844391161900) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 936839992360697894) (lf 17114587351) (lf 17114587351)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 15033565280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 9371810780636921724982) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 138005084799064) (lf 7986815079) (lf 7986815079)) (lf 3522881))) (node (node (node (lf 1204363) (lf 105564056191040) (lf 1204363) (lf 1204363)) (node (lf 1071952929991475342) (lf 7895963155152276619294) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256791060552) (lf 127553751547912) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040943791) (lf 1062927584633487374) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293082253) (lf 864791188308672547) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548467) (lf 6715398561528040243240) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 138004279394324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 8707908145663846449220) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606868) (lf 900812294115098664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 139649520484396) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877)) (lf 3326223)) (node (node (lf 8486285992611741450374) (lf 9371657643955939688476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614661) (lf 112163071557696) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1108015261108060268) (lf 16577781927) (lf 16577781927)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 8264925058224903012382) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 738675560435449868) (lf 14027399313) (lf 14027399313)) (node (lf 140753462198504) (lf 1108015258624950294) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1215997189164187654) (lf 963880282359513160) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362575925) (lf 9371810772940340330536) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 127553751547926) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1107999865461997648) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843357) (lf 819750799357165614) (lf 1843357) (lf 1843357)) (node (lf 125907840344261) (lf 109962840309806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1130517868967493702) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 15637749927) (lf 7379481341585722294300) (lf 15637749927) (lf 15637749927)) (node (lf 15772246155) (lf 139650862661696) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 140748494503944) (lf 7449976939) (lf 7449976939)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 878307491728326696) (lf 13355835527) (lf 13355835527)) (node (lf 16443220149) (lf 9297978755151535980574) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319301) (lf 1130537656284774412) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1153035864822644772) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6420178585566483398790) (lf 15033720928) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 137999715860516) (lf 14832803997) (lf 14832803997)) (node (lf 17249067201) (lf 9076861061328427384936) (lf 17249067201) (lf 17249067201))) (node (node (lf 88255274378863047984037892) (lf 1135007171320184886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736542807803314182) (lf 105565196386356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1044949473161969744) (lf 7852564549) (lf 7852564549)) (lf 3178801)) (node (node (lf 3020251173) (lf 9371765730346996776988) (lf 3020251173) (lf 3020251173)) (node (lf 130306960629957) (lf 117661971955796) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 140750776483848) (lf 15906726093) (lf 15906726093)) (lf 3244399)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 90170355646472) (lf 16040845455) (lf 16040845455)) (node (lf 1648386740300070958) (lf 1153011673955860492) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 24740957888523) (lf 900815593925050414) (lf 24740957888523) (lf 24740957888523)) (node (lf 1581239) (lf 123155906297886) (lf 1581239) (lf 1581239)) (node (lf 122060220809414) (lf 140747891392526) (lf 122060220809414) (lf 122060220809414)) (node (lf 140204310421687) (lf 891820484265033796) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836371463) (lf 864777999537930270) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325175) (lf 7896107278036934131756) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1044926383417786406) (lf 17114587295) (lf 17114587295)) (lf 3178761)) (node (node (lf 88858040197222780681601030) (lf 6198817663272125448220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 112162400469046) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 1062977065811017832) (lf 7449927751) (lf 7449927751)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 112159850332227) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485289) (lf 6420241643651337650206) (lf 3154485289) (lf 3154485289)) (node (lf 14027432081) (lf 130852286480392) (lf 14027432081) (lf 14027432081)) (node (lf 17114718383) (lf 1153052356020912142) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835717) (lf 963875879145439267) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564851) (lf 7895990182247599030312) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 138004682096660) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 8560226107782356140102) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 11275468840) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 138001863344196) (lf 827427) (lf 827427)) (lf 3227927)) (node (node (lf 2751782949) (lf 7895963154052764991516) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249747652) (lf 8265096213702441074752) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 1130537662861443182) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424599))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 1105927) (lf 1105927)) (node (lf 16308920467) (lf 7084360459103108497438) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 882790748511567884) (lf 16309199059) (lf 16309199059)) (node (lf 140753327947984) (lf 9002758795676143108132) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 96216999387271) (lf 13423370312) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094074925) (lf 109962437656616) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 130852286480406) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 9076861048134287851600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1008911880251736208) (lf 954858788178526254) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125907571875973) (lf 112161863598126) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 1130531063107223622) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 3154485291) (lf 7084360458003596869660) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 117661166649416) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 140748628738056) (lf 15906726059) (lf 15906726059)) (lf 3309923))) (node (node (node (lf 1188989884648439812) (lf 963862690173468712) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424633258007) (lf 7896071241543333707806) (lf 65424633258007) (lf 65424633258007)) (node (lf 134155184283858) (lf 747682759824424974) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664461493) (lf 8707908128071660404772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026940557) (lf 17046683715) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 1130533259848810532) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1157564759124213952) (lf 1153056760375722092) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 95119098552453) (lf 963875883037933632) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 109963242962996) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1071971070926241872) (lf 16443580645) (lf 16443580645)) (lf 3277107)) (node (node (lf 7315234853) (lf 9298023790048298139676) (lf 7315234853) (lf 7315234853)) (node (lf 8117504253868195217548) (lf 139652204838996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484325) (lf 1098992666072973320) (lf 16980484325) (lf 16980484325)) (lf 3195253)))) (node (node (node (node (lf 1138821) (lf 92368640737315) (lf 1138821) (lf 1138821)) (node (lf 7449468943) (lf 138548935098396) (lf 7449468943) (lf 7449468943)) (node (lf 1071978771065159822) (lf 107762541953032) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 1098955282677694476) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270128132100) (lf 954858784151855150) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482921) (lf 6420241649148895789096) (lf 1482921) (lf 1482921)) (node (lf 1108007568553951430) (lf 91269867290644) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310192311) (lf 8560226106682844512324) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 10604380190) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 7896125292435443646508) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457348696) (lf 1071947981182058534) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293449)) (node (node (lf 100617059377319) (lf 6715326497336932417564) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1099005862830047336) (lf 16040927463) (lf 16040927463)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 1597584) (lf 2483101701) (lf 2483101701)) (node (lf 167128854790184) (lf 7527046288075924013086) (lf 167128854790184) (lf 167128854790184)) (node (lf 1843409) (lf 135250333057032) (lf 1843409) (lf 1843409)) (node (lf 17248936169) (lf 17180590100) (lf 17248936169) (lf 17248936169))) (node (node (lf 7527046280383705464964) (lf 12885450816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466539) (lf 9371729708147047514152) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 90170355646486) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 1062958370959065158) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12819095695) (lf 819749699845537836) (lf 12819095695) (lf 12819095695)) (node (lf 55531042086981) (lf 7896071250339426730030) (lf 55531042086981) (lf 55531042086981)) (node (lf 942187) (lf 1130533261996294212) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 7046766631) (lf 6715389547731715719196) (lf 7046766631) (lf 7046766631)) (node (lf 127557309112518) (lf 8265105220901695832128) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621353597059530792) (lf 140754334679156) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 10940039198) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 7896017198347805163550) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 1130517865075179532) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 7674737337554715590692) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 1135019267223158860) (lf 11745239183) (lf 11745239183)) (node (lf 8389107757) (lf 112161460944936) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 882795697320525860) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 1071986461069115480) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 417827) (lf 1144009972528431150) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 117659421818926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 11745468587) (lf 7896017197248293535772) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 139651399532616) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1044942872669356040) (lf 1941613) (lf 1941613)) (lf 3228009))) (node (node (node (lf 1188989886728839172) (lf 1144021519011135528) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11437512784544503578646) (lf 9371810767442782191646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 891797947900542990) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 936839987864404006) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 756690508969213980) (lf 3422724115) (lf 3422724115)) (node (lf 8523358271) (lf 7527082324569524437036) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1107975678689460260) (lf 6510338079) (lf 6510338079)) (lf 3219847)) (node (node (lf 99517413499013) (lf 13422952520) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 139650057355316) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 140751448268880) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 95119232770189) (lf 8265042150715703230492) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 138553498501216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484269) (lf 130849266401288) (lf 16980484269) (lf 16980484269)) (lf 3342711)))) (node (node (node (node (lf 1138823) (lf 94568939913260) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 6420223629252828135454) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 114359611817992) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 7674584203072756809742) (lf 17114718383) (lf 17114718383))) (node (node (lf 112710479093899) (lf 1144009973803499566) (lf 112710479093899) (lf 112710479093899)) (node (lf 499763) (lf 7527046293573482151976) (lf 499763) (lf 499763)) (node (lf 1549287205854937160) (lf 138001997414420) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1144050111280234678) (lf 1044942872669519940) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1302683) (lf 783718703803252776) (lf 1302683) (lf 1302683)) (node (lf 17248559295) (lf 9298122878036193493036) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 1130538757541249062) (lf 17248821471) (lf 17248821471)) (lf 3244301)) (node (node (lf 100617059360903) (lf 7822131141761518780444) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 109964048269376) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1071986464089030764) (lf 16577847527) (lf 16577847527)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 756694358065217564) (lf 4630618117) (lf 4630618117)) (node (lf 3557187603) (lf 6715398556030482104350) (lf 3557187603) (lf 3557187603)) (node (lf 114912724066449) (lf 698136016963354636) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906709713) (lf 114355115524118) (lf 15906709713) (lf 15906709713))) (node (node (lf 1171471) (lf 1144019869408149568) (lf 1171471) (lf 1171471)) (node (lf 2056363) (lf 8264961092519480180776) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 138001997414422) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 1153051260267364422) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1581215) (lf 954857688666898476) (lf 1581215) (lf 1581215)) (node (lf 97926681079912863791333380) (lf 9371810776238875213870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1130538759554515012) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 57727112224777) (lf 7895981168451274506268) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 123158187999296) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 936838887815544840) (lf 15638241481) (lf 15638241481)) (lf 3408225))) (node (node (node (lf 2617434119) (lf 774711505823563816) (lf 2617434119) (lf 2617434119)) (node (lf 12148170917) (lf 7084369466302363254814) (lf 12148170917) (lf 12148170917)) (node (lf 48933972254741) (lf 1062934733606715404) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 8707800041680603316260) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 14228414548) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980123837) (lf 117659019165736) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 936838892849070116) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 140753863868504) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466531) (lf 1144013271063314484) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 7379562419573154644020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 140750776918086) (lf 7047258149) (lf 7047258149)) (lf 3309863)) (node (node (lf 15772016811) (lf 7822239228152575868956) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 117661435084876) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 936857579513495560) (lf 68726792233005) (lf 68726792233005)) (lf 3244397))) (node (node (node (lf 2885804043) (lf 864785697394393132) (lf 2885804043) (lf 2885804043)) (node (lf 16577454263) (lf 112160789856286) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003799) (lf 1044920335231418382) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041811574325428) (lf 1071947978161979430) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29139004465157) (lf 10470162460) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228243487) (lf 100067101294636) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 882796796832153638) (lf 15101321431) (lf 15101321431)) (lf 3293443)) (node (node (lf 6641602578041397330052) (lf 14228258900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 7822284278442500816950) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 129752774836312) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 130303739076749) (lf 7822338307344378200092) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 129752774959212) (lf 14027382927) (lf 14027382927)) (node (lf 130307497500845) (lf 140753058463752) (lf 130307497500845) (lf 130307497500845)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 1062952877763674252) (lf 7896161312436369653788) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040845511) (lf 10402037768) (lf 16040845511) (lf 16040845511)) (node (lf 69826438291503) (lf 7674584201973245181964) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624270987) (lf 918841537910636588) (lf 13624270987) (lf 13624270987)) (node (lf 12953510069) (lf 117658348077086) (lf 12953510069) (lf 12953510069)) (node (lf 135804116164807) (lf 1130534357884059662) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 9076861025044543668262) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650327059) (lf 783713206245113886) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114341567) (lf 9371810775139363586092) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1130517866820010022) (lf 14967038111) (lf 14967038111)) (lf 3514795)) (node (node (lf 1368103) (lf 16912613500) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 138005219033176) (lf 7047274567) (lf 7047274567)) (lf 3547567))) (node (node (node (lf 1335435) (lf 105562780491840) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260750) (lf 92369580261406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432137) (lf 138004279394312) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 1098956382189322254) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 12214362166) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548459) (lf 7084333443002902364200) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 129752774836244) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 9076861041537218084932) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606860) (lf 918826692624613416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 876645) (lf 936856485035114564) (lf 876645) (lf 876645)) (lf 3178773)) (node (node (lf 8486322021408760414342) (lf 6420223628153316507676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 9298077853035035983936) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1130538762238869612) (lf 15503777959) (lf 15503777959)) (lf 3211601))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1130493675819008012) (lf 1728595) (lf 1728595)) (node (lf 130857723298000) (lf 7674593222366639472676) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1215997190170861574) (lf 963880284506996808) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362575917) (lf 7527172394363048755240) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 138004279394326) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 140751447720016) (lf 2089087) (lf 2089087))) (node (node (lf 1581201) (lf 864786795630952494) (lf 1581201) (lf 1581201)) (node (lf 112713432342661) (lf 9298059828740921819182) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 108862053744710) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 15637749925) (lf 7527055294175667142684) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 9372081002112122585152) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 91265370996744) (lf 7449960523) (lf 7449960523)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 900827139132686376) (lf 13356032135) (lf 13356032135)) (node (lf 16443154597) (lf 9371765731446508404766) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206597) (lf 140747891376140) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 1044925280483475492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956877) (lf 15033172035) (lf 9731956877) (lf 9731956877)) (node (lf 16980091053) (lf 7084333445201925619756) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1044925283906158628) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 1153055660595642472) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414891845003001860) (lf 1144014370574942262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9298023803242437673012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1130531063778312272) (lf 7852564517) (lf 7852564517)) (lf 3211569)) (node (node (lf 7315234859) (lf 7822284264148849655836) (lf 7315234859) (lf 7315234859)) (node (lf 121509793800333) (lf 123159530176596) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 114355115524104) (lf 15906726061) (lf 15906726061)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 117658213859356) (lf 3154468903) (lf 3154468903)) (node (lf 1071978771065159878) (lf 137999715434504) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718443) (lf 8707754992490189996044) (lf 17114718443) (lf 17114718443))) (node (node (lf 42333143932939) (lf 900827139535339566) (lf 42333143932939) (lf 42333143932939)) (node (lf 1499305) (lf 138549069316126) (lf 1499305) (lf 1499305)) (node (lf 135254830145746) (lf 140754333843470) (lf 135254830145746) (lf 135254830145746)) (node (lf 135805995245751) (lf 8560181070686570725444) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 900806796556959774) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 109962706092076) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130531060959739942) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 88859811120685952419553314) (lf 6346391615862070296604) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1130533264412213352) (lf 7449927719) (lf 7449927719)) (lf 3260741))) (node (node (node (lf 1089541) (lf 1179683) (lf 1089541) (lf 1089541)) (node (lf 4362461229) (lf 6641602572536254922782) (lf 4362461229) (lf 4362461229)) (node (lf 15101206729) (lf 138004682096648) (lf 15101206729) (lf 15101206729)) (node (lf 16040960233) (lf 936838887815544852) (lf 16040960233) (lf 16040960233))) (node (node (lf 112711552966797) (lf 963875879145463872) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564843) (lf 8264925063722461151272) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 138005084798996) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 8707800060372300988486) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1134999474738790440) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 9371765740242601426990) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 1044942876092203076) (lf 876647) (lf 876647)) (lf 3277079)) (node (node (lf 22542605918217) (lf 92369446043676) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362699792580) (lf 116561118134336) (lf 114362699792580) (lf 114362699792580)) (node (lf 1621353597059760168) (lf 1108016360619688046) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3277145))) (node (node (node (lf 1006706695) (lf 819744752982736926) (lf 1006706695) (lf 1006706695)) (node (lf 8929043885775664726162) (lf 7379508364282998194206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 891797947766325260) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 9076545771971115532324) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 1135017065582231619) (lf 9731956871) (lf 9731956871)) (node (lf 4094074909) (lf 9298059825442386935848) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 17181925398) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953199) (lf 1153055658985029712) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 303139) (lf 963865987433283630) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 9298077843139431333934) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1062958374113345606) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 3020251147) (lf 7379508363183486566428) (lf 3020251147) (lf 3020251147)) (node (lf 59928551710733) (lf 123158724870216) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 891820483057057800) (lf 16040943819) (lf 16040943819)) (lf 3342691))) (node (node (node (lf 9740205152082650513412) (lf 13087604776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154714497220) (lf 1130494775464869902) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104664330421) (lf 9003056033251550101540) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114358941237388) (lf 1144052854756982908) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1071946881670430756) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 125905692598437) (lf 12886081600) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 112162266251316) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1130534362313244752) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 7315234829) (lf 9371810766343270563868) (lf 7315234829) (lf 7315234829)) (node (lf 8707800064226900869260) (lf 9372081013107238862932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 140751447654408) (lf 15906676941) (lf 15906676941)) (lf 3162487)))) (node (node (node (node (lf 1204357) (lf 92369916657704) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065127054) (lf 138001863180296) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958119) (lf 8707908114877520871436) (lf 1958119) (lf 1958119))) (node (node (lf 95117487743115) (lf 11677319203) (lf 95117487743115) (lf 95117487743115)) (node (lf 1581225) (lf 6715389554328785485864) (lf 1581225) (lf 1581225)) (node (lf 53332287348821) (lf 137999849668628) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805189939383) (lf 8707800059272789360708) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 237595) (lf 1134993977180651550) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 1130534359494672422) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326217)) (node (node (lf 96218610196615) (lf 7084261378811794538524) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 9371954895824997842998) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 138549405024380) (lf 4630585349) (lf 4630585349)) (node (lf 167130062766120) (lf 7822194193255813709854) (lf 167130062766120) (lf 167130062766120)) (node (lf 15101206673) (lf 138005219033096) (lf 15101206673) (lf 15101206673)) (node (lf 16040927441) (lf 1062977062656868372) (lf 16040927441) (lf 16040927441))) (node (node (lf 7527046286980976582794) (lf 1135012667535654947) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466523) (lf 7379508369780556333096) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 91269867290646) (lf 1826971) (lf 1826971)) (node (lf 141304224719085) (lf 140750776631366) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552459918) (lf 864785696119324716) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412128261) (lf 8265006131814288850990) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 1071964473856475204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925)) (node (node (lf 57727112241161) (lf 7379472334386467536924) (lf 57727112241161) (lf 57727112241161)) (node (lf 127557309112516) (lf 117660629778496) (lf 127557309112516) (lf 127557309112516)) (node (lf 1621353596925313064) (lf 140754334695542) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3539291))) (node (node (node (lf 1543626759) (lf 10603749406) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 85221547114508) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 8707755005684329529380) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911371) (lf 1135019264605519939) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107741) (lf 9371864816135868874792) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1130511269615927332) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106302) (lf 1099008059235991640) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351843) (lf 864790094165835828) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 123156980039726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1130537660177088582) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 11611234443) (lf 98966515908636) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 8265096220299510841420) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 1062957271447273480) (lf 68726792478797) (lf 68726792478797)) (lf 3309929))) (node (node (node (lf 1138699) (lf 783720904101576748) (lf 1138699) (lf 1138699)) (node (lf 12282388647) (lf 109961766567966) (lf 12282388647) (lf 12282388647)) (node (lf 65426915254343) (lf 936833944174329870) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 8781587019075087368230) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 115460667555987) (lf 783712106733486108) (lf 115460667555987) (lf 115460667555987)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 1130538757407031332) (lf 8523604055) (lf 8523604055)) (lf 3227907)) (node (node (lf 125906229502117) (lf 954875280852942924) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 9372080995515052818484) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 140754334384208) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 130303739125925) (lf 109961632350236) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027415751) (lf 139653010145376) (lf 14027415751) (lf 14027415751)) (node (lf 15906480301) (lf 134148203937800) (lf 15906480301) (lf 15906480301)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 107213927612460) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 7084306415907579953182) (lf 131403384938639) (lf 131403384938639)) (node (lf 184723389907016) (lf 138002668584968) (lf 184723389907016) (lf 184723389907016)) (node (lf 1958063) (lf 7674593210272011567118) (lf 1958063) (lf 1958063))) (node (node (lf 112711552835723) (lf 864790088797028387) (lf 112711552835723) (lf 112711552835723)) (node (lf 1007679) (lf 7895981175048344272936) (lf 1007679) (lf 1007679)) (node (lf 1549291054346977352) (lf 138002668584980) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1112522164304265398) (lf 1062957271447437380) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 810740301567524904) (lf 1269907) (lf 1269907)) (node (lf 2105537) (lf 9371909854331165917228) (lf 2105537) (lf 2105537)) (node (lf 17248821469) (lf 140748629696550) (lf 17248821469) (lf 17248821469)) (lf 3162383)) (node (node (lf 127005875364007) (lf 7895918118056491204636) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 9298059838636526469184) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 774708756574732316) (lf 2483200005) (lf 2483200005)) (node (lf 7717953587) (lf 7084333437505344225310) (lf 7717953587) (lf 7717953587)) (node (lf 15101206733) (lf 1130481581190922252) (lf 15101206733) (lf 15101206733)) (node (lf 17248919761) (lf 134148203937814) (lf 17248919761) (lf 17248919761))) (node (node (lf 25840603750411) (lf 918844280247222307) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056347) (lf 7896071247040891846696) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 114359611818006) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 1044949469739286608) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843359) (lf 963864887921655852) (lf 1843359) (lf 1843359)) (node (lf 97926681115941660810297348) (lf 7527172397661583638574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 140750642962500) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 7046766601) (lf 94568469331996) (lf 7046766601) (lf 7046766601)) (node (lf 13758980235) (lf 9298167925027583557696) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 90165859352584) (lf 15638241449) (lf 15638241449)) (lf 3490145))) (node (node (node (lf 4764917767) (lf 783718705078321192) (lf 4764917767) (lf 4764917767)) (node (lf 16443154611) (lf 7822239229252087496734) (lf 16443154611) (lf 16443154611)) (node (lf 64327403610133) (lf 1130533258238197772) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 8781587017975575740452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671480967) (lf 14227767363) (lf 10671480967) (lf 10671480967)) (node (lf 12685058221) (lf 123156577386536) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 936838890701586468) (lf 16980386013) (lf 16980386013)) (node (lf 17249067261) (lf 140753998102616) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351717) (lf 864791193677463606) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 140754334302278) (lf 7852630117) (lf 7852630117)) (lf 3326247)) (node (node (lf 15771984011) (lf 7896026204447548293148) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323589) (lf 123158993305676) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 108857557303304) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309933))) (node (node (node (lf 5033287691) (lf 900814494413422636) (lf 5033287691) (lf 5033287691)) (node (lf 16577388711) (lf 9371864810638310735902) (lf 16577388711) (lf 16577388711)) (node (lf 65426780905495) (lf 1130531059349127182) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 140748629147686) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 1134992877669023772) (lf 46731190509573) (lf 46731190509573)) (node (lf 8523341871) (lf 7822284272944942678060) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 8412526040113757855906) (lf 1135023663994601556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 8265006136212335362102) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 138004547862616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375425)) (node (node (lf 130304812884109) (lf 7896125283639350624284) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040730767) (lf 85221546491912) (lf 16040730767) (lf 16040730767)) (node (lf 139104127393965) (lf 1108015258624950280) (lf 139104127393965) (lf 139104127393965)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p31760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df43cf836708f238ea1b1ce5b206a0d8a002c5910009413e3be87f4a09b1fec3e38536a07f05640d347ef8ff21fba81ad03f035641247298e59206a38ea825c70f00d941262cc83a70ade170a81ac051064200dc036870f0ff61e2c81a50479f5e01b2822c003018940fe72a81ab207e410e0d98e46800b01541918479000a0d9a820c7971f79408602a902100d940fe02a832302b2166c0d38e3b04d609fc7318fff08fe00163ca879b0ff21f9c386872f00da0014089503d9cbe102c70e407580e6000403a503b84fe069a81bc321006e0cfa818c6510d6e19ca732c63b1cc90d8e72d83632062391c02980730e2a1ee43ae9036a0730644819d0330426397a81bc05302a2399431a8e5f0b1e404a0c9c193031a163c8198e5ea06b0cfc22e8e2ea067102c1088e1ca06339642cc8159038a38ec0d3805104d609fc0398e630e1a11ec3fc872b2037406c089502f8e6a1d02816c4fb1ef93ebe7d7878aa05700dc808502982a2164c0c950279cbe18d4732502584220642811c05500e6408638b877d0f3e3ef21b1c3631c75407e191859108ee0d9a1b1ce5500aa396403987170efa1e7c191847906c540763868070a03703cc71750198f721d7280ad0150b65405e2d98fbb202b3e643e8501384260642808c3210aca116c19f500f8e2e40363be879f1f75124e1918362892312442588492a017112c24750098ca215e42a9500788ba0cfa802c051022600140385003806e01c27fbc26f1fed400601a80311c0d3ffe2c8847f06cd3f867f080550fae01c47fec7b90e293fee2b685c29ff3015c03c80109fef05447f84ff58eb23fce3f887229fe3162402e81929fdf194434f4fed82263fae3ad87e70e5d3fa6281836909153cc60338f309fcf141c2474fe589ca11b27f1c5090c361b5279fc3111e7d2bde57b8b6705aa2bca57bc2cb058a0b1c57b47eb895a129c18686d882fb055c022817c8cfb0eec20846778cfa14f433b47618fd61d827f0c5870b653f7e2be81849fbb0204058427d8ca215e433a427984fa09e416041a986160c3c0d44fdb8efa1f620f8c7f90f2a3eea0b2c14f007607c40b24fd9810203927ebc08101691a8635486a70dd91a7634e85450d413f560ac87f78b4a06a23bdc2a10f0e1dea3bac7f70ee93f4e2ce86cf0d353f46101820b03ae02ca7e7c48d0d313f3604080b29f97048408d80b29f93113432d4fc78f2e1fb63fd87ec9f8b056c0eb802c9f873eec7cf80729f8301547d14fbf8042154a7dec5931f770c8c1b24fb9864601841b34fb785520aec1004fb582b216842a94fb38f0a1c327d8c06f0e9b1d347d7c7fb0e1d3eb63ea87698fe21da27d5c5b11f5306447d3c7850fa13e963fc87649f470c8c1b28fa180de3e7e3ca87f90e193e761d0838718351ffe2a986ab0cae130a381c7ff0e061ef428a4f9b85920c6219ec32106793e663fc87949f2f12bc26083ec9f2b053c0b246538d56194a7c9c3210ab60e4c19e46538ca6130a7c8c55b072e16ca7c7c1d5010a03927c6c66f0d813e2e28381368177143418986da816f02dc00a80ba9f1313841a183ec9f0f19ac33285529f0b0b542ee86b29f071efc3e087828a23131c24d85108907120c38287429f03045c28a845f02491b0e27386c29eff1a9c36086c30ca215cc2a946f580221bd43794f7d8a2e1b2c7bdc8090f753de618886dc9eef15bc1aa4f758b0616d27b9c55d02c93dc618686d69edf119423384c29eab143c0a645298d1214a42d9400b801600047aa4f6d89c20fc23d7c32b075216641bc46fb8df61ebc24e46dd8d521b727b3c3291ecd3dae1948157009200b27b4c44b09853d9e1ae842706b53d962ba83e506a93d8e2ba83e506b93d8627084c29eb73d6c2d947e18ff21f827afc2d902993d766438c8509853d6e3a987d29eb315f402483588f231ee43c84f5789d605323a9c7fb0e991c063808752811304840444f558ab616cc794833e9ea71f9c3d74f5189ba0eec21483ec9e9b05b40164f4787fa3d3239fcf470e7d3d3e30182268e171cfc38587bb0a2d3d361fd82269e9705640d44f4981c6089a7a3c80b0f753d160718f4383aa089a7a0c4e108d53cfe35485090c5a1b6a79ec1590b4e06a279dc44b08e13ce63c6871d8fe21c72394c7e70e511f763f887dc9e6f19443394f358d4e1b0a799c7fb0f153cc62d381a68f5b1cd43de47058e0a1eb2796cf2d14ea050c4d24f2d827a3cb2797c7910f721d423b8c2db1e2d1cde3b887f70e6d3cb609c89ee8daf1aa436b4f2b8b663ca63c587fb0fa5200e3b887f710053c9e0ea82229e4b14e434d4f238e0e2012790c08b0baa3c5a78fc59d0d353c761a884729e370a1415a822a9e33056c0ae82c09e2f07541034f158d4e0b9c2ff86c49e071a8c7814f059e0a0c62789c7810e6b200439a4f1182d60b7c100476f90021dba787c32d065e130a786c65d08d93c2e1218f0983aa0b7c1604f07822e13640924f059dfe1e02781c4d90d611f163a587858ff21d52384c7090f091bc637887c50a6d1d8e3f587629e03112c2364eff90021ffa77ec77f1df7202c39f4ef9901e1d1e3e087469013202c4044ef785be080a39dc80910161dfa383c7070e753bd64a0809312f13bce08b84cd0592049228dc11909ea0bcc0984519877a0faa250c51b09421462778c5d30576130a777c3c1081d) (ReplayFast.packedGroup 6 0x3cf63548fe29e6301847de4f15823a3e2a361c6a70d853c2e1948f649e070ca47b14e6586523dda07bc11f01ed196e355865a83c3056c0f046d58d521b5236cc6a90db11b6e35486da834b05640d241a382b2068a096c11b025906160ab81848307055c0c1417f82ae05fa0c0c157030106860ac81a086af0ca41ab435d86520d722e9c6ad0ba51b0635386c08d7f1a9c35f46bd8d4e1af21bcc32b06f1093e0ae824e88af0cbc22b4137823a04da362c6a70d89398e16b8f0286b30ca41ac435586520d52730c509032502ee35480ba9cbf019c79e4e5d86523d6272dc4e71e2939661f0835886c3161c191901506c11f661cb87d88417149c3044205840a0a9c1054e5589561052729c61f0c8d391e02e815120b23fac7f84715872e1c5271dc0410e291fd60da87f49c5f15d48294e1d86123c2a3afc77d0ebd381e367869c9b7b09dc1604ce1836a05447ba82131f51337e1dd83f08feb05441098faa8fcb161c73247d980823e4479487148e631a2482787308f633e9c2d947ab82b209fc2d281a28eab142c397c3bb081d1c7e0ac872e88c7118c3de88010f551c56190855b200d14a619187e4893f142c0a6436582a2085c0c8433f86420cfa1b1c587201d031e2b9903080ef161c7dd40059b7a39641b280c70009003e001806e800b00140df847500ee395424f8e4706c60e8c007449f800a0e8c0ac8f3104d614a471d877d0e2e1cc480240c79b7a39641b280050b56072471d8005074606fc028904308ea01dc72a8067000a06fc1d187170efa14a479e820d0e1a1fe438f87d90f62014466f849d093e3dd42638e5f043e38741b4862d018e2f545c482f9205914a63fa87d9000a09ac13f8e630b0a14a2389c05119ba1c4c82c4077800a0e8c191858700aa01dc1b343659b7a39641b287151c760d8c00283a3037e3384723800f9c0e003c3aa4e07800a16240a881bf03221e5481e4ce182b23cc413f8e6308f62b7238ac365000a36f472c85ab03921c5471d4cdd806601c238ac0671c5e014400283a3037e00cc03887170efa1f6438a8e630b0a16d238ac7e90e29036e06d802c8fef056430f81a48fcb11e41b347e382a2404a3e3c15904fe3cc23cac58920491d6e2ad85830b610d961b28e548e5f169481d43659b7a0154002838f0b0e0c8c03b83648e5b16142d8471582b2001413f87f70d3a083431686c71cbe160c30646f38e2e3f6c2d8435b9fb61c5a0c9c62d1ef101de002838f037e1e54007c7f90e1a410a002cdbd001e06cc71d819304d6003c0298e5b204e1664195800506f6338466e826f1cc639641cc8e530ade01dc009806506b60d6470e84e104221bcc38a84898912414238ac69f1fde195c23646f387ba0f6c70390011cba0f9e03581ef0e2a08d43dc876a80ef396c81380050326003c1378e631cb20e64729826b00a605442cc832b06f6338466e8379206a140c71780f30e5a01ac38787150ff61ee4379875d032214c42c780111cbe01dc205861b0802387434d8ff90aa20f9a396c00f2066409a391c7550ff214b6386806a834f10242614193a04e003c02981511c76064c0328e1d042206343aa87590eb61fe43f887e70e1a1c8c397852c8327409c71d800f02a2069c39787e70eb6064a296c00f00a6409c0d380651c3a0844822806a834f396c8138599065600141bd837908ea406a007ce471b7a409c0338e5b0b3238ec028800506f607147fd8e6102b2069c13f8e630c9e09ac0d2820d06560de423a90490b8614b4729861f0ad60c8472f8e5d0b16171430487e30fca1fec3f887c70e5a003a840c4e108d940f6109903c801b003406245358c1214d4344507f9fca05327bec4f31ef90f9e1f38e068fb71fec3ed44178776130a209c4130966105a813ce55000a409c72c507d8ff21c7a83dc1ef0ac20f5c82e4fed80aa03cc7f650799f4a08d27f6c26f08fe3fb4814506382a2418a835c6090ebe1df43f45027871a36f23bbc80b0eee0a82007c537001e044a389c72f0fce1c4a002ce5b000a41ac0328e1d1b7a019c723804d036601d438a87b90eba40942c79026a0ef054410880751f66063283ac45f093941ae8358004a04b05440d99024a0e713fc29150718ca21a62837c1b300e141ae0268e551c7636f472c84791c5e00cc835806ca0db14947dd506b8e2e1df43cf8492800b00146de447382b23cc2237c46f095211ca834c5971fdd419e194835aa0cb12e4259848aa083154c0ee8613044d1e2e3c587fb00c24102831c191046e3e967d28754a0c3010422e80f3067e044c3c4872b8ff21caa296c1c5209214b2829c329008e414a82fc3bb082941762e285dea0b711d434e505981e6044a1f3c32b0ade011c1d3835906b60f9c016844f0985415e2a4802ca0ab0c8c1378fff2052406680c879ca0a70fa41ac5051890e130a821d03500e140e628184c2a06b00cc717500d9f423ef21b1c0511c7501ce2c68fba800b396c1b18073000a410a732d00d0ebd001603981ab0aaa05642cd81a70b8609ac7328e631c760014296ce530ac214b2002c3a71cb2001472a4e658b36056403981ab207514b67328e5c8507015480f40739cca01ca140c28105060b02295c5251f8101ce29685251cba1584729852b209201cc02981c51c8d01ce03987150f721d740e290391c8d14ae72a80551cb201d429585250e2e)) (q (ReplayFast.packedGroup 6 0x15bc1d590ce9b4f37fc70d8ebb1b4e0e3476c4da79dd2386c75d90bd1b4e426c7434da79dd63a9c7748e1b1d7616346ff908b217a369c6d2806321ba39cc01a8fc0a1bb012485050cf808e1f9a775cee91c363aec2c68dff217a391601b8fc09c3737fc70d80511c89386e84583fd1d9a37fc8678ee9217a37fc71c803300d61c343c287e31d0e1c443d4870f1e66422c1fe8ecd00ca369c6d28eeb1d4e432470d90dd1ce6011485050dd9bfe00cc2b490a91db13bae38887a90e1e1d4c1fe8ecd00ca369c6d2856f074e38ec201841f078e399472e90c7215e39cc02384671c363bac2b390b8a143070c85041a78806069a3f1c58f0fc5436e20f90a58f521c42845ce2b1bfe3ba486d87850c1a3a1c0e28f9920fa013c10a80c500f2386c8528ebb08e609ec135859b00ce06941958e4502b21cac86c90bd1c7203cc035870f1e66044c23a8e3b0f5e0dec1d3908b1d4e3b6402290a90ad239ca86dd0d91bfe013c85e852ca1b337fc86bc0331c71429685280728c1b163c3e7460b8c1614bc30650d58ad20cf2865c58f0062432a869c3831f753f862b48fe0a1a316340188fc0877b0ef42e950a388ba428a852cdff214a0e0c0238ea6a19f0e7c76c50cd8b320e9c7fd50cb842e431603790bf9f66064285ecdff217a432c8628e1b008a42fa865cdff037239cc0248ea707323b62862d0c51dca00bc00981ab1bfe06cc0dc8e871ce6166c024903f1c8a3a9c71c826b00a203cc036870d0e221cac3d4811308ea432476687af1d7611e476c50c987a6107a863c3a706b143160df8dfea187169c0d250c18b1a015401890bba1763eea85ecdff217a42fe0dc8e72a14b37fc1bd83890706429285ecdff217a06cc74350bd83563ba46ff81bf217a3b9476685710b3610c42e150bd835637fc6d38da5037e3b94850804d00ce018c75d8e2b1c720e24019807321773e7c0364f2b9e560cf285cc03b03d63e5285bc57b03053eb611a8fad0b6942d6253848ea1670b7c78b50b18ae20602857c44b207142b62708cdea1571e4c3808166a153117419f50a7a07616c2852cecd1d4e15bc3f350a38ad23e54797833ea143166c2b8903f034a060c70e8180a13f15f40c1509d8afa060237dc6fb0f353e9e2c48fa687eb16240db819087df0fbc25583f4a137164c03082130ebd41460209050a133169c06a81a4a12f260c4c29095892e25f2849c5f70c8d40562c383871f761e647cc87a90fa24052848c21f0b423d2a7b9c21f1ee53f6e7ed8f8c8a53017c29447b58c9e404434487b50f1d17363dd85148107173404150838a2a1db43de4fdf883e1e9c3d28f331f323f7a293c5272105423e2d281a48497092c7ac508d83ba154a845c227056a076c01680f7211312c425c8414835306a4836508781ee00b2818cf992061421625b84c10821420e10a8608a0ef161c2ad9016a0db142c09b50598ba2020e04181e0a0ab3ca42d64f398ac201e401e81ef012a3ce419e50538b1206d43cf4f9387a23e4a2dbc5b7083d414622e833aa09f0eec1f5504589be1af2821c5570b5940f626d846a9f4f3e9c7e4503b8fa240d67cc8f30a0673ccc3e985b4a0631f447de502d8b921f327c6c03d1f1915962b2833ea02b107c2d883c7202940a62ad87f4a04f142c1858136a04b08440c846f78dee031280dc56f06b11e7e108879ea033165c2e150158aaa0d62809c59720e140260ac802ca00f149419e46f79fe61bda802c46b09720fb2800c3bb07d916de3d4878c8b6b16dc29285b49fff2f340878b889ff3143409b4ff5825a05327f8c3bf01113fae66c8cdb09853c6e1848f1a9fc70ad41424fe187a60cf27efd06d06793f6e7948fbc9f4f3e9c7de4fcf9f7a156c02087d31e660cfa7e4c059042216240c84fbd8ab616c27d5c59f06f13ea680c8f649f1b0f4c7c94f8b80b63dda3afc75f1e613e162ba83589f0312c425c84109eef3cc42c982110ebd1e7e0628ff503211d7e3cf875f03213dce2d081a499c3129c6704f1d89fe19f2778c729002139662d383789c7716641bc4ce189561042405c4cd1f0120062d28fce8ff706cc83b47f9871e3f823fac5890fe91fce2c48ce08fe31ab477847e7865239623cac04f0f291f3e02990248f9b0ca480447cb80c241523e4c3231ffd1f060a78f728f7f1a8c7c247b98d4e3e323dbc4e11e39049608b81248267046409946b58d461ad20b4c14f02d1058e0a7816282cf053c0b34127822e049a094c11702510ce6190833886770c8419d434186420d02098c119026106360a8818c86cf0c8c1b3419182a206420c7c151031d1b3635286cc8d931a9436446b18d461ac2359c6a30d651b2e35286ca8f0f0e5c71d47498f0e1d2239ec7870e791de63e087788efb1f043df46ff8efa1bfa392c77d0e491c5e3be87168dfb1ee437e479d8f721e723b6c8010ed90a8640082a08ee7202c3b942418fce09023dac7e70fe50ee63f883b88f531fc43d4471b8ff61c6a37cc7f90df11bbe3fc86ee8a6f1f3c29b47b38f9a14da3d1c7cb0a6d1e863e48536894b1edc25247798f6a12923b6c7b309490ee63d183b88df31e841dc42a18ef20a82120c76d0481004637c80108def1bdc00846ef8dde004237ec6fd00211bfe37f801080e7016c0394f6580c240a2141c38d050506a60ac81a89ec7055c7ef4f598d563f220b2c56302c9) (ReplayFast.packedGroup 6 0x55c29f802c910f0bcc18c4885823e04844428887005946268c483d507a231328c4cc5307ae349a8c3d187035a06e4608518799a206cc6065185a30a06ec0da8cd0a30b339c0d68d0ca2f30aa415d82071106047c0908c5d1a2245e401681570a8233ac0f581ad10ba46146998eed1a9e164c62e815719d600ec2a0918706b20dec7e08c28a30f31740ab8ceb03d6130425783f1085a2072776c4c1095e461c7768358a30f0e9c0e4518585520aec1038d1102ae33ac0d68c5d03d61304257833119ba0fcc3a588850f0a0f4c6b49183a3060fec6a751838b2601848c1517985520aec10388831a22317426084af06520cac1f98d331a9e00f42c9806122f233ac0f58569035a221c7ca83d30e9635a43c29183a04a0ffc64051799a220cac6a78593065234cc01e853f030206ac61483831f81220e260811f095e04840ac802d06520cac29f83f3110631746998d4f007a45e467581810356070c6148d8d23030e6c8bfc5871f8145e61948d33007a07ac44383d31ad245e48bec6371b1945d61948d330ad200f41958d4f18520e0c8ba51798656353c1948d33070206ec3e087511ffa30a402a806e910712bc260832907e60cac3fc81ed0ac6221c4418c4d189e010c8bc8c590b0e0e048bdc1bb1eb61f028bcc4af09820ca41f981ed110e220c62683d122ef18dc629488386520f5c1ea88831a4d45d602a900e91070ca431c8d3e8ff314fc19583290ff207bc44383d707aa349c66a8d23103e06040e18c151a5e0e3c22288828ff331346278c450ac206040d581c317fe1fe462c517398c231742ab82a90576081c08f82b102423124111821310f207b462281571ed600b4626832b189e45c603083810fe921e608f812110f221dc016516f83da31123dcc4e305c61ee237dc4770df6407a0bfc26702fd45b6049812682e717040e48157005a05cc2a9516b893625d22f2c5e50bde154a8b4c94d093625228b3c32f065612328b2c5750ae611a28b1c4cb22c33c14359515f8d5a173e2e784c2a2bb10ec1a383b6a2b713cc3528117099a1db28acc44b08d5455e0ed8226a2ab17b42f18552a2a7199c3368552a2a3151429c8678a29f0eec1f5914d8af2419c8a5c0ab0259452625c84b3091d451e09991458e7e14528a1c8091df60c0489281330c0602f420c5141889644fe2818369091944f6215905ea27713cc27a8a74a27306541125137819e0dd4209511b8a72150c30086469c9713ac88d42299b8239b40db8e4a844b08a41578224a26b035430f8226a267194c22b51318dc644be30e83110db5068e2d281a2a25b114c07b512b85ba3cd2894c4a9091d068603181a0a24f11cc2095125860213ec36551238aee06027a7c0bd1e9d44862bb817ea23f05fc2bd85770d8944761af8418a2370ba479a47bf89aa1efa401c65f1005446621c861f01aa10521bbc3770825445e1e180cb011144563468693222717c4888c5e70aa5443e17a86c8a21b0b4432f86b0a20b0284882510b83aa0354883c62d220d44260ea91078622089a882c0970059440e2ba9066a20311b425c83f084e7061c139480385a2200c35850ff8eea1d0a87ec57906b143ee0d18e5f0c4e104a87cc5a1034543de30e83110446018c11350f590121b2a878c44f01ed435e225848c831306241394f9f8bea3cd2772c5f7014e081a766c3010d923be409948039006096a75dc269056a080a267c779101d094e34386c883e7094c0f94129859a133c049810102513a1e0ca82209c7315c40bf4dff80a60e342c980711f3e0d9a66ec56921711fde027806a8a4f37fc86b8e390a4e1fdc2058ebb1bfe0ffc766838919ba43c40374e398a4e1fdc2058ebb1bfe0ffc76683891dca38e43868f991e620714743500f9f6242e266ec5270fee33746ff4ee58fee149c6ff8ee519bb015466e4ee58fee149c66e8dff21ae37fc772838f0b0e403c87a509180c6424287ad0f100e237fa879c0351f6243b2877c55d0b6138e63fb85271bfe38e42058ebb071e0e248778ee49c73149c3fb8e3919bb102c75d4715806633747d787149c7337fc71c80330a4e1fdc7b98e8700a643c4806456588c215923fcc0370ff143c63fb852703563dcc8788e869ee7018c7b950f1836637fa379c6f321b13bb61fd83f09dd300cc1cc90a88fef38e477687f71dc938ae2be8ee88fef1fdc7438dff036e00cc715804f0e463f22877c6371d993bb677685268cab070c0c1424f8582195412750e19ffa01aa7e1c04706ad1fde6ff87f703563f0c8708ebb071e43ba870d0e1035643be87381ab00ea37fa870c52721c237fa876c55d217143ae2be804906b943a6873806e9f873f0c29347f79c56149c3fb8fc39dca3bb631a8eec8fef37fc29385a1037e3f0c3fb50e79ffa1f5c2da4fc39bfe013c0338ebb071e161c7e150e58b0e0e3c01a855d1b4d438e0f082c08ba317440f050e187420fec76650df8aba160c7ad90b8a1b300c4027806ea17b014c3f14ee98092419a76cc0310b06369e379806e8a4f369c7728dff0a4e0e8c76c4e73878e0cf2293d0d9217a37fc7398e2b009e01c47398e2b1dd2369c7728583217a1c347fe87e10fae149c2d84e739ce63aec6d383fd0c8d437610b83f4a1170e9486750178fae3bae7fe80749ce737fc86b8e729d4f160c80b4e739b4e3b946ff80551dd2160c85e8fa29c37))) (q (q (ReplayFast.packedGroup 6 0x30942cd856f0e3e154c32d8ffb219a0eac2074a9d97fe07bc15482bb040e0ac40b88227098212bc1f98c1507ae1dae06a893a83e305c4106817303e230b43b58bfe946b1d4c3b3476b83de08d43b387db0ea641ec0b283e7982a012460641f185760ac40b88227041a05cc01783e71dda07c42b18f950bc31d3c3b4823487cf0aec1588171044e05cc090811f1ed6083401785e1146a0f9c62683830ed528d6090811f1ed628d403745e18242047c7b585e100ea28d638787111e661da411a81ef111f313462085611dd2315a2f0c05500121dac2f08d371aa60e541fe8d6c8ed73134627839507fa314a2f0c1ef046a1d9c3ed871b20f6025429fcd2307fa46220f8c02f098212dc25784bd1dda311411a87670ed61c6c7fe806b0012015404a8feb07aa0ff4002417182e2223c54e853f181a0aa415d820702e607c42e28eed098212bc090811d15ea1c3c38887db0ed21ea443c8239046a31ac17880e501d60fc400283d5083e108451a85e1073e132c589c4f5228d2bd6017806b00a232d254ecc0d0356461c0df81a50b36339a447c171111e06ac8c381b9037606942cd8c24911f158c29f82a90576081c0b9817103e217147768121023a05943a787dd0ed2177c43c83d5111e30748bc8c02911f14fc15482bb040e05cc0b881f10b8a3bb42b181650e9e1f742ef83d50ed221e43a8823902e600bc4478ffd00d6014465f488f824204748bc83170236047421c814d0a42323229fc2a90576081c0b9817103e23bb40178c4517fe158c0dc8f950e961e1429f888f217a3122447cc450ac600bc0dc8f950ea61f4c44781c518b1224e3fb8c3c911f160c2d883a318ad14fe15482bb040e048408e853f152a312410a81a5187a166c44280e490f3085411a41f19dda33bc616887918c200bc0dc891b02ca1d3c3a8871d1ffa07c407587f7190907c60f88c6090f3318401781ab02ca1d3c3a8871d1ffa30b443c81f19ada0f540f848798356130425b84af097a1fdc0358f5d00aa0ff46a941f1812a0024035417182e60aa415d82070982047c08d84af097a04847b583f303e234dc6308c2d19560f5c0f789b910f205c457a810108d62c4a43cca9d036606fc68a8d910683166c0d241f1895e1304090811f1ed60fcc0b9802f05520aec10385c5068221e46268bff0ac207c462481a50b4e166c6278c59070601540df8ea683e306cc0f8487983de21e41eb856120f62bac3ef82130f2224ec19e888f18220e5421c8d04911f06942cd88858872191a43cc1ef182a14fc67e81a50b4e166c6918d2f00aa0e3c2ab81bf1db114fe10981b315290d06090811f1ed600bc0d581710a7e07bc1a08c15038233f4420c2130b1e014c40fc2351f4a06423fcc3a31a550d060f7811b07ae158483d8aeb13722bd43ef82130f220cf41a08101192a301c0e1839b194514fe0d585c517fe07c40e08c4883e3084c2c7805320d606420b9c2a90576081c260811f056212bc090817303e2055c0af8f6b0a7e00b41f9832b103e21040f787f918c231346278c4922e6088c1098c590b822ffc1c1888e90830cac25784c107e60aec08d82b118ba36746998d4f10f2088c68882131126024c42048798b1a00f40d581c3185236341c1805500de0d6c7de481f85520aec10381f10242047c0ab802d095e13047b583f302e60ac4442900918ba367469983d3103e35a48b7887901d6089a8b7c21501d63202804c2a90576081c25784c10242047c0f88f6b07e622140ab802d02be05cc15887f9044640248b741f182e60aa415d8207023e0ac409081f11dda22148c2822704460564016832922ea4624075881ea2eb31746759175037230a28c2ceed110a047c090887922de40246ce8ceb042634440ac802d0a8e06940d59174a01321e444284c1023e12dc09083d5231646146b6840f04260cac8048d04a317130408f84b70242220c0ac802d065610628c2c121023a45e621c80e4a2df21e408f8121023a31746308213042a312461e815901ca00b4194843923113bb6776916f18b907c60b982a90576081c260811f056212bc09083f107e60ca40168159044607c444188791dda461462e4eed83d607bc6754883910608541088d149107130425b84af097a31b41098f5c83e3048408e842d01c905ce15482bb040e130408f82b1095e0484441917902e608840f88eed02ae3dac01683f30656462c6248c3d189a313c02c8f7707062ffa8c5c1ef231621e2776c2b105520aec103888302e608848bc84c1023e12bc090918503de3bb443c802d06520fcc8c5c88507ae33f41088c70a30b312461e8c45042207b443c4eed85520aec103917903de3bb40f7843910393bb615482bb040e45e40b9888303e221742a084c1096e12bc1f88411110a3bb48c441f19106130425781ab231614fc8c2863707e207c229fc11f024214fa8c5c1ab231505ce8bc82a90576081c44184c1095e0ffc1f88173035607c48c5cc49035a06d462290b118b107c608f812103de22148c483d51ed634140d6800482e7102c1ff811f024205cc0f7888523120f541948f6b1a0a350c01680050b2601842a0816506b21d2c1bd81f082e70ffc08f8121231631140f6888523120ca401685510a8215242a6885d02e60d628c5c40b189e0ffc629811f0242055c7b5802d189a46241be8869118217041d8453f8302) (ReplayFast.packedGroup 6 0xa0a3c3c00910f218cc3c3487990f21e1e3c3894b183a0e74610494b87460e846b048798f0e252c63a83a3071e315c6a38d8107fa06fc6718c7b03d643b451a88789a8f06fc26084b7095e12f47f58d530aba43b42c187530fa616ba63ac0090c7e30e24a5c7870576047c15881211ed631d45ff8c2d182a0e0460c83fd1806089c10a894b035606d48618c109297048408f8157065600b408d84390856247447b894b02da024c4994c758242047c7b587f987361fe23c3cc750f0d346e02a90e48f0f1e1c6104cf5898212dc2074cd9881603ba65ac1bb21d91e1e004811f02421e1c63a8bff182a3dac60681bb21be32366168631187131d60df8a9da1ce01d2447c88f0b42167468d488f9b5e169468a47878f0e06fc87387870fbf06fc03a47878ab62ffc3ef81ab036a30444478787180d223e38f8c350b0a41523efc3e70b0216142c48c35182209fc38f8f4b0382083460681eb1f590f9e3ec8c0683e317247da417386520cac1d941718aea0f7c1ac41658a861802004c00902ca30a20b4c3fd1901059600482a90576081c0b981651a6631740178019003605a46c681bf073607c41f38d4f081636742c18fdb02e10f9e1cd81bf22fd07c600482a90576081c0b981651a66006c00c802f18ba05a46c6839b037e329c640804f0e2a35f20b4cd3302d233ac0f883e70a7f0e646be41f18ae2130415d82b1035606cc688859b034a07c42a985d31ee641021f3cd3302d233ac2b88ca70a7e1c3c3868f331f3215946d083e71a9e3cc468881c302fd0f9e6538d33023612bc25e8d7d08d6414422e83d31ad20ea4585809313e505a60dc8cdd0ea23ff403a87f707060e541f3416598ba00bc0248eed19d630a40dc816502d214fe29f8d7c8e3b0144035453f80ea1fdc1c6839f07cf32046a7817187fa35a20b4cc5d03721c3c38687530f0a3e647ca90ed0a4a159c6c68da11afa05a46a790cd038a344402990250fc632042058d9c82d301541c6828315360d9c6d2828f08ea41a20b2cc29009233ac0dc802f069a0d2c0b2870f0e1a1d4c7cc8f9502c643b42b382511b1a36841d38d4f1afa0a0c33c86511b4905961bd8074801305cc0b8800917fe00bc61087df02ca0fec60c853f07ae0f9c2b18c0702d21d4c3e98637184a06ec2c3838b0b6114fe004817102e60aa415d820717fe1f7c0b283fb183230840f7802f111e0f9c60381690e9e1c7429f889380f20252447c4c1095e0cc41bf83f3161105960b9800917fe1f7c26084af02ca0cc41eb83f3111d05961bd83e7182a158c1d583a5184a30640dd85871eb60592447c00905520aec1038bff03de2c5a3efc1ef05520aec10384c1095e0fc460e83d5162d1dae31a8c388a7f0ffc60141698ac6057c0f7816502d206ac8c381bb04ae16846128ffb186100260b880090ed6313c0b9802f023e04841fd8c530a7e3dac62691890ac20e542dbc5b7067914fe004876b189e05c40b9802f188a158c0dc853f0ea23ff420588928ed700240b88173005e1dac3798c590b2a1f7c447838922ed223e017805500de1c3c7998753111e31142b1853e911f047c0908f6b111d1f7e62c81730032006c15482bb040e0ac40d581b30372312462287df034a15c42a590408ed700bc3798c5907fe314c1c4876b035606cc7b98c488ed701540378fc10e1e14942c9875318923dcc0e1853f9dda3e54622400982e205cc01780090ed62a7429f86f307fe31f2379c0550aae06fc1c785871b4d14fe02a802f0de614fc697804919ce06e40b28af5a1c21d4229fc3830a7d1bce2ab81bf071e161c3794a9d805e0fec6a581bf153a1c3c1ff87f718e92a762ab84c1023e12dc25784bd02423ccc3a981651fd63dac69183d707360cf23b5c00902e205cc017876b153a0f548c48d651a8601240df800521da1d447fe840b0fee31da54ec76b098212bc1f8800903de05c40b982a90576081c49d80ef153a07bc6468b0915ea102c1d84c8d8742102c6a54af58092102c66c8d4b037243b477587508ed7130425783f1001207bc0b982a90576081c1af876b15ea0e24635c3b516112bd602a835f023e04846b281bf21ca0e3c0028b091ed60ec23b5c05507aa46246b28049037e4394002400982e205cc017876b0ac606e485c87511ffa323463581b90ac642e43a88ffd0e9e1c740f7802f00d60024027809507aa2bd2646c63702e131ae02a806a962b2c546a1839f1a8d2c561c4838d1ac12bd663b8a9d8816350a3b5c17103de0aa415d82070982047c25781210ed63dac1f98b170c6e46223b5c63519f114fe1eb8f3883e30adc25e871f18d505c60b9801900360aa415d8207098212dc15884af056e12f43f88171044607c40d58a9d037206fc3ef853f19de1dac6c847df856e12f46228c590ed715c42cd871f191914fe25784c102e612dc25e87f105760ac40b8822303e206ac54e81b9037e2bd41f98227005e006400d82a9040e1f7c3b583d70a7d1dae0f7876a8fbf2c54697856120f60f5c1c187918fbe1e4419e4b1583de166c15b84bd0e3e2c542b88c8d8aa631ae0bf865a962b12dc1af84bd092a335465a8cf507ae11fc58a4af58032006c15b84bd00923114673859b0ade1c7c2a9865b1ff643341bd90c119b12a760f881ab05760ac40b88223095e12dc26084bd0fe205cc00c801b056e2a7419883e70376)) (q (ReplayFast.packedGroup 6 0x30b41118213161a06ac40f4b3f82c61f2a4a7c62f112b18f4207481f842641e43f147cb807618dc60180651832018c608859318162ffc0108c25036a207c1098c2d112a30741c387cb1fb630d460a859d129e17243e68c310ab2429a4a7c03b0c6e300c0328c19184a225460e838717fe130415d82a9095e081c61483f103de0f546354895807618dc601806318222ffc40f8213167d207e6128c03112a018c60881b5009a019460c859303221d643b4894f18521d5c3a98cb5181a15dc009881f127f078c14a8184903f300c0318c11036a01340328c190b26207a3cfc11b023a1e7a44ac063182206d402680651832164c0c887590ed2253c6148013127e08d23cfc521029918de5ff803b009a01e431b8c1900ce30443cf905318491e7e01d86371832019c15880bd0576088460882110f3e05446058bff00f2013400982a9168624fc2b58b0d0402060c12884af097a099c6108c0708da30c422f80f30072225461ccef102092c368588b0c96871e7c01d86371832019c6088211056202f415d822117fe004c1548207185242c40f78b0da30e2a523cfc03b0c6e30640338c1104220ac405e82bb04422ffc154879f161a081c61481ef126603bc3208c38961b1e7c05e84c1096e18bc31e84148f3f06ac01d86371832019c6088bff00f2013461285890f3d253e0f78234927f078c5a1463798420d7c05e84c1096e10446058479096e12f41af848d17fe0aec1548637042a30b43198207185207bc21c893e8c6f302c25b84bd06be123405e82bb0562253c113863308f22ffc15d82a9040e30a40f7893f0c6e1114612838b16192d0e0f591231819253e25b835f017a130420c8c0b08f212dc25e835f091a253c31b8c25071610cc5a14b6b88f237fa5a4c03318812cfe1ff8c2c93e3010c2b489f119b928d602c879e93e33cbc19e49b7865610424a5c32b081d230662c81eb19cd1c4e3898c4c917f31f41088d0c8f0f130425b862f08291c8e30f82228e2707ac66a452b85760ac4090811d01ca102c111433b80de1c3c799852b067900ee62b80090f0e00ec19d84c1096e18bc207433b8982047c08d84af024231646128d651a9600c41c4832300aa1c8c38981eb19ce3dac1f683b11a5e27c445f808d1946412c79986f501f60cea389cc59184a35946a5872300aa0e2401884c1023e046c25781210e26339c0ab8f6b07da0ec469789f116122304016817519462dac080806d1f5e0cea389c055071200c4389472380aa0e24018811f02420f4c6978f6b19ce1c4e0dc852b201d00ee62b8787023e048401d872318b230946b2894b1ed6339c65181b903d626dc6bc80750e221da411a820d1cbe09ac13f8cc51b3211ec38949b7873e35e24a5c78718ae1c8c6b28c2518b2048408f832b00760564016802f1a5e0e541e989b7198922061ca888114691c8e004862f001200ec62b84c105760ac4257872307da071486182272132252c31d8d749297252c31d8d3e936f014420f90a500d9252e4bc83d30c76319a3b3c7671a560e546b0476787320e7c693476589f63b32391c0090ad600ec1d38e59096e12f40e29019091d082e31d8cf882c718ec61c403b98ae047c090816317fe3044391894b136e30b4109858f167e3dac606803b03d608d43b387650ea61f841058f94967f307460a83911841252e4a580090c5e1c8c0b18c1118ae2ffc4a582bb023e0aa41588121044630b41098b3f1ed60e9c1008c0d03d62ba259fcc1d17fe130425783ed182a0f4c55585c1167d1c8e0b18c1118ae30745ff894b0012130415d811f056212bc25e8121230e3dac1f68c15180e11ac61083d308ba18bc1118c2d04262d220b1cc57023e04840b181b3230e31246828f6b006232ac67e8c951a120f4c82887930e2e32dc028806c82c7252c00481631892014c3918daf1b4e01bc38687850fc618bc6304daf8e46058c6248053023e04847b589b7188a31846b6c06f1f661f8a391c1631892315c629811f02420e546268f6b136e31143918c6082c7315c0b18d6d1a0a0e7c6844d6d98ae058c4db8daf1ada0e7c6c049b7936e252a6d7c0310e4532ae682839519f91c8e02987230fc526de317800882c7315c4a5800902c618bc01889b700a601bc38687110f0a1ea43f18d6d219234da4dbcd0519fa0f4c86d807491033cbc7f0416398ae252c00482bb023e0aa40908f6b074e0804317816300a622020b1c163110318ec68f4163806201bc38887a90e1a1e1438787530242047c7b5811b02a21f8c67781eb02c622044db8cab01f21bd4047841f1ad9252e62b87870576047c154812118b230946b28d0d036636bc6c8894b1a5e3dac1008ce7039207ac66c891a929736bc6c88053036600c41e9839500de1c3c3868f330f0a0cf429287cf129536be02981b30062047c09082130fc61d643ae87691ffa08d403781eb072a339c7b58d2e98af1e1c6d78c251d4e0aec62b82b107fa089c76c8c5918fa01e46c88215009e00c40628ff30e221fda76cc1ab0366430c6864ea78f0e36bc6128c590062315c6c8811f0242352c2c68ea71b22352c2c68c25006234bc1c1805521753a9e7b58ce7037235e41c68fc09b5f18f40044da7806200dc6264ce3898212dc20c4c7b8b1a3f0263ac7c50321315e3198008988b00d40188c44946b06e466e494b881631f243cc0551f42) (q (ReplayFast.packedGroup 6 0x66e084849281d7045403480671a9e0c8c6648063190230a411b81a51a6601340858d69023a08ac62e803121b201e44878829124a1c3c0cd86f5020e2582034cc29034a34cc08a810b1ad201a464080eb00ca08ac62e8031038501a666480bd1a2230a411b8115009a042c6b4806906ce03b462e8211084b00c486c807901861c321b3cc29046e06946998115009a042c6b4822b18ba432c1fd8d9c846f30a40df8d8d034a34cc08a8013021635a470d81ab05760aa410381b9216233aa0d2c115009a004c0d2823718520d9c0df81b91b1a33ac2b888810ca90d9e08a8237185200dc0318c8100ce353c0d2804d021635a4037870d1f3201cc6ce83670b0e45f21b3c115046e019c6a781a51c8a30a211bcc29006e08dc0e1cd111852353c0e18d7c846f344461481b3006e069408a804d021635a415d82b100ca32041108cc9042201bc4a4870d01da030c03c8c5c838706cc5b58cc8834b14fc61441158012042c6b480ed022a36340858d69045634cc2ad81a51a9e0fec6ce8237005e01146148ceb073606f41b3833d078e070a1b3c10b1ad208ac6998f330fa61d6a11bc1151b1a042c6b481a51a9e0fec6ce8583065608ac699855b023e046c09080b11a4e00b41fe81e31a22055c6408ceb00b2085c02181b118e908ae02383e11f95069608a8d8d021635a40e183e11a660e040858d6903860f8469983c7022a3634614855b0b0e00dc0d2833c83870aec154811b024202cc05b80450405069602a8789031b3e6486941159852042c6b480091c3634cc01b818d034a34440d981151a2206cc0858d691c3634cc15d82b107fa0fec6408d9d0456085c29f8aa8834b06340858d6905760ac42cd81a51e8e06342cd8159021635a40048e1b1a66353c1c180ed038606e467581e58ae2170a0e1c2bb023e0aa408d812110ce00b40228203085602da0c6c18d038a34420c6c009194e063467581ab021635a402981c30f121e143f191831b39070e0858d691c3634cc2b48cf4831b06ac0858d691c3634cc01b811f0242055c02281c3005a3444195811580a6353c1c1900c821730a429881210216317466e804702360aec1b382a9040602e41e38ceb03722634640804f006a0ca45fe8115056201bc387870d0e221d4c3c287690f5216446a784251a4e34441108fc9204a08446c68525031a08dc11a83a702ce08ec16382ef03ca27143bb84cd0e66049a693c11f02420564033802c8b230d9c675803503722634640804f00de1c347cc8f771f8201cc2498d110b22367423a8da51b5209fc7034cdd86ce33ac6998569008626346408c29072a013c66e806f0e1e3ccc6538cf59dd235f266ec367037233aa3fdc2030ff533562b48043199b3ec47ca4c7598ea3e524c6c3670216317420d82bb0552080c07387fb8982046c2578121016e02c402383ea86cf042c62e811f0242055c02283671a2226343fd8f6b005a34cc1958d4f185200dc81047fb98520d9c68887fb1a9e26340d99022944302f420847fb999201946408c29009a26341b38d1105760ac408e8a21044208440d98a1d15520dc4556810f0ff52886640898d06ce34440d581c71b1a1e543ae8ffd00de00cc653498d8a6230a21b3c41b098212dc1b3806319e9220601b8267194e3684823856486cf042c62e804502ae106c260811f096e0484016832b0822042c62e8121008a106c25784c1023e3dac1f580e71f95042e0458ccd1902337466a8c29036622046148ccd1902106c0458d271b1a0024018805300de1c347cc87850e1e054426084af01160fc408d811d00ca353c66483230b263d941b381c7021e042c510898d011e1bd2693cc290062014c037870f1e6622046668c8108361304257808b07e2047c09085ab1f1a34cc7b58e5d00ca0ed2440cc2919d622046c683a1037a349c688805321e5349e6668c810116018c0044881999a3204045888119ab3444031803a910333ac4408d3319ba30a40d78cd499bb30a40458cdc99ab30a4029856f0062106c26084af01160fc4037870d1f32349c66a83589a4f0e9c7988d4e910330a401888809a3f06bc0374ccd999a30a267cc54106b1333605e841b0982022c25b8ccd007633d60338410999b34440d9808b199a337620d84c1095e0fc41c483a1072a353c6c68d330ade431c66ac0130011333603c804f1a22332401890d919631c3410880c28a630e7c6be40c382a241f43c28191031a030c29881070ddd32ae27d813298d734440db8d8c9883155c0db85b0967f16b47948f8c902b2cfc08d811d102a03ac6204815967e205401d806519e9319e6a98ccd1a2a2dac6c04c5789b20b5c3594c4d8366347a618cefd06312cfe59f811b023a30c4620c435029930c621c8b3e9817019c8614bff9dea23f259fc81516852c5608d811d0299205640a86310c66046c25b84af023a148c077814c902b00ec317863300ca018c31b8819076a2c5440a8924903306cc0df8d0c902b18cc586803a811b2cfc318803b009a046c08e814d062e0a4c48f863718ce046c47a8819102a00c4035870f0e221da45ff89270bee246c04686f501f232c25ffc09304712d0e26084b708292cfe25784b70c62148a2f0c5e119692c3606780ee8f97084454a476b8712434231bc03b009a004c15d82a917fe18dc60180630f962cfc1038c2903de1dac60882bb0562) (ReplayFast.packedGroup 6 0x134697806d04160cac69380451946339c2b480751af21c3c7998ee884170134697803700da002408d81211a9601541058ce703fa011405c83c70675082e0268d2f194615a402a803700da01bc3878f3302e342a46bc4073809a34bc2b4803700da046c090806f19aa1c3c0f18f331ce602e2026c06d0012047c08d81210652011c1f48e2f01723f2c0f181fd19ce00d41058d0d02b2349c0168d4b009a018c0378c7d198a1c3c38687531f323e5403987c90ace36446cc888f02e1082e01a805300de1c3c38687530f0a3e543f185251b221f3c63e80e908160ed20e1c5752115069602987f4833701b480b806d0b6905a62c485b0822b405c3ad40c3805e3f02046c06d001200ec026808d0186018c0cd811502d206946248d01196e00c42c3806f0e1a3e642948d08834b01b401d80c300c6066c004808d022a05a40e1803b009a01b4037870d0f0a0fd4109803b00da018c63341698076013462c8d0d1b2200c46b6411582d2069408a8d4a834b0e3c0d2419b8336070e0188b48833700ec04680c300c600243188d5b033604548108d0c834b0e846a1837b0736042c691419b8b0e0e3c0368fc082e340b46ca4169822a352c62783a11a8618cc6a34115871e0e346bc40c3811a338c0469085011f18cc004408d807601b4004806700ca023c0e480c301de02345a140c38076019c04781c90562019415d8221009a004c036800907f605a40618d0d19a2312408a8cfc82d30e940b840c3807601340618d9119de318469b8115873643ca061cc451f6e00ec02687e30eba3ff40378169042e2a54389839b1181023e01d806500ce0134004808f07f6063403680c3022a321463e8c6d205231c208ac1150e1a3ff43c287d703361e543068d908337343468a875b19f906361d2810a818701b4004837b0216369c0b480c3073633f465c87950eba3ff438e40c382d2369c62c8cc51a1a22fc061416998fa0e6c638408f8076019c0478065009a05a40c68c7d074231da0c6c06d031a0e8465f8c531a0a00c41b3418d98b2331468688bf0062030e03c80c282d30194033804d00da05a462c8cc518fa343445f842482d301b4026806700ca063426084b702d210520c6cc77197e314c6828115006201e46584169804200242e485770046167c2a9806500ce0134036816918da31a461e8589006201bc3868ffd0f0a1f5c7fb85b1191615643288c8882d3019c026806d022a1c3c3868f330e361e147e48c49006201e47c68cfd001215dc009893f012a0f1c1b68e5c822b01bc86c8b4882170f7c72e408f80760194033806d011e22fc441810b00ca0db41fd80ef1249042e44183a107f634141088c76811f0ac401d80650576019c110804d0236047448e8a1d134e03bc219842d086e0dd420d8e5d15522aac5578aad1b4e135c27a84990a261ef439a84f509ae2474035870d028e41f455382c905e6049c8a3808f018901b600481ab0216045440c816900e200ec03381ab021604540b4807100762064031806c82d306fc0dc8ce680db045426084b700da106208ac10b035618dc612807103763032036c5c9021606ac15b84bd103206fc0dc8d4b18fa3314673832300aa15dc038803b18b2008c009803100f23ed40c1818104ce078c651865b01e61eac10680c50e423fcc38d86f50f321c44449853321a601b41e38d2f06f63972085c115035615ac08580710076004c0c184b7056212f431790190c76205436d82870d3a0dc424641158c76042c0d580710c6e04542cd8c4c822b042c0d580710076004c858856b0306008c0ab82b7097a099c32d911080e30114038410b82c606e410540eb898212dc3d78414801b003408940718aee07f40c0406987c63f2a004cc291afa042c6a7805501d634cc0048ceb008601a41bd84b7097a33242468115037201c208ac069021603ac1d98d4f1a660024675856900860dec15484af0e1e1c347998f9920560cfc14185291b4211646d2858d0ada19448098d9d0ce61b3c79a410b994e0024675810b1ad201a41d48d8d037a35f40758d3306f61c54027816880130454009804500110456034837b022a36340858d691afa0ea46a78c2900aa063465380eb1a66117425e84af08d615c415486fb1b4a194433986411e6906360858d6900d204546c68c290752353c02a80eb1a6600dc6be837b1b42411c8154115985203ac69985ab02ae01a41bd811f024204546a7832b1a4e00b46be8c6b009a1c546534115837e161c02a80eb1a6600dc034837b203a0154075818d1a6503ae0858d6901d63174076822a81d7042c6b4806918520eac6c681bf021635a40348c2900620e946a78055075636342c3837b1f4501a608a80690336320403280ea833733240d28d33022a004c0858d69033630a401a803119d631742be87e68337070c0d5819b1a2206946998115009a004c0858d69185208dc62e836780f20844061c0c30a5908de70d87e70afa07220e1cc29017a066c68881a51a660454009810b1ad20aec15482b1044206cc108891d01da081c84e8eed1529066e034811500ce03ae6a78c29071a35f2034c1a51a660454009810b1ad20aec154811d046e30a4034806300ce32046a78cc901d603b41038c5d0062436403c870f0e1a3e640e1819703362904519822f028e29a20e1ca9b213a3bb20cdc323009a066c37a85331f81))))) (q (q (q (ReplayFast.packedGroup 6 0x31d42a94c81823614241dd84e91892103a63ec2b5044531de1a183ee98eb16f43234c7181b200b2622c2b5054e0aec62240d781ae00b232dc2470cb531b61888f4498d70f042e94c69848a00b2449c4e10686224c2344c678ffa3bec0994c61825a3176038826894831a4c5204c598cae1a7a629c4b9081d313e1118c3d044d31362d1869e98931aa47bc84c30b46195c243869e988b3c6484682c094c30bcc1778a60985b0bc46164c4180c61c7a61ec063207d30e630d8509061a445436e4c3586ba0eda616c2ef165530a612382c098330ca419583ac982b14f429c869e9823091c1344881910209a25b5c2c11e3207642a9494b865a252a12ec2df16d5070e16f86a9062218740ea8f2721ee080c12e81c31e1212dc36e4c0d808e0d72603c34307d5300e04281e097fb05d41024b6b84062d2612e82c09687143418986dc955718a42a94a418d1a154a519c1d9077927161778f04934f1c2418c498d8c3a1704323496189f204ca4a7c2f3026524fe2138f88923f109c66f48f589d223d2487c623077923d617280af0259230617280af1e2d0c2e18582c0917f07642e94895821e13e4098489389720faa447c6fb076d220e1a1846e91030ad410448798c22185c2a948298862192a40cc5030829205616f81770ff3075410146138c2618642a947e78d4a3df2212c4ff0849061e1d181868f9f162462047c98596458a3d8c38d10f11ebe1c98fda8f570e0483b45318af214c23ccc5832085159e2ac872c811f159c047471d80661c723cac1bb21bd1e1e1c490c08ecf06f468d475f80a64372390c041215109060aa824087730c941dc46f9864a1be231bc2d30c6d163627d858c84a70bec129453389fe14ca38dc4ff09050f7e16b83de875313741d44715808643520bfc57b02fd1c4e268910c8e230e64815456580821592386c1b51f91017e02f87c88a5b142c296470b8656349a37dc04921391bd60338e588cfb01247b14655901213ec2c6867f091d18de26b916c8c67135c18c8f1322d9183627d87fd1df620240998591842a44922c6c3010d91094e27b82528a7f140418686d88a670eec21484148a630d54274914c8a5b0c3c07181368a5713cc28a452581a6085a249c4f1099a1452241c4dd0852148a21bc4830261109621a84150956148a1fac079007230e21f3c0bd02650f9628a8f7b0d910f8e1848e868177186c05d43df89b2049a1d5c5f7040d0ea61dd842907e10d9e093873d100e1aca11ac23508290cee274812c856f1c2c09942378856337a11acfd900ca103a10fc3110c3a1b5a10bc3131ff1082e1ed83e50985070e0e0871e833700dc8c0419180a60fd20c3c55b20aa40aa0b8c4e1077642ba0b1c11f0242085a047c25702cd01b63d8819080d3109c33e404d809a0024034808f0f0d0136026808f183a01a46018c210c6e01b40048c25073a058c60c83b500b6161c7178fbb206230520b1c04d1842023c60e8c25073a01a4601863700da002408d81210656058c6938c1104223e9c7e48c150eb20fa43b480b903c608d20b1cc21183a30941ce86370026011c60a8c071f4e11746088fcf0b0a160c61a8c2d0c3e09fc7ea408f801218f40268069184218dc0368009184a023c616858302c630640e183e71829058e26084b7223901a602686370012058c009817101d201a20b8c04d02c6019460c8c2100c630440368009183a0e1484d8c8c82c70134610863700da04740c38fd9041a082c60e8163182214ac60c838502e1058e10581870336058a105c187009a308431b806d0012046c1f1806907fa08ac05b802f008a306460a81e3180e30341bf90a282c701346168c210c6e01b400484c1096e3074207832b1a4e00bc0238045182a301c606839108ba15a419f8f330fa61d6c0b14187809a039c31b40c38ad2010c061416382c630920b8c06102e1030e2b28257215501d602185691f2901ce2fb80b2809b002426084b7009a253c0268009098212dc039803b00ca18bc0c3841480e70cac0398d270186019403a40c38012013431784c1096e105400480730185066e090811d043e018c072402380463efa0c3c0090c7a0132039c009009a01cc0c384c1096e22520c3c0090c5e01320b8c5930ebd01ce009803b009a002426084b700e6061c31e862f082a01d6073852a80e70134004863d009a05c403984bd095e004c01d804708d601b400482bb02360ac40e2862f08e6302c1139099125223d4080828b123d01ce0398013007601146488047193215a4017804d00da0024260811b096e01d43878f330ea643547ca83c703c618bc04680b682e301cc009803b008a011c017806d19fa3254668856900ea1c3c79990a91a110236073841480e7004c01d8047009a002431e8766809b0024046804d06f638bc3fc804d011a00241bd8e2f00e634ba061c0ed00d101ce1cc8d78809b01b40cd820b1a1a05c46a5804d0b26030a026c19b04163434029808d009a34bc01b806d001201cc0378ce70e1e15dc0fe81851e66099c65185651b2905c60cd820b1a1a014c046804d1a5e00dc0368009023604840b8801300ca01cc63e806f19ce1c3c38681fd1e661e1405c9025078e401a0b8c32b0336023408f812102e2339c10bc157008a00b20b8c08d0416066c686806d00a60134697803700de1c3c799856902e2328a105c19b011a) (ReplayFast.packedGroup 6 0x448c18c496d92da2afe24b8bae95772c048a88abb157e451c50f5151a29a240a580d15122b22be45809147146145668a68904a2a308cc4af896d121a451e27c82f9228d05ee0bd82690af2012a6d7c1e10a7606060c08dae945b453450eca2d143a08bc50d4a2d846208cc516514d89ea0bcc8a3512788d612e420c481f8366207a880ccd118e124ce3be84a0923b440449982331239448e16391218596250a88ec98712f21efc4a051118dca25ba886cae705aa2cea880c22f0462246a87fc22d126d32fe4048efb03aa0c2465f502fa0ee40bc44a50fb8776029c2168f6c82fb1bec890817d07dd43de2718f870d814326216900099330b5c39a8eff07be326404590c8a1e7065406a822084ef0b0413b8220a1db15ec33a50e589ca4562870d0d121c2154a095c12b07d63f5a0c2c67d030a15dc1f550e389ca11aa870c0230052039286fc40b07fe0eb286ec2a30d8109d617c82749343045c08c89a0a1b7139417280a90259096e11d825a8cab140c32a50d985961aca86ac0471fad09c622884c2841f083c13847ff8b461ffa869c16f040919e62bc867884b70b3c12d9076a1a3009c01080e4a1971b3c5198a40a193175410250c78a12154c52086270db9430e34a900aa13b0c0c16d909c84b308ec12c4e55894e3952860c19506123c9a7f0c2f51fc142f678486caa05b40b45ca50bb8d56093416050b9804a005c05950b79df6202465f50ad86d20ed2855d0771e461c4a784c2d710213c1e78485de84b7040412d42558ffa1ccc1678f0704aa398a854c43b0b821932853c6510d3542962cc8552a147139c2f982369f43139c2f983bb1f413e8e36f80ba8dff19448a8869a8ba3187c89c427381163e8a10ec21d0ba103f633f827281f303e407e86fea13f01140c1c571030542760ea8f21101a1d0465f50998ae2081263bc43b18ed4236281900aa0f315bc2374ecd8c3e3b3283bc2cf09a60404092480389b20404401506b8f0241a617783189e430b5c26c87351dfe3c8265fc301197d39ce0ea8e72912b0be444a50538a7219d2739ce730c5a3c9a790c3df1e421aca828c73502491cde024909e84eb043c27c827521fe04c212dc73704b5396626c82d71cb20f7a825c2070406411e02290b6a083009c00c80b2a0630cbc1948468a05b1a1c5f84fa59f4a1dfa555c623155540ae00e8013016940a627d830102614096171866f09c61b12655c3011955408e218862aa03b13841f984b908e1404e30f913ca01f30a42a9500d86d235a62818d68a013180c05e8224a00f449c11245438a96150c34f4ff986863d027f9c5a50d3d3f8640886ca9fb7056c0ac82229f97036c7e54fd9833208927e5c22522ae0674016426d85f613ec2c6826d026130a63558c289f93089c11085a1207d3da62708f688ba302142e84fbf89d20b848a54fb78c361052414c5c11051234e22984c291a32344469802c9f67115c0d34fb18a12186c1dd842b04690c2e121830a9e9f0eec7a741e983d20a827d3c4e70be61b127d2c8090b193e8e2ea842b21593e8666f83eb1f1b011c7ee4f7d89c20faa7bbc5a30d353d8e1838ca69ebb169434d4e598e7a39627a2c3071e89021e25f80870782438a7adc5730ada190a7a7c57907d53d2625d84ad08d53d163728ca68ff317d43fc4e1b8b2a386a79ccf13063110de27c84369e5f16e43234f098fba1f5277ec50b1e1d098615a826104053be635382df04ba080c25782670d893bc61ae90eb008e08026c0c2df02ea3602310c5090db61b643108a409ddb0b7c33685fb0d7d3bae30191249dd30b5c7834ed986d6104a766c42b0c913a9e8898c6b0aa53a1e0a682df19610f9e27c83e69ce718b473085a5189d36561808d949b33022c6cc436785ae13641b34e59900e1ad2039c07304011b4634f86d121ad391632086350825386e2cb86dc9c0f3e3c7ec82069bff0da46e6c503081d371615a82009b5f19cc1344d5b9ab637326d4c50318a5369e2cb869a9b4b115c2614da188be0fd266ec4f90602094c0878cdc9b3b142c63881369b331c1c1ef46cd8cfe1b326cac1d504423c9c05e860319563be48924d9188be1ac26c6c1d51a7d20562f888149a7f0c3c69f4d81815208026bec4e5025935d6281830d0d2a351a6b6c4d507aa1aca057c0af09d2337a6b4cf810919068e0d18e5f0921356e6e281b11bf9354e27091009a9f080415a82689a970b2c3584d478c361b726a1c1d505c617d43628267040534fe30f8f4899eb180c67a4d378b46154a699c4c10ba534be33f86030d9934ae2fb82048c570dac1d743778c5600b406d83769a4f1b148a98d2383ba31aa629cc530919346e1e086210ba534561b483ae9a231ae478791529a1b3c3c7bf4d09862218a411185a516853416337888284130abc1044d01a0920fba653c61b194d33f6284913c8d8717cc3614cf5817a44f2677c3a7082533ae284861b0469339e023846a9023269c4084ce386d2104a1b8c3710921320630e842b1901337677c813099a309148784cc982ba31a2662c2f51e0932fe8928f4f195532e6296814c98db18b46364cb78d5a07641604cb1815e0cea653c5090db531c606f8c709947112c7f24c9989b21aca06ec2fd0265036e07080da81af037406b4c95834243ea648c4b3117d3236255812c991705d47e64c899fb2004c7eb4c85a226)) (q (ReplayFast.packedGroup 6 0x186c5a18313023a090c284894b010a1aa4287904105be3c6484c83690d221a2c7778c84a1330c4c354811d05be3c6430d8b430dbe13b4284894b0a86305484c82df0c362d0c189850922221a7c70d8c80a223091c32883af21d609a284cc4030ffd410630d850920820da46ff84b90919410612180e30c362d0c2a186df182a180432386e5196f17040634c898ae24062121c6e5010a090c7aa496da29a458a121c61b0a120c3436e86930d1a090c4a58085023a322405b8fcd20820b7c65b8175222629044b682689913047430d8509061a1b74349868d0486252c3548c8905be32dc78c9113148242643234c8981c6322287fc22f128102160a080849257132c6a54921924222544954c89a22231264a081c3845e2542042c2e1010a1b94284861b038644f42728d7d0516046c36f8295189210c431f90d5191243fc10182b5055e09a436e86711fde433c2d19126a1ff40ac0638e610e3e0892644c5090d5231a622590af07ee1232624c2e1052a142430d913d02361aa42728f0f1afa105420984b907863f9423586710cd2011c8248359016a191c76c83690baa07e48898c4d05da20943e4883683870b8404281390dca35f407380bd09ca0a2c08d86df052a31a46588c49083618fc0e19159228e322286ace5d04ce11ba624c2e11962436c6be80e709ca046c30d85091892435477784b91fca11ac338866906b20ed431d85b903864382634c0bd0dbe1b9430d8c6921aa106c2158fd7008e11bc32e90ff22b329c45c084f505f204cc77d87bb0a2e132c2648ba6a1ff43fc8a3d17312f7132c264897aa1ff28ec54784cb22b143562848c49081d31a625c83bb21aa11aa624c5090806312411a4c4d8dba30a462640858282021248ecf19034731a41604085852a021430d891d2212068c37290ff08622cc6598911ca1ff104c8b48f1186d232368b5897c923b142430d8085227a0a2c1708e731cc2247411241a3852a021430d81a322121b944b78b3192a208c44964947a2da25420d1c5090c36021489e828b05c2068c7308225052a2476239871f083240ac64641a39e22106c36f85090c36021489e828b02721b940d140c7923a251c87f80c6834712843dd8efb17b60a54598891d12be322444a9147128e068c73ec215042239f28a3cac321fe2cd2788c61b010a0a2c7889121852a401a788c2951ce72474888496d8ada191a042c08511ea25b25a7c4ab081d25b6042828b12da0c4414a8e7292db05044b64b47969e10745a34d8184621f24524496d8dbe2f6c05e828b02721b944b6841b08620a54598911d22e63222598cc891533451c589496d8c36142454c86d3166225b420784b9092a45a24b6cb31010a2a641578d8105da04e437286df05c2186c201806519d6381c0968f110baa18ec781912112da37fc88e516d846224ba8b4c50f212d44863e483b7224136be543849715012cc654c82ed02721b9436f8bdb1b5d2a66284861b129604e437286df17b6021414582e102361b7454c840f09722cc48b4848d12da0bcc070c2f101c145a609c86e505160a5405e8c89228f45347c7c2fd05f22ca2598c5090c361b7c08d82e10516021409c86e512961b7454c840f097212ac0968b31048e0ad45ed86a91f1e123412e829512da175431d87c919024486570823122d13e3e09c86e51b5f02f458982951913241c486823112052cc636e86a9058207e40fa864704d2123470d8fee953343442d180651f1e381c6149112947f08b459d87bf166128b6516833b943e28fc1168a30810b050404286d306220bb415680bd051604e417086df0dca186c284833b191204b46d78bdb083610c454c911d22e645ba6d7c4ab17b602f4207806501ca00548ba853d0a9618046d78a99223a45b4117916895332c4c890895f153228fa890c905045e241a6d7c64717b637fc2e08daf12da3ec48a3912106313ec63bf87811df63bfc7d8917789ea04ca6d7ca2d1b5d45d62548295091e060429c83790b7a191c78183b6a2e713d417982b6a2df45ac4895163920a08cc481511d975e126c5ce4fb194fa28ec3df8a8e9b5f243458982f912bd320649b8403076902160a0808495770bcc618813295330bdc589890c947b08bc51d40c7818e2a62070c2ef14790216170813905161b9404282b5048e186c28486dd0dbe0a5462082230676322409684ab01c224dc8889169126e08bc8b64937886237fc626840e81c32f6c05e80e1145a251a19dcfb10675038605e8bdb01c228b449b40e1945a031e1168922810b186c28486dd05c21aa408d8f1905161b7c1608085052a031c55d8c8101c23f5c09684a901ee00b42a7854722ce1a7a55dcdaf0a960782063c6df05c2142414a813902361aa41608085017a0a2c37280131f7e0394063841b08620ff45ed911d008a04b4254848d157625b40bd85170f761f0c77d8709228e253c51d511d97b609a432e911d22c645b68b5893ca2c745648b5896aa2b3451c16387810f063bfc3be915897b7132c26484c717b54566358851709ea2a3a88ec4a10f7a3bfc88e5147858e0c6483482f3121505ee27a84f1150d031e30d85090dba0a2c09c82e10dbe1b940bd804504d2031c32886730ada394a0bdc2e10236006c30d85090dba1aa4160812d0956131420785a302f631143458abb12da24b41198a3b09ea0bcc0998efb0efe) (ReplayFast.packedGroup 6 0x90c21c850905860eec20786df227a039c60a863b052a186c21c8509227a0eec20780e7182a033c01d8c75051606022a0c4cb099a131c50541818bee186c28483bb081e44f435483b7111e457478185430dba0ab415182690ca60602161c295058514965d28b030c6e27aa1fcc8c909362372161c5410586186c121843908260fe411285250a1210541e184c11296021436f86e501de195c32385d500e227e416f8a29143a1b74176822517b6287c88e8a2d0f9208c45ac4a1f844a399c5168a1f154e39f454c4a2d8f922b8250ec5f10dbe1b4c2d18c0c93f3186c32380710baa022c1fc8bdb0172004c7398a2d223a451450e84f505e60c643e487810f061cd43be81270a2e27e420e8a02945b399c49b8e7d154a2a9c6298ab28caf022c5ed863b0b32170c497828b22da44748a28a1d09ea0bcc18c87810f061cd43be81270a2e19464fb841d14010b0e30d82430872150416185c10ca203ba161c24308721504077861b058619463238a2d076d0b0e12184390a8203bc30d850905861b7418682ed055e0a8c156841306da3de475d8b4306d210541e184b90dbe252c04286e50c76194432b8c85128e022c5ed916e928f0b241658a148ca3194432bc20302ea055c843465197b6458c4a342c38da6090c21c8541010a1b7c37280ef0276022c30d841306d20db476c8509082a0f0c2608bdb12960a2c8038c950d3e091c328865704d20b0c16f916d22df32148b7831905e22ac28b7c77f0f023bec39a81271b5e283c44a89e0a2db24dc8b1ce7d15632ac459c823315e1150614a8540a1771cd431b4fe9947608bc5234ef19d563afc1c78de69d77142464a908f061a1b7262cc6a91ce6150a3cfc2df1d75195e2a88045017200b416f81f52175150e0d385a3213231622a0c2430872186c3cf86470cae2d1c2ea804d0196033c06a80d30a12252c04286df0dca039c2a1840f1dde12e42a0860105be28a464a8ef08a8315042bb8fe89de3186c12184390a121b9436f808501a6035406780cb0f3e195c0738543081e12e477786470baa01344a586a90c020b7c77885450a9216a433986d31a9e068e16f81f702ea068a778c2df0baa013436f8c0d055e1b4c10081572226099c32d4d818f922a3a606c2df0d521b7478c8f372226091c61481f704d128a6354830d1e3230e22a1c50f0c36191c05e84ed0a121aa473985430dba0bb45144b478aea0d52514c5d517b628a488e87c9151e2b848b98231168d28a65ed8a9914e23604514465784861e7c042850f0cad28b62ba8c0c94531f24514465788721b7c27683b50c36191c2ea804d0dbe1424354840306d2069c32b86dd05460abc1db857506ba3bc400b86010a96115a3cfc2430c3610e404286df0dca18ec3cf8a2ca2b30ab415182689f631dfc77d81331b5d28b673280cb019e035406980bd0a1e13b4284894b0d52039c01d8fb1081e12e451685410ae23fa60258945005928b65ed85c31c360a8c15782ed040e251c516911c9f63166471d81a70b86114c2a08571009600b23cfc63b04861b7c30d8439010a1b942dc85bd0f3e035406980bd01ce45641028509081e12e47778bdb12960ebc1ae80190aa60a2c7f48937190a451450e82f31f620c627f4c68b1fd1456687583ae926f2a6419dca1d06751e7e1b484030486035406785bd0c76034c05e850f010a1b7c2768bdb0a12186c21c894b0dca1aa4073803b034e1e7c10291590caf186c2848657051624da3cfc50f09da2f6c0ab879f2162005c22b865722b31b741768947190a28b67d891450631251e5898a2c8f3f0b7c10382af03b21ffc36e42438dca021412182171ea90fe689384728487090c1fc80850dbe10ac320863f0862106c372861b0f3e0a544a34f0f8ab645c24a3c50f029a2d0c06f80e3211e3c3c05b8fcd02ea2cc42508e670f861c244a38ac29e1f143c0a680e30d5213b428484c31e1e0c4c8ac82df040a3c640ba8c7108a645a425087c30e1225bc4a3c951128e0bc41658318a2b3143c8a3c14d01c6031a8a2c2c9058e0b2c4e0473f8e7e04c2121c2430a1e021437282170299449e6ba86f4969313d48a281309223244404988f284c7098c5a45111883a249a733ce67222206c40de8dc6a22336fc0db8e489ccf399c6f881af1cf1432e2bc867291030b7c023888084871b9404282431ea939ce30d85091aea0c341bc86930db932de15a82a704d1090e30d850904860eec2078b430b4632dc1b48e73212617dc820892f85be24ba739c29501c639ca65bc61b0a12090c1dd840f1686168c189811d00ca252c354837918ea32dc16f85f71e323054865869f189a091c32881f504d132de30d82430a120eec20780651686168c1bc80e3023a1b94354828b0d3e195c65b863b04160eda65bccb70c8d321655f8bb698eb17bc63a4c158c8e0fbc2e0904884871b9404282431ea9150e03285a3007642641bc42438a1e021436f84ed0a12186c4a586a9023a0c4c5a1854305be3c6412186910d1642648898eef0c8e154c497c5710ada3aea121cc850486038c30d8b430dbe1b944974945848a03da497cc15052a406432385d512de251411882f10f9224ba4a2c94512a6314e17787c88a87321428482430c362d0c08e850f010a1b7c27686a90a86314c84cc487034d150e1898b430a86305430086471c36410614a85c2990b))) (q (q (ReplayFast.packedGroup 6 0x22fc2a18081209e02ca2a1c2df040e42cc15782bb03b2150c77e90e0917f0b7c194835d0776103c25b8543055e080c0ab8ea691370b7c37286c50cda02bc44d426185be0982447c43102560ed4043888f1fba10c409586e50c7616f448f889b86ba0eba447c087086204ac042850f111e0ec421881430dda0a74323488f8b72021c218812b21620b84372812d1fae0eec6ff828b187a45a4121892c860b2fcc24b8bec810f04ac21883b5010e05d416f850f010a04ac21886e50c7616e410181d90609021e0958431010e0ed2442c919229a25ca043c50f010a04ac21886e50c7616e42de80871a460c1643882d9863e1bb2043c01900361b94161811d0a16103c7778553048e21c437682d9060a021a438c019003621b61718861a2a61b12372c4a7169d1b4654b8aa3153e337450d440989e60f9213ac87310da212c66e886082570a4c13a812b0862021428786ed0812191c2f685f31869102628780850dda1a841b584310c7616f482480650806195c7e6803b05c60cac287814d026a038c06c8f19199200b407b84550a86031a13ac29306d210242018431010a143c37682e30da2191c2ea85f50d761adc0268275111e09a2369c927124613248a846d18a1e0214376812b06d618ec195850f029a04d40718551018d195e27383ea8aa300640ba8ef903b2454c3cf4275848a09d214ec5ed0be60d7213ac2b9048e3692095c36906d610242018431010a143c170832b028604ac3238275076e15d4781835d07d204b214dc4eb0bea17cc7eb812c84eb050c00c86ed05c2455427586b7048e3182095c2e1065618ec8248217002e04aa121c2431b8e06b46df4243837206cc724412b85c21bb410b84eb0d8a00ac0969153117e04aa10bc11b0dda07e427591330d8907e608d86ed0d4213ac26141a3a28a221a042c2950109062620e897883030d6400c855282cb12647ff40858c36142410b8439010a105425584b9082606040b281890c8e11ac71780ee8313166436885c282cb1b9436f8181042e021430d85090872105426084131db212e4255836902ca191c1e0913d22ca18044a5855122160b7c2ea80ef08da07e43348c4d1d4e0bb445987c910e208c444d4165a09211aa070c0a30059021636f80850c36085c21c850902ca103c1dd8181034612e425584c11dde090c06a80d31296191c8b286010aa2191c2ea8a1d05be1b7c05e86e501ce080415786dd0cfe435c0c480e114e20be45c040e18cae03820c4ca0b110a13d409986570da61d0c5618b81053a1dd413a81891669059610b80e7042e10e430d82430c8e1b9436f80850302068c0678e730d5214244a580cb0baa013414d81650be2179c16f894704020ad4157815b04d21b743348d36928f060410b84390c36068c12180cf0c8e1aa4284894b01961754026829b21a922166c08a70853713840b89001034e0de41a8844f20ad059606a80cf01a602f4284816506f2112c2ea8a0b091e19fc442829b053a45148868a71158613d40998743045a1dd40c48af8910b0cec36982f31f1d1b4e27a81330e823bec77f877f0f761acc18c8517173e10745d341658a720592121c1a30c36085c21c80d501a614240c080850dbe1b9431d8243081e12e425583bb0da228742e18e1b05460abc1768203017a0cec27a81330cae15363a084678e6a1492121c5992092170c338846e8347085c21c81a3076a16e40c0861b042e10e428481a3081e1b4431d86df010a12ac25c8eef01aa034c05e894b0dca039c23686690aa6055c102848d07761424145869f0dba0bb450f41a386d6085c06580cf0a12186c21c894b03021aa412183b706860d241a588850baa013423386df01ce068c300854d19a200b20d1c2df1a9e175402686a902ae068c88982ad0da63d62442c61b1109119e2338465034d090e0c082170c76021436f86e50485195e27a89471575090e2de861b0872035406980bd0a12252c0738657209211bc334836b0a120a2c1338243040a1b7415782ed18d6154c50fc33b22ee1d0477d8eff0efe287c43e8a3f10c5287e4a38318842f0214372850f042e053250ece5d08d5282e26584cd0992280a482c905046624324fcc2ad1eb125a60318eba8da312ac25c86710ade11a2161c0150026039210bc217058619040c086e507fa10c421586d091bb081406346d18c362d0c29680df211e142486a835321ae25a21a9ce6712590b0e10b861b0a121b94042818105860d4c20783bb09721b4406f80e31d76237472e848d13f225a64b48949929224924b4c499130525264b48231129127e6733892522223bc246ec40f095612e423543538c36037c071850912962d0c189811d0d52168c62c837909c21a2c86a88dd08ce0d4c67c910086a700641a98553018e179c44048dd99a20474237867104be09942a18f19016e012c6ce46d18a120c4c70d85c30ce241e2161c2c30301154616f8a288a870b7c5b542c38a12186c4a58b4305160b0c1db8c810696154488042c38c3614242dc8243081e1b4425c84ab0cd211b2121c36920923fbc2374181852a090c284861b058644f407380cf08720eec207818122321b7c04280d30dca195c2fb861b0a120eec2078e730a8244f405e894b126e44741fc91450a860dcc2f284510d16123a2a1c37902f6168c36e82ed0a85195e68086468a873ec418c41818c36) (ReplayFast.packedGroup 6 0x191c72a831f0b32021428786ed153e0a547fd40b5810e02142188ed90c8e170409a8265016a129c18f80eb02b22192075c32b0a1e1bb469380c6816b04d412f82650862191c2e0808706da0da407580e3010a143c20a84ab03c21bb405a8ff483c30f0c1e084bf063a0a1c160900703c104d604380850a1e07e4253813483bf077c2e941f9886202142878415095604d654f82d881c707e4071813505be18c420286110c2e187c31c86350c06142c08e8087010a143c18f86a10dda151c40d829b1a221314670879f10c205ac83682ed1662223c49881890fcd07e607181350c62184430b86390c6a021c042850f076e0ed420082df080a142c18f86ed03f22aec18548819102252256ccad91592125c5654ad98936126456c40af815e0d5a20cc55303b23a9a071c135010a143c071813d08312d3e4a4891d0701247e2fa82df0c82166420a840509560f0414d4419826a143c04286ed0bea021c28582df123e10642558a9f04ce080c157906c8703374c1c08df0923f247c0438b4f0c8214b4430829516d72cc4496888f911e37c40da8dc6969f04d408e850b0a1e1a8404286ed010e10541e085f509562a7c2fa82df0c8e10142cc8d10923f021c285913d026a021428784311db2105425584bf07820f0c09e82df0a16047437685f5053621c448f813901652c1629c8378960312e4255846c957710c428586ed204a19bc2718631082a12e42364ab3a00e031a14ec3b705c60a74875801918224552553c2d302492a7e17186c4924f43d43dd487589e6443a432c225018d21868138e5e85370b8c14d42178dda0b8c0fc802b042d206e17186110c2e0eec2738fa70cae3d3c4389066826b0c7c14a81348537344436241358a5a031a05ad13d0c82105420983c10786166443880b4810f021409a80870a1e0a6a043c13d0a1e02140438631026a40943764135863e04d22a8c865153221d2202c157124d0d4e16f82031916081a185c2df06520c2c7d38267124e454a185c32905be43ac1018fd1055e154209ac30b05be021c20686110c2e101430f8631010a143c09a90d103f2053209ac135023a0c2c16f8087081a184430b840b0c7218d431880850a1e1bb43508ef91e320ed414a8d111f4e3dcc15a850f0dda0b7c206840b0d8a1e7c254817501ee1234638916903120d4c40d41f983f21bb2197c4eb0d8907e60fc84eb065e2182185c087043a187c31880850a1e0c7c185814d01be1bb2185c135023a0c7c043821d0c3e18d4042850f0dda1a84171830b04c642440e480c695330bd43f34a3f896a12fc2074a299cba11ba50ec4cb099a28524b6c2d71609251e1708d7c923f055c0ad820081c7151c09e86ec810f021c042850f01c60a6a3cac3a10f290a6e18f814d05361bb2319c39b1d250c2e08e830a8a9f0b4c31940e3810e0214287831f01c61bb42a3c5f52049038e18f80e3052a031a14dc2e11afa4094337829b008e11ba0d0ce67123e379c7498ebf0736252206cc32f0a9e151c50e4087863e036416f8087010a143c37685f503420eec21584e71f4e195c1f8866d008e419a06fc28b062a037a1a9ce750366379a0d0c50f128e053406c82df010a1bb427580870bea1b1433682950516350c13381a11c0e01944b68b3106a525b6320901916622524121911112da001250ec69b0929251e4a3850f0d42036416f811d026a3c6407180850dda17d40438295051609740d08a1d0c8e0ff45988a28945b0b240934a2981c62524514866d06aa2206440891d923a3a741c18eb294530ad416f86c504d212a4715817501ee2204638888f1035287614a850f010a1bb42fa82df0c8224bc80c85c30b321b943628267000a2cc44b6cde71cea38f47188ec51d5606e47f649478a1e036404286ed0bea021c20d8647125e106c07182df052a0a2c80c891f0b8606842cc86e509221b1413391690485249e0ad820287030e046ef491d871e0e6c7464905920a240a45fc5770c01221671583ee8587114c4a240d9852a143c042808701b20b0c49346d38b4e1792161c42b117d036604380d9083602f4042850f0da61ba48a38139058644748b5897722e6244a161c97705851b4e2878926858722144b6890d06022c4a06fc2e30d4e046c27582c104be1b1206cc9470dd20b8c35380870a1e287432385d50d76178c35b8b47009a1b4c16180b7029a142c07180d901be04d44a58c0304c6012c48e42c385160b8c09c829b025a0b0c62e82ad056a088c6208473143d1b4e0438947143a191c35b86bb0dd2143c8a3864705160b8c05e8139053604b41618c5d055a0ad41118c4108e612443698b0112ef13242638976943b1ba4042850f0c7628748a382e309d61b143368ffb2032166450fc49122d12876287914705160b8c09c84eb0d8a19b47fd8267203216642cd84910486247c3688ec1143707b400249478a1e0214493c2930dd9248e0f681eb1c21247e8888924917f0b8c2738fa11f4e17cc8a7489b968e191a0c4c18912e9223e0d981bf1cf122066e38df51bbe374c7878df08a8715bc833449f8996131c5d842618d0e2eda043c295010d04ae26684c9098e27f2057c0491101021e18f888f05be021c218812b0dca021428786ed0bea1b14336826107620d741dd80af093e103a130c50f010a1bb416f85f508621b9436286670cda1a842dc82611136)) (q (ReplayFast.packedGroup 6 0x1b23d6c1ed1c111e462ca85a103911cfe1be83d10ac23eec000833c80db1624036471f888217dc32446d38f021e0c368c7351dfe1df435dc80b1cc51ae61dd8f608c4f00dc2b0833e8c4b099c823460d8c1a379474883991d6d18363068df907063a8a306c37f071a376a2c9c0351a3d127623c849c8aa3014c837454b8b263ee21ebc3d7007a1e4483d453183da01d2289c811221d130625c84ab08d1103627e90d6880f12c429144038f5a144a1fcc4db1e010f964d387c2877b0b7437486c286970c4436b43418b76191a19dc4cd11f90cb63138509081d0c762f483bc853717e433586c484eb0b3c092406380c60d02131c2ff0811068616481a0811f0774487403f807e023a122c6251a45087615d804d0baa0aa410341f589f6450a0b9c37d1fbd0596190906081d70bec59440a38592028a06fc2f10c19036627989270a29034e17a82f105de2cba05ac32b02b21b4a043cdd3072637c2041c2d3024d00a60438439010a143c04186030c6218d430f86170c220a4c14a828b0dda1a8487c82e3204a00a40a0840501be034c06780cb0816103418a83b51df2206c15d812b1a220a6c05784a901d6036405a888f048903ae15a80eb03ea1e7a075c0eb210d037e28782930dda0b8c2028141204a1a84145829501de04ec053831502563be415d81f50f3e34448a985031832091405a8e668053020c318850f010a0a4c37690250c3e184430b8635010e10e401480bd01a6102c206821d076a206c14980df204a04ac1da828b052a24dc0b283f901b221b4254825e8053020c318850f010a0a4c37690250c3e0a5414590f90c22185c31a8087087203bc0a0813b00520eec40d865709ce0ed40b983690df621b41a582748053143c14986ed20b20a2c18a832d01164094171829521f21a84301812b0172009c014812110da098c61484a9094e3f4c247831d06960cec36883051b5e321418086cb058e20421a5ce67156208c4642433b8696145419d87bd13622b1439a8a2c869713cc27a8a2a8677289c28a8f7b22490cb6171801b0032011c438804522a612bc2bf900e848b219c434841d0aa1090e19689b683430b4c4b6417594ba094c53a40b5816a231c24b88c281d705d402540b58932126c46d40a39e72049a041c50f010a0f9437680870696028c1458082814710e41dd85f30cae139c11b80a30c8e15bc0738cef20cd020e1f280870276021428786ed0a960c5417186a108720a5405a8503226e0b0c6d4894b06e60da404180cb01ce100c01d8f19005a03ac32390490b8615c402540eb8d7609c48aa40839b520dcc281894b226e0b8c72a908901de206424784c107821a6c78c829b1852441404140b5852a0f94043813b010a143c37681410696152c18a82e30d4210e434e80b5017a033c073803b1e3203ac31d8165125e08141338a9f0952129c372865b1296166420c416582560682075c0bd010a0c5428786ed05c61a8404384390c8e1aec2f185f5180630a41608407048a3ecc1da40b5852a0d2c04381410256143c04283e50dda152c09d84390826395472f80eb0c7602d454f826702ca068649b8c85060a36bc1808cab1df61dfc18c82c9156205ee11889ae82cb05946428ab1045e08c436841659cfa090c0d040eb810e143c04283e50dda05041a5854b0872104c72f832b052a04ac09d86470d6e17d4075840706762b6488e8daf0a6208c4119817b02ca2bb219dc88f0d7106860d0833a8d730cec73e81a08a9710e406a91208697021c09d81410a1e02141f286ed05c610e4812866f0a8e138c23785f3206211b458084b10896113c8449119017a033c0658f6b04d20a541458cc90696101e20384cd099227fc50289db19ba266a203c33b063a101c8b985310da208bc0d04531846208cc575841d15d1101e5c082f90a9a04ca1f2c147010d0c7627984f509e22a2a185c4b508210b6627984f512310a7679187be850f0bcc7cd426589ea0c041f242178dea104a0d0caad156a337455240b585be190431d8e451caa038c202832b0b321bb405a886d057634ca071c4b5097e105205ac6410c6a39542cc863b0656247c648886c810f021c05a82df0c7e190421880e3010a143c18f814d052a1bb42a384eb153e350c29881a1042d097e281848c842f2cc45a741a1852a302c5b54087863e021c071850f029a02d416f8cb1010a143c14a828b0dda151c2fa84eb153e350c323812d04ce19b430b8611042e43e4054906716620682043c0b5010e02142878635082639541958599063e0b7c31d84050c6a24bc20c854b10da1bb2058c01d002602c210bc3b506d2101c200821682f736bc182817b06021cfc28b41f98b4e154a0f0c46d08d619c409ac04706b102d618f80b501c6021c042850f0dda4094337863f0c6205347f28b010962105205ac31f016a187c31880e3010a143c37682e3029a13ac096905901bd02d60718087010a02d4209842b086218fc320831f0826106c28786ed052a0b8c287814d09d60a2c54f812d0a6240ac09a88650e3e287a09ac4a10f763bec09a871f092224144908941046625ba09ac225110102d618f80b50c7e021c14a828b156503ae2f98ed9053902d60718087010a02d4320831f0656143c37682e301d6099c35c8135051207240ac85a71a4e397a09ac28b08e62192075c50f1eae2a7a05ac0b5010e) (q (ReplayFast.packedGroup 6 0xf441e98ca900e2310a005c78b00be161c24e8243031a206c00585b30fa23e642948cba8017017c24e82430336002c22d8c328017017c24e818d0b0e002c3d5405f80be34c424e824306be06340308f49194a11741d98ac8893b1aac353867b00be19846988c27048606346cb845b0e221e3c7a9849d198d1e2e2bd87b08cc319840df8c168cc31aac35386610cf715ec1338f490cf519862c3855b031a06fc6198c090c7b41542b246279f321ab435588670aa616947988cfe88ff1aac35485a504fe1a6a121c243031a34b46c38a2b1b0a32841af86ab09761aa425a88011a161e2c2b24339959e2b2432f8ab68487017c1af83b30485001e2ad864f0b5a1f4c79987ed12420cfc19c8661000e30aa121c67f00be0d7c0c68061096a12ec6bd848b1846330c23f81bf1595017e2b8818d118e1ec41218d2d1b0a32842b287891f32017c6614243918e269c0c6847705061e5c3cd8f331ea6090c38890751935090e4d388c70cfe15c43d882830f2e3ccc0c68d3b0486117465742438c4e18f412148c78ae21ab435584b50d52055c46385970d32459c2a948c78c8236da121c4bb095a11a425a835f0916368c69a8d7f0486149a3d8c6ab0d4e3d2433943f3836634821d5c2131551090e22d847717c906361bd8243075639740c683f30c82231a1f9c3f307120e0c69443f3983e0df460b418d86f60eac72e818d0486306c4ed8d248757090c0c6837b075638ac1f9867d80c212fc25683ed00e20faa1d5c24300c212b425d83ab213e099c23643f38c8227fa1d5c061097e12b41d586fb07da18f41f943ab857a0aac1d542438486063452e8c2684870634121838f0cf9090e1218c1a8eb33e7460f838f1a8906363d887590fb2063469887f78fb2055c2be81f91a1e018437d81b3140906363ac837b07420e8c3fb81bf06be01840ab8d2d0df615f44388e5d03c607e42c0859f078e236c6c188710b0216bc0298e5d078e018437d81e30fa61f443ed87850ebe41741af87e3031a24da46dc9271a2e171478388da8fef1d641af85570fee34a469a863f1a811fde030873704ce1fda3d8c759182e0dec3ec8c270fca307c03086fb0afa0af4155818d219e081a3acc7590fb21ec2487c3911af51f660ab857112d91ec661383991af51d661cd8397184519f61d18d488c7318e46af45b780a2243a21fc5b10fa61f5c7998ffd0846326c38e8cba884700dc7c941f98d5a1aac19581f887ff00dc1e885b683831ea420f406183820182003c5d7000e4132121c38b1845042e35586a90b4a1a62030c0610486304c0858cff03560e940cd8d02874b342c195839b0d5a12fc15f84b5095a055c1d28d1d0ffe15ec68c90330e210e962c287d9192d042e0308c130486071c0d582bd055615f4438810b1a06167c0c78d07031a0e948458e5d040e19f4148843e831f0e84438859f1a2e405c7ba410b80c2304c0858033192d042e03081ab0486304c685838f00aa21c43d8806f1a3a3ff42ce87d71eea345a030c1ab048616241ff810b0fa21e143868c05031e09ac7cc87d3145630cc2ac8c2300c2306c211837b072e1d6460b4423986609ac4308c370c9e0cac6118f3302a21ab435584ad0d4e12ec0ab842310e2154c60b84690aee0c8422d8c2b209a2fac2eb8338884709ac4308c37057a0acc2cf8223185e108c109836f1689218635586a91eed018635480610716407c2a5905b186d108e15e82b30d52088c617821316b61a1c5aa418f831e3d94109894b1835042e12181ab0b6a0ffc2118c17048616240d5837b0b5e155c615810b183e1f961ce8c228847090c2c481ab0ab616ba1ffc24308460ffc1c780530fc90ffe21187850fa2090c2c481ab0d561a9c43083ff146b16bc3fb83a10b692186515881b10c128ae35586a707fd24862ad839b206d21862c485ae8eb312b425d846d1c55108e02982430356108c1d1839b071e1d623f1c70d0fc635bc6a2840b18f11fde2ab85591b4635c40c68d568eb31f8c49041698ab61aac35382670af619ec22c833f1e5205a2211c24303562a721adc5b106b615421ffc26721d9090e3fb81c7184e343c02981ab001e359c12183ff1b26102c6a69021006632921ffc6a70d52163c10987e320c61d6418b87a90846143c3768d9a8487071c0d58c271a1e1fdc0078d670d5a0af425f86ab096a0acc2568157044231fc0718411048608442cf88710aa634c42bb8d8f209e0f445a6400f80a60ffc6a683fb07fa364c63f858f0fc61d7451a8ffd001d0ffe84d8f8b07fe364a3fbc1c7184e343c02981ab145634c44308037072a359c1fd8d930fc61d747fe83fd0fee31fa515c1c7184e28ac52ecd4d071a35ea515c1c71a1e309c0d58a05143f0a5433e4a0590e2167c6c981e310810ffe1ff8c7e93ff231c6af49db872a35144dbc6411abd26c67d4854a934f190461d496d8d5a1aac19590a49297102c6174949806200cc621493787fa320a493cd0719fe340c0c68d12911f167c438888e924335246968d830b3e21c248fc3fb185d243e1cd900291b7155c2d748c79a820e0c61d48c3918634b41c98d6291870e5c1ce8d28911f0fec694443f887e1a8432248819a0e01846a248718d5a1aac0ab83290afa154a434cd9f0eb634d2432c6311a8121866a68d310706309a40dc55b0ab234ea408c1ed1f2901b602c81b50422) (ReplayFast.packedGroup 6 0xc3ec832b007a001c20d867d031a0184355815700e215dc005911303f2167c02d83d318b6318c625855b0349016e0ab80030aee07e43ec803d031a34c402d8cff00a61fca0b9c2130459054600187d9000e106c1db8007083619f40c68061158e03a600187d9065600f4003841b0cfa1aac0ab81bf0366363c687800b0037169c8894003807a001c20d867d000606340308d25003635341d880e91aa201c462883d3037e2b1a074c0031a4a006c6a68007083600f41d8867d031a018425f84b507a2108c5638f33036e1f4c68186610f32355200dc03d0006349401b8007031a05446a8856107a20cf43c687dd0036078c82e81731aa9006e0018d25000e05446a883d1007a00dc0c68561067a1e242b8832100c21ab435581571c7242c400d855301d2099c6ab403d800e106c001803d0fb228fc0b9c6351abd054600187d90c76357a01ec0031836001c0308157007a309c6158c1700e215dc0b98c0103f2160c0a88c1282e70cac00380610d5a1aac0ab80710aee07e42a985810b3e318c68b8151836a1eba02dc32b0d5a1aac0ab8d351a7215dc2cf8552807b001c0c68061184e305c1e8803d208607043ea403d984e16242c28c130f8e30da007c603000e106c32340078006001c0078c270fb2306a007c00700b6000c007803d1a9903a62c085950b2e166c6aa8d591a06171432781510de100f600189b6801f1f64003805b031a018415e82b3007a05cc0078d0e807b1f640d9819b1a1d001e0018007007a34944478d38807b001c02d803d0006247c074403d800e016c01e800301d318e46aa403d800e016c030878b07f636b40748d170b1200f2074c47304fe36c42c2803d830e360a003c05b0486160c01e8557031a018415e82b3000e305c0df85b10fa21e14074817319fd03a61098190800f016c1218583007a155c2ea818d00c20f5c0748c010c4a30cc82a83210b0606340308c2308b640440038001186e1fd43e38c1281d306342ab83d70c0617540308037037e1d6c3e987d71e663ff40bf80e9061505fe0c68061057a0aac103817f18ca15946214339841a084c6058c12861710c449240e9857a0acc074855100de089c0278c0b18dd090e001818d1a4a090c3ad87d71ffa306c2db8cbc8487000c0df8c1a807b000c01e8d510c7e357a02fcfaf0aa100f60c680610d5a1aac0ab832b0fb2017c6988d8f00e215dc62d81f90aa600f468785810b3e364c1098c27045b06cc02990c480bf0fec02f4169a0223ca47c8405f80c20af4159805f02e606d42eb405f80be06340ab8d351a7215dc0fc8cff0fe6014c60b405f8656063403086ad097e0afc25a84ad02ae017c434875b00e215dc63181f90ffe00f468b8db102d2159c6d6405f8fa21e140ab805f1b3e15dc0fc8d170e1a0ff4643405f8fa21e1402f819b80c20af415981739e8e302a02fc05f0c7e344c10981911855017e6908213032230ea02dc0031a8a1f646b3878b1ae234a42ad818d00c2016c683847304d609fc6608d730c9e16142d687d10fde1a2423d8d6280b7000c6a2878b1ae234a43ec8d670b12156c0c6863d193d002e35686a7117d000e001800b00b6359c02f81bf183d016e005835f147e000c00586351aed000e121805f00160634030830b00b618bc31a817307a2000c6478f7307e630ea0b9c19b1ee6344c0d98c2a80b7090c030805b07a20f4c3138d8f00e2316a02dc30b0016018419c805b00e2316c1d6845d187d016e185824300be063403086271b1e000c63f8f731a1e06cc61340038ac2016c20f81730f4e1e9400187db1e663e6483e873f018a14bc11685de8c4f0c2c005835f097e12d4208845d80be01847b9845d0baf06fc609445d836a017a1d6c35f097e12d4510433988ba090c005867d031a022c15e82ab040e0d7c19c8d8f03de0eb4584445d84860c2c0c686311b360ce62c3855b167d090e121830b86be002c51f4243848601847b98cff00be06cc60b42438016066e1af84bf0615017e005805f048634d4432819a8487002c02f867d031a018435686ab0d4e1aa40ab85d508ba34c42c385570b621f441218867159e2b1c2ee8a9b0c8e0ce43138fb51a7a175c67f4339831a018425686a7097615ec0bb8471067234ea121c45d048519867b984108baf3e643c2832302a23d942a586830d0e1bc457285d715ad117602f800b08b914a62ca8a3e88bb0d7c6a08635147d017e005867d00c214a43c7845d0ae2017c005818d00c2055c3d886ad0d5612b425d84711ae219ec230886b0e211176294856100be0104005818d0cc2161c2d88fcf0fa611747998f931ac51986294800b0cfa0d7c0c680611ace0f441d88ac68a53017c005818d0a5235ac3308d670b0e3f3c22e8d628a531e2c02f8f4900160d7c0c680610a5216ac1d68ac908ba11846c2452980be3d24005867d06be063403087ab0f2e1184564886b075a14a403086ad0d56055c03885770e22316a3d5c06107a62b442308da3033618bc6cb479b9f6a28fa3cbc0611b4601c4632478f87a22b52388c5b90aa51c3e2dc886f0aa519ee564845b1ac5198631d8d768a5315c40c680610d5a1aac0ab8da30a52154c2cd85951a2616ce84d8d9e8a5321ac22d8d7e893b01bc3878f330e2235fa121c00b06be0eb20cdc35f147d017e005867d06be06340308c9f00be0ebc563405f80c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab435584b50976362c2458477030223142a9859b035a34820b2c1650303008c6af8c3b071a362a0b2c05d1b36059469081c5159905960a880231abe01746cd86ad0d5605946d98595030223242a94181800633ec2b7856b1a8211746d541658046426c6af407180863ccc3a9803d0cbe059a02ec0231abe000c67d855d1b160e2c02e8db708ee0d8400181bb19f501760018cfb02ca008c6af8d8b07161aa423f8d2100ba1a741358071136101760118d5f1b160e2c2c384750a96000c67d879d0fae43ba011c00319f6008c02e8d9b02cb06f461d405d804632cc0d5800319f60aac25682b9097616647fd8db504d2095c02e8d4108e211845b8405d82a232cc0018cfb1b6a095c15c82ab04d21ab435584ad097615bc2a98d8b08da117c45040239b1601746db84b505660ae425d80231a82333c247847b0dea3484142826f170e0e6461d402380ba008c2d385991b6e366c6908ccf08f609bc7238cb2804701746db800319f612d425d80231b3615740b2872d0fa21e14667848f1fee1bd469041658046366c1d18c3a8047017435686ab096a12ec2b78023091e0de202ec6ab0d52168c66785d71b3611fc2db86991a4211d402e818102ca0a3c824416584d6362c0018cfb1a8215a40b28cb2830305442eb8d9b1b16168c35686ab18760e641cf8d411aee15bc21581808baf30ec6c58ccf000633ec01a83a3037a014487445b78d561aa46d345b382a2081c10180811e9916c60dd81eb0bc103860a8809901c1058e0a881630075063683b8a3682a306340a888cc831b063441a45ad899a16862958f83030d15f68a6857b842a03622bbc2c5110d061e16481868acf06e461740a5814a08022b2cd5b035e06f4742421b81aa0892074c21b01d115660018ce519ae116c67945578e061aca2a8c003143510de15e84368a5f06e40d681bb1b9114a605e8b12894739c40da8e50893b156c02181bb1e5511e6073803a88bb40d43a58530887f022c07744378006080a211c2d303de049a201c003057a0aac10143ff894610da1f9c40320ed0f5e30e913887a702f420d91728763021465343ad85ce17d435f43a585ce3e7a1c0c2a3194d0d8e271835b8dd217d4895433f8dd21ee219ec2e902590ce6283848c86573c4c092432985ea1022185c7bd1dfe1c4a14ec23b100509ee27e848c84cf1fa439280c48487158c40841c189be069627e8522833707ac709415182a20ca4195819b034a190430641a5923a0e341d183991d1d066e0a881a50c82066c0e041a586520cac306419b86560ca40d2837f071637520a8c151033507061958329070106966e783971bc1066e19583290336374c6ef837d1bcd066e195832903360cac1948e9307063aaa0a8c15106560ca40d28dcf070a37420d2c39106fe37720cdc39507123a320a8c39902a1064614e8636831f054c0aa82a0831b0cac1948433075d061e17a831882ff0b5c39a8eff1ada0f7a0b9c08b06cd05461958329073e0e3474540e984f636f2030c055006a333202fc3d313e1012672e80a70df500f6021833e8017168c3e64003801601246b1806100061cdc12888710df6063425684bb04ce35c42368c9f21d6117c01e8d670ab2424c2cf85a10b3a3514440805f1ae500f6024803d000501c623c8cce80930184024800304ce1cda024c0030afa12b425d846d00923d9a036c2d71e0a315a02fc64f203e3f1c331400b8006017c036800b0fee000c4388581031a353464e85950b3600cc6aa81731a05002e036806100061cdc133805f10e216040058d57193a15640df85af0fae3ff438e8cbc8017055c001857d03f201b40df818f000621c4030873700da06fc133805f001616040c6805301d201bc7fe87d7146901b6030800300be1bec0f188710afa06340ab8c1b0fb207e42cf8c27182630bc0da83391f59017e1af841b0d5a000c19486ab0afa1e6c0c6800310e2017c036800b0b0201840a885951b1e343c03881b312923f020a8c00b00c205446898d1700e21e1c62541518016000c2be80610df6063435686ab02ae06cc84d8d9f1b261c3c2fb8e5c80db0d7c20d8529184d017e0c6805f00da304c61781b5213501b60058061031a01540df806d21ce01bc018815100e216ca0a8d09b18c501b600580611a26345c038876b1895017e0058061031a017c02a81bf00da344c038894921d101b600580e900aa0634036855081d30184019894900e232a2036c18d06c5017e00188710b3a018439b818d182630dc0da8267186640ec2b3403d90e21f64294400f891a1a72005c5d50836000c438800b0fb2167c323400b8006106c43885290006106c2be83290d56055c43c8646800f014c40f400382ae000c00781f90aaa002c3ec803d000e063402f83ff1a61017e005803d000e063402f84230f261c5c3ef405f800e00f40df800b02ae000c00781f90aaa0184239818d04fe34f42c2843e801f002c00187d9007a001c0c6800f0aae017c67f806d00a631cc3fa840b1a71017e003800b031a00f400187d9001e108c79987d30f9e06fc1d2400f9a62343c01b856107a2017c19e400b80061f6401e818d001634d46c780370ab6003c689805b836e16241ad400f8016055c35586ad00060cac0078d9f0b3e154c2bd8da3007a34d401b818d00c23dcc0748c83009e1272007c00b00061f64007400b82a2) (ReplayFast.packedGroup 6 0x38bc3188043000a33a46078cdb188e33c40df876a808707ac62d8c010ece3142020c0030086016c0208ced1b1e1d9c6a8404180b60174023800303da33a466d81bf00aa405201ec01b000e008c001803d0082016c0298ce903da363a02dc003181e07b461540538046001c00d803d0082010c00183a100be33b42ae803500b6014c689405f80860e840df80430d4e16d43ea87a9083e17745e940438aa235aa020c35f0006010c02f8005183e06ec2ae803500821f0202fc03d00be102c323405f8086000c01b803d00be303c0dd806300a71bd42d3806700a5018e6028003057a0acc0e482210f96304a029ce531e9612d425d805280bf000c25a84bb074206fc54d81c90c8e019c37a85a70c3e3d2c029c27f091d010e021803d000633a46b38d8f184e158c0dc80351f2a1d3c3a887690f523ff411c831700a60f1c210850f0d41014e023803700a631fc0738fd680a7000c67480350372013c037839f1af5010e01e8037097e12b41f8805d0086359c6c78c5b07aa24ec66c8646808700f401b804300ba014c1d087e480bb000c02e816519d901760f681eb18bd014e3238cd91271010e1af8003000a35ac60f8c550ac606ec65a80418e961d4c3c287d30082018c2c285ae8083014c3f1403d806e000c35686ab0d4e15d471786010c6202d40e4803d0082001462a8d6f1a0e084c2d84041857a0acc1118043036a0102021c0031826334c68b87951895010600185890082010c6078cf1188e0e8410980310459010e2ae81eb00ba3002020ca9b152a0e841098c2e807b000c6748c2718b6364c687852f03d6210201bc003057a0aac1008e2f086d006e0a8800700061aac01e803719d2359c69885690082078c61383950372335403080531a9a006c6874041800e00dc6988d67121e001c01b8041000633a40dc8c268083001c01b8d31000633a42b48043007a1ab435584ad0d4e12ec6bd805f0c020f1c38a87930e02059c12886751b2e11a4020405f800e35ec25684bb0ae645946cb804188b62f2a01bc03d0046000c35686a7006e00146948043037618c46b785830082230c24e83c70c0215cc6b881691ac501060018005037634a402181e30f821d4c3e988c30eb500de011803d00820e4c2ad80030d5a0af425f82ab095a1a9c01b83ed040218042b9863100ea06fc02f85830eb61ebc3e98c4700e2319202fc00319e2017c631407580ea30ba01bc023007a01041c9803700ea18c461740758006303c0dd80430d5a1a9c2c1875b093a1f4c1e3875300ea078c3008573186605a461140378046001c01e8041011a05641c9855b000612fc25a84ad097600dc0df80c30c6233c43ad8c7b0fa63fac79981f9206e15cc2ac40c38046001c0468767037e0e4c3188115018501c6353807117a5030e0ac8d5503f215cc6d680c3195902361c98003097e12d40e480e319a606ec49286310119038e1c9855b00060af415981b50c62088c554821319e230bc021805a8083000c66b855d008233fc60b805d874200d402d4041982e05640018cd703761d9c69281f90ae634ec0018cd7074216d43e98753007e326a00dc159003500f60038003057a0aac101803d19ae34d40f68b0f118634c201ec007007a12b425f83eb00060af4155820300ba01042c285891186018c1e88b0903da33dc23f8cd280c735cc23f8d0680bb000c15e82ab0406001c6748d6703da0f444878b088083230c2b0800300ba00141e88041037e303a020c0031e560104649405d8ac2010c0f6917a807b000c3538d6b19da363c021856903760e4c02e80631f7a1f4c7998753007a059c22c82510ced018e2c285890a4e11fc689405d82a2363c00186ad0d5615fc6d1805d0b0216242a981591a2501760018ced008605a46bf400782a2008c00186ad057a12fc35582ab095a001c0ac859b038a11fc2a9863b1ff615bc31a864104060fac0718063187a09ac0c081ab0506367c6768da30a4e332c2c58d7f08f60172141c003050600141e88bc8850707b454d8b0903720f4460f41ab8006335c69a81ed161d0606001818119ae34d40f6800319ae12fc25a8c170372446448d418182a21aac35681590aa6155423f81811ad635c46b9864f1ade000c002814f064217142c586f10e9614c40dc8c1e83030e541c88c2282cb07bc62340e38046190431a80e280bb010c3da40078046059431a86410b32001c31d8ffb20920af4159822300060aac101828300ba06040d58d63072a308a0d5c3990722307a0c0c1ab057207b40c083ab1a250ae625d84ad08d2000c669855904262d020d5c4bb095a11a454d8b0b0302156202ec003057a0aac1018cf10ace30bc6c18d6f00ba0e7c54d400780060af415582b30c76088c1018007185e360c6b7805d073e21fc15c400780060d840d58ce51a16308c0038d7e86c3000c0028d0706c235aa0d5c0030356304c6078c2b06c3084c0f68877057106ae0d58003073e0d846898ced0426163c02990bf0b250d8615c800310fe22340f6821319a50ae62df896c8507000c67f8d35182e335c69c800783da001a0c0c1ad0372304a0b2c0230c6a008c3208a3e80bb000c67881ed1b3d008e0118d5f02ca362c659800319f601746a0856906fe1c843c48f991876000c67d81af0506348423f8db680bb05440118d5f00ba366c0b281ab0ade40646db800319f6)) (q (ReplayFast.packedGroup 6 0x5420c0c019037d05a600c818082cb00640b4415b8032059208ac0190229038e00c80e281b7006406d40d78032035a05ac019016901de00c807680eb006403a415980321522038c01900e1018e00c806280c30064030405f8032017a02ec01900b9016e00c805a80ab006402a40438032010a020c019008100f600c803c805b006401640a5893a12e47fc401988fe029400c82331165055e3a6803e814b02940d884ba81a3021405d40a5814a11fc0d880d0814b029423f8862814b205c4258159014a055c4398019045e155442f4157803208bc25a885e814b056c0ab82c705922174052883c8363078c00c40d190ba218c117881701a2217a0d7c22903623a040d78dfa836306f40d88dca85630ac425b86da89471594251444389b6110c29145e18c3633f203cc05700f21bda2efc2492259167e033859e8baf113435c432f85d20cba2e9c56d0ad61af22e4c2f509e642f22dbc73707dd16d6080832a8b63141486141ff83fe050449641678612059a24ec4e109390aae00182aa8b5f0c24879459f800642820d2c4db0349165626d82b888b71b7c22d429b89ce0a6a046c2af0119164e2f58a328a931a9c6864277861209da0b3cfdb02cd02be5a380ae82a304540a842bd8ad624ba0b4c30d02d1030e2a480c281c70c34071408d857a02322c1c42d02e24214090811f06ea038401683511f2d15a62828f79063a0f422acc3bb085a2062268c50507a21b62234c5032025101617482ed8dbe1b0a0ffc4cd135d05768a084d080e70f9428a402b814e34aa00cc59300e60062013c4ad1c5a0844744401983fe164c0ab8019080a081417288b3011621142ac889905e220c40538594803307fc2c988b3004e0a8c176815b02ae080404585d50bea17dc00c883708d220aa00cc15b02ae029400c85891089009e2ea85f50bee057444c85f502ae056c052884505e204ec2b440218baa01b200cc55900320084015802711aa224446882f10f910576415804d02b605742c182c105ca211441082f100da20da2c1c6a90b0620dc234c2cb09aa45820ffc59308d2167c41280d110a205640ad815703fe16bc10041ff82ae056c05288430b62175404581ff06ce1fe445c45b181a221440ac84050b5f0a8c6ca84b51179167e2c98073828e050c039446988d2164a2b4c2c902ae0c643c08c990ad2154442c459d86220b022cac019004200ac01380a30b1213344684471859211c2234c15b02ae11a42c384b5106e20e416585951a7e204a234c15b02ae029423482c9108911a60ab815b014a03442ce883b0b0e12d442c8469193215822cec15702b60294885859502ae212444385870f02326447740a585ca02922cac1590aa9164e0ac847f10fa12ec42e8231103a21dc06884b5109a222c2c985558aaa221a2c9c1410b2516462c88caa8b270b1c164883e8b13135c051458785ce1fe22c2c6df194d160e17a82f11139160616484d7024915a62ac88e88acf3c2443a45638932124a2b0c7810631157689485228ab7134c1954559829220c22a9c5010aa5155e28091308aab1dfc77d88090a4d06ee16589c50d6106b60d681bb1d05154e37184828a970b242a845279956402489244bb897604ec41844bb89760a3c14a85270a9620c442a814902822394422855189ea133418c80a30efe1e0c0458efb0efa04cc28b80bd083603ba2a5c2f305de213a298c4cb0a2903460ac815b061e0342293c2c5058e21ea268c00102e112d618884b4897711fc45944b582b2056c391433d89d60cf2259cfa5030d12b610a82131c41127621d8c0688ff051c418447789e2145a110c1ef03da382a068c0d1044106d673781b51c9901ce16d801902b6055c0138073080911c664c906a88d30bcc17a885a88c310d4839445d8d2a398222dc5e308b61b6c25384b31e6a0a9c2e9445b85460abc79a84ab0ba510de03b8f70844f1a4419040b38cde3c02037c22700de088200ec01d002602ca034c50306d201a2217cc310261108635184d10ed90c760ee831c883310b466f43f58ada3cda1f5c4f104710f46348868b00790eae266852a87270ba4275914a86ef17fc460436189e6131c381871284cf099c304432b85920cac0c343218a0a1b5215cc42f20e50ace77f8f0d0d610aae0fb81fb05810a0e2ce8f350b920102035c5c90b3e00f2018c04f006201aa11cc4c70a2908b677483f507bd07c627d81f083f31ccc3fe83df18ae022c2ea83a883e30c0477d880919561b2c05e86030a6505460a88418837f054443641ab82a233220c0c15121ed05a60a890c682cf05447e5416582a22aaa08ac15110f1038e0a8862081b7054406d40d782a231c2061c15106ed02d60a880d6811b0544622407782a2290203ac151222901c60a88c3880df05440f8406382a2444a030c1510c25017e0a8915480bb05442f2405b82a2454a02ac1512209014e0a88fc4808705447c3404182a23dfa01ec1510aa500b60a8802c805f071c6444023899613cc2ab400f896a1aa425d8861001d006e33b827d08d500060008023063e1484350400789b2028a000c01b000e008c001803d0082010c000800519d233b46078cdb037e0154379802f2029000602987590376016c3e987d10ea63e643e08001006a01dc60d405b837616d2029cd671b1e309c6a6856303720e2403040438c6228fa020c0030082) (ReplayFast.packedGroup 6 0x17f42f5803c8ecf1d9c01647758996131c4bf476b88a23c7a075c2f505fe03aa3b4c0d708a6069c12f40b5861e02d22c9d15f0b251d9e0298ff081533bec404858d0cfe1244239852681370b0c19e809b015200b43adc37509211d6628b8307860e1f0a3aac2c520d11d461b48da88e9f439447a90db194615e48a083588e9b0da40fa474b825a1bbe04d86ee8e9317d478b4427a01a109c31341f58a0604bc248825f0cfe12e43b281f5017a1eec6b4841b09751cfe3e187090c491cbe5d38ba30e262d7a396c5f5065d08060ea82008e4b197c0dd4511883a1442391c98b0e26257218dc4310c4d0a46218834c849f0c6c148824e8e4301dc10f471d9f1a413a00fc01f06f11c5e1e080428dfb08bc58f43818dbe0e0417646ef815200b232cc44f1ff10a0614086591fe51a5616781268cc30d1c1f740798cc21a5200bc01720cd01ae0358078845b01ac11640f980d603e2370c06b1b41004603580108d7b01ac377469f80d61e8234ac06b0f6514de03585368d0701ac3d1466180d61bf232bc5f71d99194e1d491031ea11886186860d8dc6329a2d9d089089e036a2c2c5f718ed0b060ea830f023a1aa428681930c3a34241608f270cb20a0434f450b883605ca267cf210f790a86275835a841f1d043a182a10eea083a00bc01708ad12962fa850b0d4e047472d84e721460eec21586570ca615e47b780ad022a0544833836b0ea911e61d685f51dda199c08a81510b72190a136c3010d4a046477d880904da1dda213c80f017a1d1c655419f83aa0c2470e8d951852100c0cf806287ab136439987fd0846315a193c3010b1101ae035813b10650c96225866086471ccc3dd87fd07be35b428b406b80d6215a14fc42702e501ae14f847909ea1a0c2668117064e0c9403584cf0d460b5c25287790b661cf440287bd1cc6202c1918f45115501ae03586a3099d01ae3418117064a0c9c23c84cd09ea1de4402806b0cba398c267406b8d0601ac1ea82c9059e0b5c45d829311450f561ea8683022e0c941938479099a13d43bc88050baa315c267c06b11d50f563418479099a13d41928327022e129439e8127011611bc58085b30f7a145c20d8779100a0a7c0358f6d07aa315c46b841d119e142430d8647074e103a1eac68308f2133427a8325064e045c252873d024e16cc3de851707aa0c8c454814710590c8e3418117064a0c9c23c84cd09ea1882183c709110d0a7e035847909ea133c34184cd022e0c9c19288f10d460b5c25287790b661cf440287bd024e398c3598517011635b432e880b0baa106c46c8d5311c101ae14f83070896138c19185850a0a173c8b2860d0d8219940358321044e0562035c22900d6122a306c50505460aa436d915f0031173e282844b09c61a9c35e8f350cd60a8c15480190b9e1b6a191c4cf0dbe23b2183c6830646183418382c90d29183619182f30d290c1e23c86830c1a048c0978323060e1a5645a86e10b090c8e23c8683099a0c8c6c48694864711e427a8683099a045c1918325064e12943848717050e22d238bc14710651c562bc835486470c8c6ae829f08f2237c24d83691195161626788ec860f0c5c2a8814c853f11e447184cf11da13d434184cd022e0c9c1928715094a161414f8307061a22d438688a68e2b238c26788ed0e922254453830d0b0b133c2c288ec899f1c54267813d10ad133e23c84f30d061334193832522b61ef428b841b0d4a045c8418741101a4494655858d0c0602f433f86d9099e238a38ac7170e2a11e42798683099a0c9c192915b0f7a145c20d86a5022e420c3a0880d10a644942678cab0b1a180c45780bd0cfe1b6238bc13b104e1c5623c8683064e0c948ad8781030d1c4627180430d791c3e216905e8cab112c32a470d8592043c27c842e8e071b7c86e8ca68e030eec49f46f7861a1a3436e46f388a2196a0acc6a90db60ac415181590986172c79a445b8c1e116a0fcc4e103f11bc61b483bb084e373236cd1491031189e1b486cb0d92180c33f862681570274055802c8c731b3c114457386ea097a21dc43b0ae5133e19383250232133c18086388ad31b7c72585e30bda15a236ac615044d1a6618883b08d2b0c9c192811909ea420a344c3131e291a0e4238141106511e630688e683f30eec857844b0242047c0fc837521ad07e6016835108d507c60f881f8886f05c421b80cf08f118e631c867d88f6163233dc6e70a4515a61418f3c89830d5c1aa8013160905ce1a185690cba224c26085d502e63e221a6c36904be36a46b4845108a618d486f8115069a035a331c77f063119861b483388a331464021463d89be1b9c15c463982320c9c19284a50e9204c2313d0651bfd189616588868c431db4309c781110d18360a488328c13141c86b41378a12351a05ac0b5026d1806812866f18b9164677d88090b2117962fa86df1c9516ce19283270ed9160e2148f1c8ae70d0c87180a5089a18ac02e456989c2398c4028d99200915965e6849b17c915260328e3a89a313cc27a8a848977145c27984f5152112de30d84390bea19220d9c1b30372393a137ce7f04de390225ac4ff08521cba24ec5730b9600f200cc01909a111fe00c8568886f00642c143d1803210da035c01900d50a0e00c83d08453006414141bf803216ca070c01901c1002e00c800a836300644b641518032))) (q (q (ReplayFast.packedGroup 6 0x1b123b4c2f105e6291a396c2f105ea0bcc5254729813624ea35fc4cb0d7d196e36f845b0cb51afe16580728cb70b8c19b805b09521afc2f6805f0506196a391c2cb0592280a37fc4cd059201ca36cc80d0e8216348928cab0cfe180c05e86d8892b0c0424a46bb8c2e1aea366c5030f2d12561b485031df6202409980bd19c63e0430186cd09291b467ac805e866f0b8c02d86c0866b18dc5834079866e0cd403c46bb808618c4197431f817a085418f45fd97061efc57c44038e5200421e2c43319c50c7e71184130422397c73b42d985c619b435f41df878a077a0fcd145061e2bda0fac1a1024d026e0fa9141013604f47a282d903ea140c0a1833b000207e44c4831f0caa245218fc7bb0312145a0fac09b0526100c04d831f051a07d41ad83ad0dfe1e1a0fac403013604f416c86bb12fa07d428a87bd1dfe17f439141f59e2207d235dc1430675164e79f85928d4317dc854456b8c961924209856b06d20dcc2e143f387e61242304c5bf0079164e248876b04bd100e04d831f1ec50976201825c8523075416d829086df0dbc2cb849081ef0ad407b80528af3165c83245678c6a1e52283cf7312d112fe29e8f2487e7114434d43978a0607e21a9c36919c106fe02981be869b07243c88f4a8673006c23642918ee20a4410143298e823bec39a8eff0f761aea18fc31f01350c8625f8dff00010c4e22d8283007a1854190430f85a20b3c4f6426f899a126c1f9422787460e5c6e8409b813625ba06bc2d701ad04762878cb881af2034368880e8167138c05940d18a0a44ba05dc74f01b5026e06883130a1e026c05d811d029a035c19c867f0676323419440d781a2143c04d80bb029a0b0c3c384910bee08dc1ba80ad01ad0346287809b029a034428380ba81a3143c04d814d01762c5416f80d103aa20541878f1518520d4c030872d1e4e0a5414584731eba1242068c2270862026c287814d067602ec64680d1005209bc33f832986522622137c0bb0516124476f8e5f04de258a113c50f0136053405d8567044d0c4e287809b06260532113c227191a062476342278a1e026c0a6834d044d0bee2d185970769089e287809b029a0c4c11340af86aa15e405742278a1e1bb4646809b029a0cec05d828b044e19fc17d8988844f17d47f387870922114454f83730cda054208ec4e1089604740a6417785be186c04283b1044e0c84156868b02a205dc33882688a0f0344145844b05be0ce47f386090b461a6c8538247145209a208ec11d0a0e164c2258fe71e82420400586088d130bd41778a668acf034419cc43106d20ce46d4849108a20a2c78f44ed89ce0602256c61b0de10c4e18983b1017511fe4fb849b1411056e0ad847e894b132c26689ec881f133426389e6864b2ecc5b4907713dd0a665bb8bef20ee2862069cb7509da2fb205dc09b0a1e053405d83250136143c069814c83530eec215840e81a725bc08e80010176140c06981a909c631a20d4c0d3053202ec6c685030136143c37690d706e60dd41fe81a912a212b434440d3823a000405d844b0a06435c1b987a90a0602ec86b837308963f9c14c850f0dda129414c80bb08963f9c33f8d8d0136034c4c388fd0ace2622344c98711fa17244c444a5a04e1a3c205815100c6190c7ad90788533186c5a186910d16054434480bb1aea1cb414c83fd0c110a6614c85bf0c8d02ee3c9809b017612943d04641854a371205dc09b0a1e02ec0a641f5922a07d44c44291808a3f3205dc0bb1f4619041b48339052212a41d246418136323409589890f3214aa313c97d0aff41dc47e44eda0ee285a05dc09b0a1e0534276809b025602ec6c687a30ece20343de84f30a2a145c646841b12a225bc178862689db143c04d814d0a1e1bb430d86a1013613b408e8689168642642bf84311bfe12e419c457f8136143c27686a1023a1bb4344861b16864264348868b02a21cb433b811d0ed236a40bc8641040a3f0c2bf47678ece26023d5ccab19ea44923d4c4e309861e9e27183c1008611b23bcc77912f91e8e39a8eff0f0a23fc4bf907712b51e8647e897d12b21e7685589868f331ef439a879912f91e6e47d907712ad1e6647e907712b11e4e287809b02991d9e480895d2156262a392ce2b0409035e06b87248e9f047c46947258ece027c016409b8e9e026c6ba87248b3b1aa40ea859c8e4b026c09c85e50c361e6c3c987750e4a13d43cc85148f371e5464647998f7a3bfc3c289868e970b943a54725921a1c9448b46e58c3610c437242b789ea0ada3cbcf8109291e5621887508f270ec404282af1e7a089c345806302a205dc77b478f8c363cf4113868b00c605442df86448e9b2d945e1865f175d1cb618985e70be20a0c00c86311685026e04d8988876708c44aa409b8766026c22584eb0d4e046c39690af0782010c1b9825e813723d44bb809b191a04e43a689148f1b0a2c34d409b91ea25dc4b7809b0a562564162878a813725bc47a8977065219fc04d83b28f170bd41f2478985ea13cc03947259226242c392890885f7102419482fb12bd0ece47a878907661e2447a897b191a04e416c85150f861c2448a896f0c4a261a3c4c8f502720da44c4891512f607d23c3c4a921691e164ac871312f91de64c3865f12b10ece87290db21fa328a1aec5390b2e0d741d945fd930e25641b0897c8bd7) (ReplayFast.packedGroup 6 0x1b7c3dc43c182760f022e7cbb709322e721e0c3c1027a25ba2dbc4971411167e2fe8b7a86431a1c4b140f585fe1a940e682d3099a045c24980d904c6008c3dd87bd0f86181434385db0eee1cd40c7872101ea04920b8c42b02e2161c19043c182760f022c4c0a70bee2214015450785c6141a2c3c6170776175c08a805d069e3df22adc16b005510f621e81728aab038433045078cde3e9a1e0c95107822562276c4cd09922802269cb1909362c3a253c2e300521b0a20cc4cd098e28221e0c231052a24b20dac441014e17dc2db802a82fb11040be41ad835a06d2043c087044f0f0411387b287830e441ce839f1ba90e966f48ef107163772043c0871bcd06de6f98ed1036e39ea197cc0b0a0e104a0dfc0a117f905662fd866b065d03ae0ac85f50782051c075405380a6060621c8b0c82db10e42fa82c300aa033c1ba913719c2184430b818081d705642fa80eb025f161c3a480450872167a075cbbd01d604bc5a5823115a503ae1d2828f01d6056421c816f028217d41738419011605b20b7c5f509c6100c3b5866b068105b621c8205040e03bc0b7816d019e06fc1a0845501ed10665de8a130b12028c2698bd68807138c332876a8683054408a8340874b0e9420181471781100e25b81588783029c1e043a582b20f345fb81590dbe0e94253912f025e2f7a1e8c0a708310f3605385ff0783139c20c4159964204ec1e683bd177a0f0454683d105a605641178b5682b3056417183cd1f4e199c33685f30882018418e864709da166c2aa43d182b20b8c1e682ed17ed0f360a383cc843701042d2822480ef186c03b41958c3e086a0accb21028e04ec5de83d1032a05040ac844107da284c5468bf70d4e12cc1cb902c87db17cc36f845b05da1c4415186150dae165c32143d18b9e2ef205ccce701710f2e0649156849309248784195828e2dcc09d8bbd032a05045098be717ee100c2ad419587961b7c0ca83c1172a2a345f38b5701a240bc5f8419596e604ec1e5814107a22ef45fb8a13151a2f9c5ab840309f6134c13a8733032a08cc56f43d18ba62d5a1e6cbbd02b305645ef43cb845e2ef202fc6df08b60f4402f43ad846608bc557419586023bec4048cab017a44e46978194864f10f4449425b86a20fb212cc0f301fe01aa10fc50901aa087a0adc3110a0a096436e86290c4613b402d85f90de6056a12cc2e909d61a2c348863902b60c74125c5f909d9087e316870e832b0c240ca412f825e2d5c5b98231052a2b7a0afc3cf07960f3474b412f82b2087c09783c106260eb432e83a509c60b142fa8439096e1924301815f09f63f820afcb9704b62fa2097c21f02b2050418986df185a0b1417385f5025e284c2c4824b01161dfc3c08205040e1cd43b7815f039641dc12c826d172909665cb8be904b2138c32e876a843f0a3c5ab823115bd056659081590b9e0c4c1e08093064e0f0431b87331df6087c44a8bf70f2a2fc210fc6370e663bec1798b970dbe087c1198abc843f44bc2778133017a186488382a70083116c10f912f094e01022e7cb2104660a3c56f43c18282284a189c13b151905665ab822f1641006622d86df003101de36f84390a123cf48448e550826168c0ac401987820c4c00c82830cca27e202fc45b0dbe1c4402185ed00ee017a19bc6df0daa196a16cc45b0dbe0cdc3f5869305b114fe067802c83b3076468d43c18896173a0ebc1d7222d0c661e087f08497221c18c82f1148901de03b824a88072dcc0808be68483100c082415582a605543bb4011848200421adc5490829067e16f819e85670b5c1594075861a14fc36d80750d1a1a4c30786090c990a462c8873282c30584706427789f61252127c2f50a9d03b60ea830305b61a9c15086e906b617d43a480ed075a12bc148825d2172412c13b824e8ba71b7c2e944d789ae28b238bc6a70e2e3dba3d9ce951d7e0e646f4422d81e608b22cec11b05ca16723c9c4cb21b10cde36f845b066e0f4629c83d085b31a3403b805f05b10f4630a83d08ef7271c11789b88e431a9417f82630ef61a0434286828c8b076c01645d388b618748978721094e17b42e986448bc70b74271912b0d8217b42f186650f26010a3d8c30d07611a0e12086828b5f07542d747af8f7e23fa3d4d157005909861308b808f47192c32385f50dd91e8612989948f333bec19141e787aa0b2c662826d03ce315a3cbc2c7059226e22cfc0d50c3e104c729859f0449173e27191650b9d1e1e02d826881fb3de407e82248c3318647ec43e3888a18643c34195832a3f8c1f147958dbe034219ac33513dd174606a85d08ec303541e247398a2e106c366c0d50c3e401a2b5c0d50c3e10e42b58225038a192a2b5c0d50c3e10e42b540ed85ba0c0c0ea83ad0b0e1d242fa86cd2096071c07646cd8bea3be2191c2d709920c8a1a9c0d50c3e10e489c856a84530da417e8133017a104c1a982290d9907ce16a85dd0d4618dc04987330e7239643bb876103e51e4e08a87868f233d1450b421388664032076c0ed0c99084610882150426387a3c3c5b90c95084673b82111c451aee30886ba88f310c423c470d85f21c32300c2e30c010c4e36f831287d7125c1f544b78dbe12da2ebc6ab0bad0c3e162830e8d130bcc344474985ce1d22385c09b1305167e385859e885f0bcc21746d385ae1b4a3b5c2e70bea)) (q (ReplayFast.packedGroup 6 0x131c163893c822308cc49a4103958613c40ff82f3169201cc08784d680df0c44812866f0c0211bc15a8247008e0fa42ba8fd700dd00ce149850f0a5a053458a828b125a1a64019894709ca0444081834f170204b666e8bc482230a4c48241039306112c8a0815d03c100ce149850f0d321bb4496852d029a0b841458229006602ec1a7911c8177140c89f8369095211442c98491066e04b47ae86f106de0d7402284a2806714b4128829305161a6411484750a1e1bb40a681231b1637e471a8e4100a203cc01981030e4e1cac088850309d213145ed8fbf0176404a274c55b12dd08a64c1830509d2241426584c70451156e27a82f3224601ca29dc10f085d13a627889050a2a1eec77d889517020bcc35f896487a708941e9864a89af0b1c54b447388e640fc2cd83b4860b0c146d7849719ba2e3a24fc473093e40fa170c2e11ebd134e17c859e88fb126424b8bca88c72e441298bee866b0cd45d4445d84a6258a1dfc4c707d6112423143b98d8218fc362434f8466250203fc1190a2a1eec77d87bd060203642048cab2052063c2e2858b0d0211f434f908300fe0ee2047c61d09c214147bc868b0d22017404782830ce20d3c79d41db93c2285c22e8a0e8193162c77f8e630c9e3bfc35182d718ae398c0c787770abe1714341409993b20f2457c408983b603241df80990111127e2d28490811b0c44367868b0119092e29c853b0495109e0ee805a8177140c1dd80ba882f41443de43ff87123aca046c08d189d0fce3228fc887930b4c2668124866f0fcc24642bf88820b8c2f98fa70cda199c030831d044a191c2cd805a84b713841dd80cf0196038412d802c84532fbc66e8b90840f1aa42848416837f0ffc5a44177814e16120b8c6370f5d014e14980530c8605c414a823115b905c60298bb682db16441914053857e13a432184f50782143c0b6817100a605dc3858439037e1bb41038229064608c42c8829515c508a6118829515c1081e26482fd09ea046450a8a170d46037c3c986d90baa192430187e7083a0f244fb876d088e44fa0bbc4f51eaa081c0bb8229045e2c9459189bf0caa0c8a114c2fd09ea127c09980bd042608a2103c43909920a2c042861b1e7a44dc7ea8207228208bc587841d063e45ca103c2fd09ea1a1a029c2c305c6081c029870a840f02cc19b90ff02ee081c114c22f09a5081e21c833705c60bf427a802904521d1c407822f06362c920bbc43909ea132428a822f0f7a1cd417e8b13017a15f44e1843f09ad05c62ad814121fd05b615f84e90c860bf40b8865b02da1c8c10386d50cc605dc21346d58daa190a213c65517c5081e27a864305fa25e410384390db62f8c21386dc8db7282c39182fd09ea01ca103c979040e1b6a36ecbd909362f2236dc28b09ea190c4bc82fd0872021430d8f3d226e3f54343c49f026602f4013416d85861a1c0b686d5845e2c5a343c22f0e51196e0a089788c2f0b5c32d44e982e2190c15f84f509d2185c5d289eb03220c8c4b78b03087206fc2c88bc48c2f13a41618bc305c60cdc5e2896f08721b6439a80530a4911e601484788ab7050438544e9828225ba15fc3c10c860ca415f43df85960f921d8c7810f0605fc4994329852a08c45134207887206fe042861b1e7a1b54324868b00c505b62fa81bf02da075c0c0802c80a717d40b681bf00a6081a15fc3c114e109ce39a8eff07be09cc62b41a985ae0ca20b8c1710c8606a44c18441057e0b7c2fb8ee5014e06fc11b8b0d095203da15fc22f16350abe2dc83b483532edc0b8c2bf0c860f040b884a70352185c16186610dba451421582fd09ea04642a082af093e04cc28d80bd018201a423f82b10d4a1b64148818f1dfe049409380f30dc208bc6a58b2285632fb424d8bd4855f150417e857d045e2c920d4c4a70a060bf427a86a9010a178430d8f3d076202f415881a9090e0abc099815d034e13a424fd14509ea1d0477d87351dfe1eec1178b23125626fc4058b1882e3190c15f850302e2129c17e855b0a0613d424f86870a2a447403486f1017a180c0998747101e44945e246878f763bec40487ab1789185e16183bb0856140c17084e9028204b4055823506ea185c246868708a21e322adc337010a178430d84ad017a0ac40ae849f223a2c4a157c2af05463b9438542bf8782190c15f898314da08c41178a250ab628e215fc6610db505c615f81708db70b0c36d86dd88561c2c1d785888db728f453846d7899a131c4ce46c38282260a343c2c305c213a4096875b01550ebe21683ae8cb713d45a48b130a2a196c3de4639885a447416183af86d201a41d780cf019618e2330c15d057f0afc1cb465b8e6a08b2321c5fd164d096626682f309ea1eec3de8efb0e6a096231cc3470059096628d81331de6096451645fd852617f41e08a47167218e44e5895105960bcc2a8463982822542311c2f309ea1afa308c2f30c1f13d437f422d80ae08b409245fd8bfa051c4a845fd878217f45238b590c1e2d5424b8b510bae0a2c5ad8cdd1659183e59c833701662544308860e8c2b125439946118282272c5a884c716b6225c39681070bf71dfc143410789ea3bec28d813301460cac08385fa8483106c24a403980720902307c28b165917f61e08a4709ea2ce4179895102821bfc4e545fb807201aa2fcc54520a517b63de83ea8baf) (q (ReplayFast.packedGroup 6 0x51c5bd8103885a03ba05dc251006617f417e806f099a048c02984750176040c58987bd017a1cd40a38b03145a10e421f411184a200cc02985fd05fa13345a4810f15f901be1288033078201bc48a40a984a2023e01983c1147501be128803300a617f414582fd099a11d48b480419692043c4b14033811e14b40888141134601bc098804105921334019808f0a5a054c5478a87032229f405481970925054e0378131011e00cc2968a8f0322198453e41318082023c019852d051628ec53182ef0a0e153c53e4041811e14b402040b384e61ef2054c499151e0a7c53b406f80de023e14a80b30152023c0888141046626ba059c111028226fc054c08f05920bcc2a88110811f0a2c0888141028e27ac14a8111028e13d401984cd011e2c0c0548bc30322054c58182d3099a065a054c4e305c619bc1dc86cc811f133414a811104a2051c27a8033089602cc581808f0322068c054873881c31ff44028efb0e0e0382054c1a108b204c43dd408f816613340a384f50e721eec3de80a90e6a2f1c31b808f174d04c63de81310e6a03320a9c5170a2a106c0a985ce83470c0417c8b85011e2dea098c7bb0f7a3bec77f82b30262138426941558c6e2e9a0a9c17317490416099813100ae03cc08287270d7a229408788ac81c304c4066cefb0d46046409981550459023624c89f6811329945498253151100ce0198141022100ce019806f006626fc1498b031282016e179854a806700cc02d852d1345016e29680330dae02340a9852d011236bc161879505161a2448a805b14fa2a4431b84f30e661cd440487bd0976107418d8a7680b70b8c2f9824b09ce3e9c22082bf0cce033403080e1063a191c1f8805b0b3215e20a9c52d0d32129c54883ab0f7a1cd431b8a7c81130a4c538404194e2051c48a40338066010416380891412054c14589e082a702340688795142e131c02084f504d61e2c47e8517083611fc30f86cd005220a2044c033141200cc02082f3058e13d4263807280830a4c4f540338066054c0208b8f051208cc56d404182a600cc04682e3099a01040ff8bec8083187436f834b008216942cb83d28067054c046820d03ba078424b849b03fe00cc5c9828904662b72019c03305160b0c27a8b89088a02240d18b8c806700cc144896283ff0b4c10680d703cf1dfc44341e18d4a0bcc16984cd09ea046428a87bd031e09620eec2f305a60b8c0ee849703c215444c441e18dbe1e54020916907c615920eec4cd09ea0b8c28a914d0f7a02f439a8637037e262415f8be2837f187436f821b0695068e30a863682a7054c04682930a5a143c0d1911d190a0534161829309ea111404486150a49022622285f3057e022406685550059068e18084cd052613d428a8b130f7a02f439a896f057e14920a9c08d02a60a4c5e24153899a13d417182ed0f2a0a4c64285150f7a1cd431b8ba4820f2404508821313f5035e26682f3020e054c136408d8a5a023451d808d137e023458c808d01ae06fc27a86d3034506fe4a081471605064e16b87351dfe364409240d79646023629681931346064c04685410a5a06fc0c881dd0d32035c2958a7f03c214c20cbc1970f79078627783bb223107760c9852d122906fe0c9808d0a5a245c0a38a730d3216b454941978e6a3bfc0cb4193811a064c50a81bf028e188c4f541bf91fa064e046854109ea14543de8eff0e6a0b4c0c9819788461aca008c4f50a2a1ef43dd811916922c4c0c7877700ae00420c9c08d130e18440a38bc281af1ef477f82d50d661cd4211408d8a5a064c4d181930a5a2a3c0c9852d1502064424d8915028e023424d81910a1e29f45388a9114ee1bb422084f305ea035c36586030466192c2e08a26811b36bc53e8a77088202320c9c699032e13d42a0850f08fe23f450a81470dda11144f582d5142e331435985d50c92180c7f040d18b6e283a046c28b0a0a064c34582fb00ba14140c980d10c3a02320cbc197130e051c5e182f305a615420cbc69909ea143c0c88197037e1bb408e81dd05e60f5477d8809026602f40f082b103ce0a2c5c741e1888a03bc04583670baa19247758bec83bb2e8c31c8c84837f051c4be419783221a6416984f501ae06a43698197023a221c5e2911d190a2e942c68cab088a0b0c33f80bd06e203840774197828e0c0c646803322d226244bc85270b820b0c8928cab22ba065c30180bd0f5102364c686470b7a02320adc5030db210441b48ba0825b084c88e4111852a00ca05dc0bb1635040e24983eb1375036e26584cd138102ee24b8b1880df14b451d4045846624b2019c28b052614b428782e1029a00cc03782c30166011406d81031586447414580290175040e1a7892c81b714b4149828b0a1e0b840a6803300de0b0c02281030166036c4b98baf09ea08e405487ba81b714b4149828b0a1e0b840a6803300de0b0c02281030d120d3c27a81ff0a2a01cc3dd82c701522a8a022c33d0622056c815849f0222036c3168e61008a088c3488427196d04461888fc907e6089415a81dd008a18a43c34103852614b4482406f8526143c296814d00660a2c4c1806f037e0c144828103022204b45be8b85098e098413241bf80521ee2037c293067a0a2c296850f00de241484b898303c2398433f895f05f2043c0df41e19306040c088c11105e613c40878b49085e) (ReplayFast.packedGroup 6 0x40a2006c06b00b6003203ec2c90eaa035c3bf400d937e0034095807d13fa03142db8a0702a613d428b841b083a40344f940c589ea054c28a407d845e0b1c03e8efb03cd01f603e800d025613d4062877f0f7608cc3aa851507d6126c4e580fd042627da07ec9ad0ba2277a062c9cb0ee6146c27a82f3026601f4163800d0256054c28a83eb09360314083861d03b608ec28480fc818b202402b81190d4a1b2c364858b02261ddc062826d047e1cc2089c1cf03a2099a03ec00d0066274c4e884f502a614441f589cf04262752006c033001a26cc16281e71376131c01989b31df620242f081a11386125c3d585031379003620c8153031a13d428a800d00fa1dfc119875513560a3c4ee407d85e613d477d88090a36178450686c90f5611ec2818a06801b13d40a985170a2a06341e382f307d6126c20f87a50fc21fbc03e877f0ffa08bc3aa87130346285c0068747101e1b2c364858b0a69003617984f50a360034099407d89ea054c28a849b078e145c20f87a50e560fac0c682c705e63bec28d813300ae01f40e680c50bc2041a062c1190d4a09b43bb823d022501f602b83c7083e1e943f0907d058e0034062819700fa09b43054197901244944e58a17037e285432f81bb03b5063601989d682a70b1c183400d80ae107c3d2907d0e560032035c0c10dae054c0cb806b03c207fc103818d146d081e035821b031b125c0c641ff818207fc51b8a7b049e2a120ffc1e1018228ec24d8497020208bc523861f06562a2c1e28a7883c303040198a5680d71b5c0f081ff00d6124c111818da156063451e820683ff092c0ff41978182268a0a9c0c10dae00cc0a985e104b2099454885b5146e065c1178a42832f404c2818dae831b06340df85051511054e06085e1032e054a12cc99d092e126c12c426594a6125c24d8a5500d2293a12cc99900d2267a125d0770e6a1ef41d58a90848f08bc321422d844a2bfc114d07715e5089631b83c9174604045af4223946e086e53d819100ee2a0a103c0771491063689786df151d01ae3de806b0e6a06320ffc4d114f614543e1873d0c6e28da0f0c033145e29444c98153045e06443218a59037f441c15381be83bb0c241e541a393c2272c2e98a1480d71ef43e187350e1241dc3aa8233045e297c51183d7148500464048efb081e00cc5268b61139a2bcc44f9125195640a41e4808305a6180c07980ff00d615640e68b6304da00420d0c2f309ea0b14039419781821b5c0cb85ad1521065e16280c10f1226920a9c03313261b5c2d08a5a822310fc51640b586a202d2082c75512cd03d64f580e38122278206dc49912e903365b3872f0f7e2bca060c13b027a25bc09d852d189102a64f7825313b10246129873b0ea9023e216825b00ff047c227820680df2f1c66e8b828073008c2ed807e80230bf45a48109162602fc352801104c500ce01c825100660f042fe806f122a051c1178a7080df09440478039812201bc50e803880df094401980a90bfa05040a9403984a200cc0298039093202a404885fd00de11d406080db019a08bc4f585cf032210f45d240db845e2f0a066c0f511f90306128803300a600e424c80910bfa0bf4037845909e226fc5918111161e1974441846f162e0d241918efb0b2222540148b2501c62bf201cc0a90122094401985fd0072132c0608141128608bc4b840c1807202a40488251006617f4252822f01b500e60548251006617f417e80531692043c01c8141018208bc145895e81830a2c49a403984a200cc02984f10a2a1ef439a85fd05fa2d2408487bb1626030405f80a9012201bc22c8105045e27ac0d080cd154e020c45b8038820b0bf412889bf034203340928127111200e2054c147012201bc128803300a602a42fe828b0209044659189bf05ae038473141058286287424c894101ea278466e879081eb0bf422c84f105a6261c4ba80e10d6606442ea80a512f102a60a180a9028e0cea054c14704a200cc02985fd00de050c048845905160bf45a4810f12ca02a441186168123094401985fd00de014c07a8197028204140488111045e0a2c23a85cf170234142a6889482230944019805300de0a2c57e8cdd0bae2c92082c251032e050407a80330bfa13344f58099845e26fa048c25100de065c0a080f5051600cc2fe82fd08b2014c2788475162614545a480bf0f761ef40878efb0e6a044411789d90132020c04881048223065c0a0828b022226d20cbc0f504a200cc0a985fc81eb0cfc037c251006601bc0cb814101ea17f40d1822f13d5068e0378197028226fa0cbc251006617f407a8153928204c6117896e81eb051c03780bb828623f2054c2fd1692043c47c406f84a200cc1e0806f0bfa02a4117815314e101be03782510066014c23a85fd017603d41178147190903d605d8251006617f409882fd00de13340298b49021e08bc0a38b8101ea1ec45e240f5845e03d45e1413184a200cc2fe805308ea02ec0988153045e32120a9c14700dd04c6098826b01760b4c12880330bfa073417e806f099a048c0298b1309262d2405f87bd02121cd4041822f011602440a382d902a61a9420480118d0200420a9d0a3066904c605d806f04a200cc02985fd0262125c0a3822f175d04c605d8251006617f417e806f099a014c5898493169202f43de810f0e6a18dc041822f0116))))) (q (q (q (ReplayFast.packedGroup 6 0x444bc4045801a1b0c163800d09e2017c0a0853b12c60a3c022408f818a1dfa03bc42b0b6501ae008896f00d600444a0406b801a046c03b815d00ee01ac02f84f5002200344c18153013a260c06e84a108360fb44c3407780d6017c008800d02a6023c03b84ad1919023e8b4807789ea1454202877480d7017c008800d006601ac08d807702ba132c27a87850ffa20143be8531011e145a03bc4f5130601dc0a9809d81ba14c2035c00d023603240ae805f058e079c008805f1306054c00680c905e613d477d8809026602f407e806b08ba12844c3824908360cf4055809d0186070a07ec0111311030e1c982e90186067407e86bb1f4e41c478d40fd85d2392c2f4816881bb10ec06d40c980be0b1c00880c100ee0c1c041877f1df6202405c89810a061eaa05cc4f5098e08e425d808f991a09044c44083858e221a03bc2c7130625f418383ea80df0c2c1f5405f8022010e06089148033161c2d9823480230504006c0c900de01dc00680bd01aa044c27a80190022119c573874101b90066047800d017a01dc05c806f01aa044c04184f50872138c00c805f08b61b7c3818b031e7a010c0b985a30b2e0ed42e7408f8226003405e80b900de01dc5e28cab0e821cd45d286371605020e27a8033045a1ccc77d813305fa2ce2037c0c11eaa02e42668077001a02f406a811309ea020c2708661020e023c124807f01f604cc589874100de09cc5dc408389ea035426680bd0066020c5e2838103f203f43a6815517862ccc35882fd18cd020e05e8033010607e40ad4083885602f4041411380ee044a0b9c4cd1626145417c87bd21762dea0adc4cd022e00cc352830119562c4c3a08efb0e6a3bfc0fa815b20ee2bfc5d8825503d21aca0adcb6103262d9a041c4e70be613341808cab0eca2c4c3a087470cfe44746428b030e6a203c04191250116180c1f883ef0c8e0e9c8324155a0ee42ac3998b3b1df6037207ec4f516c22d9c32181a901b9023e273808f01f9041e216825a81fb1a9c1cb80bd01aa033407d85cf162503ee18082fd16790336216865904b503260608f54817327ac03bc0c10a1e053403b800d017a02e427a82f302663bec2fd40b9831a035400640778182143c0a6800d017a01dc27a82f302663bec3bf80d50aee00cc12389b28133278c38989dc80ef0034060898f01aa0332006c0c10a1e00340a6402582e625d2006c099001a178403b8b03002327ac5e181911749003604c80c9001a044c4f58bc5174a2c0c31b87331df620246559125042a2ce2006c0991606003406480fb032a10e430f84130b4e395484480fd099a004404c82d3004a1b6440c873505661e9c0aa40259caa4224077808b0172049c00a80250e66059c40482610b1903ee21c861f1caa422407e80110192030404c913b001a2c1c19a8ba901f61ccc20e8efb174245040778bbb0172225400a802502ce2e12008c0c90182026489d800d132e28c40088a6b0c6e0644399873514e620243de84e30a2e106c20e861f14d242248a080ef14da02e40ee81748193030404c913b001a110407e86611606041c0b980c91785041e26685cf0a2a1ef439a82730106022c8518bc281fb02644f540398d4a126401c40fb899a145c3de8735087e020a064c441068618ac27085f30a320c9a04cc0990192003421c861b0a12422472a80fd0829026607d80c9087206340cb84c90132056c11781071649056e0ad8af0832f0634060872d0f2e15443bd418d81823fa20adc0c10e5a153a096c41d022345cc10a8a98820f0a4408840fb8192003408383110c3a455c21c90891caa03ea083c0c9001a143c083844501de187c8a08ed92112395405c8015004a0f2c0b382ad0d9a17044148e530dda1a7435b86d0820f03240068439032a187c20990891caa1bd440c80fd878603ee05c80ee8193178400680c901f603f40838343014a408c02e844d1ff1041e33082c9099a030439684e1020e04b4148857d145a022c85182370baa056c1178b1d01be1aca0adc4f500d104b6330812d0dfa1264307412d845e2c42083c66101821cb45aa84f5168a126437f40fd8192026604c89ca81f703040648fe8819b08bc4c840c9801a110480981950c3e11a425884131ff21bd2037c06f087a12645d08cdd16f101a6164842f08f612ca008c4cd0992266a006c033001a103c08984f5002203244f38aff00d22e8c11281910e661cd45d88efb10121ef428b841b083a2e6c03b8bb3201a40a42c6847b175501a655f8bab019a01a45cd40cd86f64472064c011001a044c20780330936125c06480fb01fa1ccc39a873d100e041c09680cd21562f0a096c077025a2cd42c88bba820f00cc30f81072156056c5dc8761173d056e30f84f50f7a145c20d81bf176e1d8436c8ba0820f2d743b08b6281f700cc22080fb20ee1cd42f083bb02b62eda07dc10716b9032600689ea8023003408984f5081e00cc28a87bd0e6a00445b089e715fe1a54112808b0205004600680110066044c27a840f0a2a1ef439a80fd13d50046006811309ea103c28a87bd0e6a1eec4048119006627ac83b8af307920b4c04180fb0116004432181cd05fa1784851832516ce4494131826d01910046019800d022613d420785150f7a1cd43dd80c10022087c5b44113818229c2083c06916c503f61128228818b3bec404806b8cfa) (ReplayFast.packedGroup 6 0x51c59c405b810a016c022c1470276291c022813b065229c2022c13b148e29c417880c3008a0214164800d008610cc09d84cd096e019c5478a63011a0a743aa8a810f02028c8a081771dfe2a1c53e8d6d08ed011600680c3008604ec523850f00e60f34376804480e702140068043086604ec5388a9109e601cc0688049017636bc073821281a32a44538850f0dda2a3c2e48603046220a451340bb809217d46d7820521d63452046c2cf07c901ce1788085059e01ca033c61b0a1201c437b81d90c8e16f40b240498bea138c201876b0cd6054408a8f2e808b1a840da4043801a0114885806709ea02140218045099a00340a38b45173a0bf416484b717a602345b680530c220f7c24b847d0a2e038420d90d91cc6175432e82950f3e11bc5808e5d00923db2046c043001a011404284b717a6051c5ce82c901f603745e4817f0c25019e021813b14ed010e022800d2216051c042804300a602ec09d84f10932158c3dd8efb00ce2254308807d85162e02033c07d14e1010e022800d010a13340338b39027629c417e84390c3603745d2841d00860ada033c06705e604b2039c4cd00e5019e0228067011a030e09d8a56811b00340228085099a023424c849b0186034409d8a8f14c62a040dd84710eaa112c32e87810566138451440d182762a1a061c13b150e16c4540408d808a0214006808d02762a3c53187550762037453e408d810a04ec3b48a8f21562a042d88a8709e21afa03ec2f10dfd019e25b800c802313cc2668010808b051c0228067011a2f54006813b03aa083404284f314ee2e745e982c901862e2403e80d716da0c8c16f8ee51791030e006813b14ee13cc04285af197e030c1918bc8811b003403385f5025d019e0a3804517aa011409d8067010a003427980dd14ee2d145e9816d1791019e0228bd5008a04ec0068085087229dc5a28b9d04622b34148829502de3bcc5b6810117950116006843900ce051c00680dd02760214266804501be02345488bc517f62f8c27a80c101a1023632184f3011a0554094408d8c860bfc2798a71011a1bfa06fc045001a037421c813b010a037c5488bc517f62f8c20e80fa81bf143c37684f30226030406f8b3902532e940b68bc281bf133409486030c921754099841d17c22d3406f90d8826713cc26681110a2e1cfc5ac4129899a17243f3841d17c1044e27984cd14fa107428b87c30e12044a022c00d01ba10e409d85f50252190c022813316ea0a541188ae2826702140aa8132808b2d945d28053204a107423e80af008a3a4a0aac643099a0444052841d0932014c5b741338c8629c41948a568253003406e8439027602140948a91178a2d6c5f184f5083a09bc5f6823102de2b8a094c00d027610e406e8085099a13cc09480c102661ef436c85170ac610745ee4133810a00342fa80dd0872133439a869520ee022c1028e5d025a2e945d7815f09c6456c223846a825b152c042412989e629c45238a7d083a09bc540823102de289a089c18714e1034620e83df0a2d023624c805314ad02160a08147010a27aa021c0bd0086104c8938210810b04ec068808513460bcc30d84390226170432385d50f920232089c00d01a2442c0bd89ca811b034400684b714290216068800d096e442c21c80dd0252021414a8a150226275a042c9cb05e6282c30d832f025a02140298027011a14a2096ca150266044e32880fa81a3051c4f5800d0226051c287812d02a6034450b41538872187c06a8f4306121b342e087a28227131408984ec81a304a40968439001a051c0684133846226a2068c50f1396034450a86ed01be43642ea864d0b8205ea068c231014a26bc2e0816f076a0da4068412d942e003406e84ed087204b4033c1d50c3e065406a913508260ab403386f501de44b402a412d8252003406e89f7140204b44e541298276268a089c5f707a103762fb90fb01b9030e2fb802b0186029c859410b812e14fa07ec453227d03ee26584f5058a1d62076c497077d00e6085803881bb11042c440c3836a05f203fc4e100fd030617980fa817709442fe40ab877a03b2029c25100a5025e04b81d6814b0bc42be406b85ee083a021c20d063d00e615a8280801b0304021800d00d602ec4c3819112f100360558039001a00cc1de80a50bde220c7fc844d0ce9010e01c800d01561ba421885e2807301ac4ba8043017601ac055800d01ba3d140c884f505a613344bc89890072030a06ec0dd00d6261c05d806b001a02ac0a1803305ba1ba41de84e3223e02dc4ac892d1dea058206ec297001902ee03580bb001903264918004808701ac02140c38cc2260a055c0ab018301ac4a040b9859e017a055c06b12fa00340a180ab006601ac05c89590e262014383857e8173256c3ce88fe815700340a180c900d6030c00683bd018202ac24b898312f223f409487330e6a1ef47a280b88157030c16680aa819301ac06088f3018600341de8911016e1ba40808e02818700cc4ac40ab91fa017e263810100bd027679687a1133d020e04181ef0f59020e0cd8e6880d7051c006405f89ea105c28a4011a16e1732006c00d002225ba022cbaf06662e72006c01112820274008805f001a020c3c08eff0f7e261a006c045001a15a402f84f5013a132403580450022020c3c1877d0a2e1dfc20d84f5031212544c4409d80d6)) (q (ReplayFast.packedGroup 6 0x1cc02189dd098e0fac047c7bd0e6a030202bc043013a133402b84930f761ef4404873504a61a545be808b011e003204ec0a5013a1eea052c07307d60ef44f3409d808600340ea847500e6009440480a9060642dc09e809c80cf010c01c8067017d02160398f5480fb01f403980b909e214543de8735004a034a033c2dd001a075472d85ff051e412a01cc07300ce04ac042898309e214543de8735014a0104021808500e604ac033898309e214543de8735014a00340ea87bb1012094c77f802500720c0c14682db013242dc7908089827a022201cc073007102960398025014a0a62042c0730256021402080aa818300343a4808b0d2a038a055c00d008602ac4b740bf80e60474021408580e6021402240b5801a02ac02140b3877640e2047c5ff0ee10236301805280e700a403980450086003409c811b01be24544ac8cdd033e258a039c0730086003409c8045122a037c66e89630612023427282490e9606746ca408d92fa01bc4c34073805201cc353811b00860034022837701be02343dd808f0a8e2562047d09512ee14aa046c0431012117470e895880e700a4046825100860094033800d0c3e0ba427585f50ed6100c0ac81d500a6054482583410d3a18642dd819900e50236014804501be09444be83eb0f762024021861f05d213ac006845d00a717d43b581d52182412a021c02900862542022c02900f9010e02980450146010c1e080b3011e1abc17f8029001a1c2c012850f11fa1bb42e4808d0c060eac11880db105224b2059c029001a1c2c051804307820cec059896f09e623f44c385f508060b9c27186c50cd6054405a83ab0a2e036c20d85b906d60ed205ac2c505fe0f92059c029001a030c38540a5804a00a43578766814700a406f4085804a26044808057810a41da029c13d0085011609c8043805224544a8804300ae014c06f898706760034385845911fa20bc051897901660112051c2d70d4a0bf427a811906463bec40480c5205232ac36586c90926008c30b810d017e181c30286810f7a176406b85368087254403e800d0286015c47a897b01be25bc021898680f31dfc312405780ae2542034c3630019015e006805700a61c2c1b180df09ea0cec47e896f00d2029202bc95100a6037c174800d016a35f40ac840301a200343858cdd0286258c4b7815104920294377811101b60db420d82ae80a7028c02b80530c8625344a990ab11ed014e02b80a300a6150400680e10e15014e27a80250ece2604480898b00a606a444a80788147015c0338983014603b40a180c081db190c4a6806f12a50306033877522d202944b740a380ce260c3ba8025130225544c5806f092e0bf406040578a1e015c1de80a3029902e601284cd098e2832051c0b500af003438580570172028c32140b9801a1c2c09580b901c30bf484a857b162502e617e800d0e1600944c08901092e02e4060cb4912ba043c03cc28b12cd015e033898309d60034150876b0cba037c01280c100ce25dc8b48b131692102406c895112f225f4417805702121a143408605017e01e206fc0251311035e39a82cf04ea063c07c40a3929a02e447b407980f203b2020c2c50f11009601280d700660b7c014809b00820b041e0404181ae1a6406b80331e8a143c0148e870052245406f80a300820b2c06b802900661c2c278853b12c50106012864301460bc406f8029130e245406b80330052026c385850f0bae034484b804081bf1ec406bc029004a2562068c4c912f102e624b80b8818725f40428626817727ac5d7800d20ee1c2c042c7350bd900960428fa300490216014800d004a179404240b591ea0032042cf451ea9019e04d800c80731e6c4b54025801a00a404d8067004a0b942ce811b062200e2012c0670052028c012800d03aa021404d898309e225e447e83231df6441c05e894f18da2452012c0a300ce0214014800d0136260c03782d1099623f44be8025122a143402287bd011a1cd477f82ef024e1acc35889630116175432e8249016a4072022c4f10996030a012c06f12fa13c4265873f008a009428b4067817604e4051802901a20214006809b130613c4265897911fa2544178808d0a2a145c06d841b02fe019c3c0875512c5034605180850052003404d898300de13c426588fd12a225f4178808d0187145428b850b01b502ee05180850052003404d898300de02ec172897d09ca35f41288f45005201bc4be86a30a1e24544a880fb00b6106c4b18ceb061a04dc25c801b20fd02ee05180850052003404d898301760214006809b13061a8c48a895101f6016c20d818900ce258a05dc06f122a23f44be80fb008a009620d802481473d14047c02912dd021601489868073398431680391e4d01f6385800c80e70ff42d4406b84a21cdc237405f8c3e065406a821680b722540878119058a08ec035404981fa0eba022c73f0ac5010e052808f0c4900a60a3800d0052442c00680290086143c0a94029828e00340218433008a13d4042805b00922d94029847900522f0c0398bc50c36019c38f805f170101ce66e807c8093016c00680430866011427a8085009212dc0338bc3170242ac5d7914102ee2edc02fcba50f322252024c05b001a01cc0218433008a13d40428bc500be01245e1859102ee0c8c5d2405f859e2ebc02f9077190a09dc399407380b6) (ReplayFast.packedGroup 6 0x1fe03d83871be101ee0398079073a0e146f0407987420e7c1ff4073874a3bc41d1838d1d59018e151820880bf0bd4289405b808e406a02acb470e49013621484dd0e3a0ea2025c0b11f56160a017c4dd209d00ae01d816305760aa402685d50ff5009e0a3802b0282009c02d828b02760a5404c8011005e08c4061402f805e08c4047402f805e08c4068402f8e1a08c4048402b8872009c06d81d52216187c06a8195226a017c0a386ed08260c24414836d08e5009e0a385030872009c015802f06e60dd41b480370c36102c077805508a644b42ef848f049a1a6a01bc647038e0792017c4390a0635a42468da908a611440858179022900ae00184390a0617542f885e703fa07ec0fb804d01de00ac24684911b52114414182791e3d00ae2f385f10a060dcc1b4840b00c61144247802f05061e8a013c439028e050409d85030056036c02580370baa17c4317863b1b521d442b583730b86018c3c7828f038a1144008848f0086035c33f8027017a019c034806d0eca021201bc20501ce02846b48375006e0152025c439215a036c02586470c9a186c376404b8872036c2ea804b011638bc029808906ce026a025c5e70be210e4281809701de19040c0912d005a012c5a3900b21ae0a0c20587a280930fdc261403788a644b407b82a5040500ae06e8037014e05042168049028e03bc010802a806f037c04b80a7020610b406e80cd028e033c06a82df043a04ec06d8347068a06ac016803707760a2c4a284a908aa337c2f582ab06d60cb418a403784d219cc22a89448057029c09d802b09c21c0408390c9006e092403f8437017e01cc043402b819e050406a813b01b202d406580bd01be00ac05d80db00f2050404e82d709b2023417e86a303c60f1c0558e2b1ed6012407880b900b613e4224896102d61d043a280a30e6a1db43b18125024e01ec07f80950e321be435e85c703a6062c10c40df814e17dc22083ee801b00341d640db801a03aa06cc00d1341035e0068a6081a7003457740d1801a2912062c00d17bd030e0068b2a818300345c540bf801a2dfa05dc00d175902e60068bb4816b003453740ab801a22c2054c00d15f502960068aa081470034560409d801a27a204dc00d13e902660068ade812300344e4408f801a2d4a046c00d166d02260068bd0810f00345e04085801a2fe203ec5f121a501e60068149177d01ce0068a6f19ba2ed2038c6ab0d5a00f2037c00d17ed01a60068a8c80cf0034509405b80220086006805b0292284c0068313001a2fc401080eb17ea2dcc0338bdf045e087c5ab4067801a0bcc08b863703e608bc39981cb16ae441c77d83e6804300345fb80eb0dda0c4c00682f501d62fd40c88f0917be449422086030041016e006807d001a01cc03780670292284c5908bf7001a0c4c0068bf505e6016c5ab861d221202f44b08efb00f1016e0068bf50d46016c5ca8439001a0c345fa81370c3601c434686930c8e05442b88c9900d101ce006807280fb05245f8407382922dca037c00d0d8e019c0a486ed14262fd418982f51e12449430184390043008432440698f020a1a033c00d029203aa030c62f0ea1015e1f08fc280a7021c11380530f660e5474e4053874218ca022c00d179d010e0068b56808313fc2614039801a2c82019c00d17e900a61908988804b0514011c00d130900465de800d808600340198d8d001a00a41498084801b00a44ac8029002200e4021800d0046037c4c3909d027a2452008c0230072143c01286ed0022010c00680df0cae011400684f1008625e44c38323018a363448a4039816a00a401c80a312de01140488962807300a40088045001a0b9c021909509c61dac20180530cd60182011c07311f9004601480110072010c012800d008a026c0ea802309261eec404805700ce0c0c02090b70111019e022802309261eec404805704a616b44af40578046011424987bb10123bec006809b004a015c0208b99112a022202bc023008a124c3e18709004a04144b94023808a13c4021800d03aa01cc02b80670606008c26585150f76202485b8253027a2652033c057008a13c40398025061e019c26585150f7620243c480a880cf27b404889e280af01142788073004a279450c84cb0a2a1eec3e18efb0e1222543aa8f2c8083010c38582db099e124a01cc28d017d008e03988fe8023004403480230082010c006804500ae133401c4057808a01cc07a4041808200340088363001a0b9c00884e30086015c72d829b0cca01840294057801a008c00884e300ae0bd41738073008613b404680d880af01cc4f5402380460106021800d099a011401cc4930f7a1cd434a808b0e91008e0398025120100460398043004a00e42a0801100ae13cc28a87bb0f7a1f0c40487350e12010416780450d2a41dc129808b08c6003401185d5030e1dc45be404180e600e42a0805709e614543de8eff0f762024008809904a60112008c0730072150402b84f30a2a1ef439a804120ee0b3c008878900cd0046021800d03aa01cc2a084f30a2a1ef418482db00223c8409e8a8280cf01cc05d404180ae00e40398541008201cc033828d13cd019e0398361051a27b202bc03900e6009402b804509261ef439a80d280af01cc0128a0d143201bc0224039807201f4033804500e6010c02b809d099a023c1d5409d8122))) (q (q (ReplayFast.packedGroup 6 0x422437a8379012e018404380e480c308041518f2680bb032c05280cb00ba374c05d8dde80bb032c06880dd1d1900360068599208216fc2b8856d001a1664002805d097e023465b9159013a18d415e8c4f018d017604d808500da12bc04680d70b7e15c42b6800f196e456412e80c6801b003404280e2801b003404d805d0b2e0cda02ec09b0916419405086351b99003600680e2805700ac060844b04be0334042807f0136402c2d190a7051609f2015c44b0215003e0078061215a003e002802b00ce01cc029807f01360174049908d0896030400783390b4619a424e8f6e80bb014c033807301362d1c78583db00b900ae04d863b0c5e0334059809501ed009e08180271bee037475040078056001a017c02f000d0436822800681c7038c00340eb81d6001a085d03d000d039e0738006821318f4003404b8096001a026c04d000d0286050800680ff01fc003408f811e001a04ec09d000d01060208006820f188400340ff88c2001a07dc1f1000d03b6306800681d312d400340db8886001a06bc557000d034e2a98006819b069400340c58b2a001a061c2b9000d03061fc8006817f109400340b38906001a054c71b000d029e1d48006813713f4003409989fe001a049c4db000d02360a4800681131b9c00340858dc6001a040c501000d01ee375800680f3052c003406f8852001a036c523000d01a6290800680a3147c00340338a3a001a011c4dd000d008606c8ed08023034c003c09b00220084003806e8043021403484fb062e1b1c01982cb00f61bb417a802308723f8430186490baa01b4010403d8392397c039403b9c76004c80d402b89be19ea00dc94102e225e2006c567000b003421a801b001a052c0498503000a1c6c291809d09be0a2c03c80a904fa38ac147827f017e128c04c400580360034281851f000200ec13d800500ce014c05984c3168e10043234005801a140c01d848f0d1e09ec1b980010a3e0014009801b012618d431d86e700560c641fa80b3034e00f404a857100a20a2c3bc4051804e389c6fb8ed71cd6013c040403b8036003404980870972114401d86350c76022440c86e7014e0dcc01e828b0ae215b42b78779004e37dc76b8e3f1cd60144040c1b9019900ee25c800d000a004c00a801b029602ac049808700e60a2c243803b1032039402986e70102424c02a4081861212f400082eb01d231f4142403b88a2014c33c80471c561b9c31882050ef2250411080fa800b003401d80a1000a0dd40768da8800b0a2c006803b01421b9c01d8453005a003405084510972052c04980050c6a20640b3808d0c7602040c188dc800b006c01d84a90972114c016800d0142024c0608653013e02040c287790a6619dc061910301f600140f68940800b39bc00280911cd5030e318802e8183006c1ab8052807715cc060803b0242047c01640c1801a140c00d814b01261c6c2918357015102fe7738edd01223b3a054c07900a500ee0068503091e09ec2b9851f000212241e185df0059006e006803b0516423434b84db081a112c28183f9207a006c38b828f219a019a01dd08d001a112c2b984db081a024c1fb8001091240f4115803a8127052400640278126040a006c0a9051a0a3c011802700220d4c00640a98046051c06d80070dd9029606c80cf014a373a046c6350c76077c046409381b202946ec406780ce024c6b280b91839024e06c80911849019e07f8c20808708144a04039887210d401140078066001c010c0d700cd001e7a2808500d2008c01380070246008405f80a9032208bc060821f0185001e011801105f2009c00380390126031410f822f008504161d989728207040c74c40cd806a2bd412140cb81963a4c6e880d51d15032e0658045019a3aaa065cddd0196379a081cded008a3b0a080c0a501ba37ca07fcd61016a35e207ecdf301a23ad207dcecb1dc6024476b40df81be3a7c05c8ea481bf037c0228ed081f3037406c8e9e80f301e473280f680f3136c272807881ef03dc7518ec701ba37e207bc0f71d3603646ed40f7814a01146f740d78282008a010c023002235d4145802081a701cc29080d301ee035406b8ed281ef379475c80b91d6d03d67b790ca80bb0dcc02e40f187d218ec02940ed8c6a01ca069cdf91bfa034c6f240eb8a6618d438d40e789fa3da2071c0a104f503864bc89410bba261a03ac0c90106033c03a40458732011206fc39b008903761ca804481b30e7c02240d7871e011206ac38d0089034e1c5804481a30e2402240cf870a0112066c3830089032e1bf804481770df402240b98746011205ac3a1008902461ce804480ef187c03b40559f860152010c3170041016602c80908157050401240a587220112006c00d01a608c405240a78a063bbc1ba824503be0392051c94102622542029c053076e0112001c0031cba38ac1ec8f6880e300a44c1405d8bde0174038827080eb01d470281ed1c1d01d60f581ef1cad01ce1da807300890136371850100e9012e214804d19be012c299404592ea052402240a18952101a04ec4fd0ab9026e0a3802280ff1b9c0e04033806601ee06d802280f3021c0a6407380e601ec03c807f1bbd02665708adb0cbe2ae2020c4dd0776010204bc59922350256732889a8123163c1b2408f89b642ba046c5bb0c1102262908da8810f04fc042c13b0045) (ReplayFast.packedGroup 5 0x1401185f7013e02b404c80ff0002003408f802d00ca019c31a905e801b00bc1dd8099003e006435c4005813600840068013004601bc000802b000a003c02383dd013e150c3a7801106ea00b2007c01300de003c0534005801a0084009806f0056008c00780ab000a08dc715809b016601ec037808d1f1a011c05885432026417c1a680c6802702ac0068021000a0234009802700d200aa009ce5d1cca1c547e1835706aa2d1c00180130a7200a408680e1015e01f43bc903f035a24b2014cb470006022402a80e0804f00a400680211cba023473287151f862d1c086802700622ffc01a80ed22b21de201acdbb1c2a02e470c4031968e3f0c72e806301d9009e0108005001a0d5425f80390139003601c807f00620084046807900a6003433b8779004d00c601c802a804310c489f8751215a18d40504015810a3cf2004c3bb01320d6c07440038006002400a80d101aa3b02001c0030012005475780d901f9005600180091bc637ac06780fc8013000c00a80691d7a035476d40038012000c00ac0691c01000e00180690011000e00180451db500260018331020200540228dea800700240018031007e00d4011806f0776029c01780470042150c857854901d500d60018035007f363c69a856f036100d60188003008201240278009006a39741fe83fb0dea00ec0d7803e809f002401a8e5d07fa0fdc04780571cca3b4470b8e371cda38a47718e4301e6053c02782570dc1012602080691d510106018804101f23a5a01fce6d1c523b847408ee31c6e01643e2803e808300c40018041004300847644041811a397480d8047040a250404180d9019100c60018dd71bf615bc0188e5d06b237040238db9011a08140f58940806315bc6158009013201bc1dd80a7008e419c07380a90c6a0d6a001c003006100d638a809907ee3dba018cdf3012200e46f5400380c202d405c85ab011a3b0400186f5036e39ec1fe806f07f6389472e8ed5004a39a43af87570eba1d4c01a8ffd0f8200c40f180b71c25000e05c80b51d8235fc004809b000639a40de80410126112c0244041813600240018e6900ae384c1fe806f1c4a1c54719803102ae3b5a00fc0a70082011c833853d0a72007c22b40618b56037a028c05100c237940678dee80c3036406a8eb080a33b1c6fc80d11d6d00a604980fe802b3a7c0808ec08017002c31d80108017018437a80150d6e18ec019805100d2000403380531cba2d1c7c28e2f08ca3dbc00981a70b960de404280ef001617e40e48983051624b401481b30a5e370a030c069001d00560468631011218ec028806900a639745a38f851c5e11b406080150026)) (q (ReplayFast.packedGroup 4 0x1de40358958801b0bd4165856080070034001800f002213e44a780bd002624c403c80bf0c3e0412009c4f9129e02f40008431010201b42558fb68023021c0084003810e003c00180119232240c06b8231120d000e001800d810a2622001c00f001225e40128001018a030c4c484f90e861c143a0873501ae041c00a86e50cfe0d7c0018449090a043c47c800d0b01000e0018928801b1d0c38287410892003422f8480801f01e44b7400d85ae045c26a87351dfe108409383cf0d6900260698989010e002448a80fb0017001c4c34009804a23f2003c109000300e4000400384622532000c005001200340038053000202a407f809309810006002800900f20034003806700a61bd4046808900660004001800b014e15d41ed86310416003c0e4841500ca0de42a280f5002e1edc03b80c6801f287c37d400b8bee029a001c0890016000c0298e5d011a0042003c08d0b320264003800f0c7618d400180a7006e004610280e0801f02a401d80f6801b014403980090c76003c02e8e5d0019003e011823701d218c4054400d811a01d40214009800a00340078073002218d40044011801a02a4007c05d00b601ca006c005011a0094006800f0046023402580f101510036002808d004a0034007c08d003a0de471d8539026a014a006c087011a) (q (ReplayFast.packedGroup 2 0x17040298009000e020404280d701b643ac05180d700021704218804d0079001e00389888013001c0698988800f009447e807909ee002c001896f05ae1b1c002828f00e2017a001c007130e24b400782cb000600244bc84d5001a3bfc35985d50d6219740128735000e006c47e8231024e254404590b3040a) (ReplayFast.packedGroup 0 0x1000a02344c14001811a000421880790006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31760 : (runProg 6 (evenMask 217) (s31760,get4 s31760 0) p31760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1142 u88 88),(R (R Z5162 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2015 103),(R Z5956 u68 68),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2785,(R (R Z6877 u64 64) u68 68),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),Z4331,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R (R Z5295 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨Z3011,Z7618,Z3011,Z3011⟩⟩,⟨⟨Z478,(R Z4767 u8 8),Z478,Z478⟩,⟨(R u29 Z1569 29),Z5458,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z6414,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3328⟩,⟨⟨Z932,(R Z4888 u8 8),Z932,Z932⟩,⟨Z1821,(R (R Z5660 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2575,(R Z6638 u108 108),Z2575,Z2575⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3994 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1195 u88 88),Z5199,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R Z6002 u68 68) u108 108),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2827 103),(R Z7106 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z285,Z4442,Z285,Z285⟩,⟨(R u29 Z1483 29),Z5322,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R (R Z6208 u74 74) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u124 124),(R Z7751 u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4787 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5500 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2481 80),(R Z6448 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3384⟩,⟨⟨Z983,Z5068,Z983,Z983⟩,⟨Z1837,Z5716,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6678,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1278,Z5225,Z1278,Z1278⟩,⟨(R u120 Z2072 120),(R Z6034 u74 74),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2883 120),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z317,Z4556,Z317,Z317⟩,⟨(R u93 Z1499 93),Z5368,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R Z6264 u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,(R Z7798 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1737,Z5544,Z1737,Z1737⟩,⟨(R u113 Z2510 113),(R Z6568 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3462⟩,⟨⟨(R u92 Z1017 92),Z5100,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5746,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2673 120),(R Z6801 u68 68),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4266,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1342,Z5253,Z1342,Z1342⟩,⟨Z2156,Z6086,Z2156,Z2156⟩,⟨(R Z2967 u60 60),Z7543,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4671,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1532 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6372,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3294,Z7833,Z3294,Z3294⟩⟩,⟨⟨Z894,(R Z4839 u8 8),Z894,Z894⟩,⟨(R Z1786 u39 39),Z5601,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6602 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3531⟩,⟨⟨Z1091,(R (R Z5135 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1963,(R (R Z5814 u60 60) u124 124),Z1963,Z1963⟩,⟨(R Z2758 u56 56),(R Z6850 u68 68),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,(R (R Z5175 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u103 Z2021 103),(R (R Z5964 u68 68) u74 74),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6952 u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z244,Z4361,Z244,Z244⟩,⟨(R u92 Z1441 92),Z5301,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2232,Z6158,Z2232,Z2232⟩,⟨(R Z3023 u60 60),(R Z7629 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z525,(R Z4771 u8 8),Z525,Z525⟩,⟨(R u93 Z1590 93),Z5464,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6422 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3339⟩,⟨⟨Z941,(R (R (R Z4902 u8 8) u60 60) u124 124),Z941,Z941⟩,⟨Z1825,(R (R Z5669 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R (R Z6651 u64 64) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4009 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1199 u88 88),Z5206,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2058 103),(R Z6010 u68 68),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2831,Z7158,Z2831,Z2831⟩⟩,⟨⟨Z290,Z4519,Z290,Z290⟩,⟨(R u93 Z1487 93),Z5330,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R Z6216 u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7762 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z696,(R Z4792 u8 8),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5521,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),Z6540,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3417⟩,⟨⟨Z988,Z5075,Z988,Z988⟩,⟨Z1850,Z5724,Z1850,Z1850⟩,⟨Z2626,(R Z6686 u64 64),Z2626,Z2626⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4186,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z5233,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7494 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z329,(R (R Z4578 u60 60) u124 124),Z329,Z329⟩,⟨(R u29 Z1503 29),Z5375,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R Z6274 u75 75),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),Z7803,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4816 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1752,Z5552,Z1752,Z1752⟩,⟨(R u113 Z2514 113),(R Z6576 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3467⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5110,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1927,(R (R Z5758 u60 60) u124 124),Z1927,Z1927⟩,⟨(R u113 Z2708 113),(R Z6812 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4280,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1358 u74 74),Z5258,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2183 u108 108),(R Z6106 u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2982,(R Z7547 u108 108),Z2982,Z2982⟩⟩,⟨⟨Z383,Z4702,Z383,Z383⟩,⟨(R u93 Z1536 93),Z5421,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6380,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3305 120),Z7844,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z908,(R Z4849 u8 8),Z908,Z908⟩,⟨(R u103 Z1796 103),Z5607,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),Z6610,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3547⟩,⟨⟨Z1105,Z5143,Z1105,Z1105⟩,⟨Z1969,Z5846,Z1969,Z1969⟩,⟨Z2768,(R Z6857 u68 68),Z2768,Z2768⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1154 24),Z5182,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2025 103),(R Z5978 u68 68),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7011,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z264,Z4386,Z264,Z264⟩,⟨(R u92 Z1450 92),(R (R Z5311 u60 60) u124 124),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6178 u74 74),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3042,(R Z7740 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R Z534 u12 12),(R Z4775 u8 8),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1594 93),Z5472,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),Z6430,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3353⟩,⟨⟨Z959,Z5059,Z959,Z959⟩,⟨Z1829,Z5691,Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z6658,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4038 u8 8) u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1206 24),Z5211,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6018 u68 68),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2868 120),(R (R Z7265 u74 74) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z294,Z4533,Z294,Z294⟩,⟨(R u93 Z1491 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R Z6230 u64 64) u74 74),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3181 u64 64),(R Z7775 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4798 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,Z5533,Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z6548,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3430⟩,⟨⟨Z993,Z5087,Z993,Z993⟩,⟨(R Z1867 u68 68),Z5736,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2651 u56 56),Z6696,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4210,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1307,Z5238,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6068,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R Z7500 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,Z4602,Z334,Z334⟩,⟨(R u29 Z1507 29),Z5383,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6350,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3243,(R Z7818 u108 108),Z3243,Z3243⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R (R Z5569 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6584,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩,⟨⟨(R u29 Z1051 29),Z5118,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1936,Z5781,Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z6840 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4306,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1381 u28 28),(R (R Z5265 u60 60) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2187 u74 74),Z6130,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2992,(R Z7556 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z406,Z4731,Z406,Z406⟩,⟨(R u29 Z1555 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6388,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨Z923,(R Z4857 u8 8),Z923,Z923⟩,⟨Z1800,(R (R Z5635 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6620,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩,⟨⟨Z1114,Z5148,Z1114,Z1114⟩,⟨Z1974,(R (R Z5854 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u120 Z2773 120),(R (R Z6863 u68 68) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3987 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1174,Z5192,Z1174,Z1174⟩,⟨(R u103 Z2029 103),(R Z5994 u68 68),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2820 120),Z7024,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z277,(R (R Z4410 u60 60) u124 124),Z277,Z277⟩,⟨(R (R u92 Z1461 92) u124 124),Z5316,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨Z2247,(R Z6194 u74 74),Z2247,Z2247⟩,⟨(R Z3046 u124 124),Z7745,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4783 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5491 u60 60) u124 124),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6440,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3372⟩,⟨⟨Z969,Z5063,Z969,Z969⟩,⟨Z1833,Z5707,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6666,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4046 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5216,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6026 u64 64) u68 68),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2874 120),(R Z7285 u74 74),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z298,Z4546,Z298,Z298⟩,⟨(R u93 Z1495 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z6254 u75 75),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3196,(R Z7786 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4803 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1733,(R (R Z5539 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2506 113),Z6556,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3455⟩,⟨⟨(R u24 Z1001 24),Z5093,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1894 u39 39),Z5741,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2660 120),(R Z6726 u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4246,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1329 u28 28),Z5245,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R Z7539 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4619,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1527 93),Z5397,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z6366,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3260,(R Z7825 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,(R (R Z5584 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨(R u93 Z1077 93),Z5127,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,(R (R Z5799 u60 60) u124 124),Z1951,Z1951⟩,⟨Z2751,(R Z6845 u68 68),Z2751,Z2751⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4316,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1390 92),Z5276,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2198,Z6140,Z2198,Z2198⟩,⟨(R Z2996 u124 124),(R Z7612 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z465,(R Z4756 u8 8),Z465,Z465⟩,⟨(R u29 Z1565 29),Z5443,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R Z6398 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3323⟩,⟨⟨Z928,(R (R (R Z4873 u8 8) u60 60) u124 124),Z928,Z928⟩,⟨Z1815,Z5653,Z1815,Z1815⟩,⟨(R u113 Z2556 113),(R Z6630 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩,⟨⟨Z1131,Z5155,Z1131,Z1131⟩,⟨(R u103 Z2007 103),Z5868,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2777,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2777,Z2777⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1143 u88 88),Z5163,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5958 u68 68),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,(R (R Z6916 u64 64) u74 74),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4332,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1404,Z5296,Z1404,Z1404⟩,⟨Z2212,Z6152,Z2212,Z2212⟩,⟨Z3015,Z7620,Z3015,Z3015⟩⟩,⟨⟨(R Z480 u12 12),(R Z4768 u8 8),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1581 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6416,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3331⟩,⟨⟨Z933,(R (R (R Z4891 u8 8) u60 60) u124 124),Z933,Z933⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R Z6640 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4001 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1196 u88 88),Z5201,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z6004 u68 68) u108 108),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2828,Z7148,Z2828,Z2828⟩⟩,⟨⟨Z286,Z4463,Z286,Z286⟩,⟨(R u93 Z1484 93),Z5326,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R Z6210 u74 74),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7753 u64 64) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z671,(R Z4788 u8 8),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5506 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u108 108),Z6534,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3385⟩,⟨⟨Z984,(R (R Z5070 u60 60) u124 124),Z984,Z984⟩,⟨Z1838,Z5718,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z5228,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2073 120),(R Z6036 u74 74),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2887 120),(R Z7383 u75 75),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4564,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1500,(R (R Z5370 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R (R Z6268 u75 75) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R Z7800 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4811 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1749,Z5545,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6570,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3463⟩,⟨⟨Z1019,Z5101,Z1019,Z1019⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5750 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2678 u124 124),(R Z6804 u68 68),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4270,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1344 92),(R (R Z5255 u60 60) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2157,Z6088,Z2157,Z2157⟩,⟨(R Z2970 u60 60),Z7544,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4683 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1533 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R Z6374 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3298 120),Z7834,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z904,(R (R (R Z4846 u8 8) u60 60) u124 124),Z904,Z904⟩,⟨(R Z1787 u39 39),Z5602,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6604 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3540⟩,⟨⟨Z1095,Z5136,Z1095,Z1095⟩,⟨Z1966,(R (R Z5815 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u120 Z2762 120),(R Z6851 u68 68),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1147 u88 88),Z5176,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z5966 u68 68) u75 75),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6956,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z247,Z4366,Z247,Z247⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5302,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R Z2236 u108 108),Z6162,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3037,Z7733,Z3037,Z3037⟩⟩,⟨⟨Z528,(R Z4772 u8 8),Z528,Z528⟩,⟨(R u93 Z1591 93),Z5466,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6424 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3341⟩,⟨⟨Z942,(R Z4903 u8 8),Z942,Z942⟩,⟨Z1826,Z5675,Z1826,Z1826⟩,⟨(R u49 Z2586 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,Z5207,Z1200,Z1200⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6012 u68 68),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u103 Z2832 103),Z7165,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z291,Z4527,Z291,Z291⟩,⟨(R u93 Z1488 93),Z5331,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z6218 u74 74),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7769 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4793 u8 8),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6542 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3422⟩,⟨⟨Z989,Z5081,Z989,Z989⟩,⟨Z1856,Z5732,Z1856,Z1856⟩,⟨Z2628,(R Z6688 u64 64),Z2628,Z2628⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4190,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1293 93),Z5234,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),Z6052,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7496,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4579 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1504 29),Z5376,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R Z6276 u75 75),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),Z7809,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4817 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1753,Z5554,Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z6578,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3488⟩,⟨⟨Z1042,(R (R Z5112 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1928,(R (R Z5771 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u113 Z2713 113),(R Z6813 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4288,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨(R (R Z2184 u74 74) u108 108),Z6114,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2989,(R Z7549 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4723 u60 60) u124 124),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1552,Z5422,Z1552,Z1552⟩,⟨(R u109 Z2365 109),Z6382,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u120 Z3310 120),Z7846,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z920,(R Z4852 u8 8),Z920,Z920⟩,⟨(R u103 Z1797 103),Z5608,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),Z6612,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3550⟩,⟨⟨(R u24 Z1107 24),(R (R Z5145 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1971,(R (R Z5850 u60 60) u124 124),Z1971,Z1971⟩,⟨Z2770,(R Z6858 u68 68),Z2770,Z2770⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1155 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2026 103),(R Z5980 u68 68),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2817 120),(R Z7017 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z267,Z4388,Z267,Z267⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5312,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6180 u74 74),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3043,(R Z7741 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z536 u12 12),(R Z4777 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1595 93),Z5474,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2457 u16 16),Z6432,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3355⟩,⟨⟨Z960,Z5060,Z960,Z960⟩,⟨Z1830,(R (R Z5695 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6660,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1212 24),Z5212,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2063 103),(R Z6020 u68 68),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2869 120),(R (R Z7273 u74 74) u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z295,(R (R Z4542 u60 60) u124 124),Z295,Z295⟩,⟨(R u93 Z1492 93),Z5338,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R (R Z6232 u64 64) u74 74),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3182 u64 64),(R Z7776 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4799 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1723,Z5535,Z1723,Z1723⟩,⟨(R u49 Z2498 49),Z6550,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3451⟩,⟨⟨(R u24 Z995 24),Z5089,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5737,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2652 u60 60),(R Z6700 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4211,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,Z5240,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6070,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z7523,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4604,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1508 29),Z5385,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6352,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3244,(R (R Z7822 u64 64) u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4824 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1758,Z5572,Z1758,Z1758⟩,⟨(R u113 Z2521 113),Z6586,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨(R u29 Z1057 29),Z5120,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1937,(R (R Z5786 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2731,(R (R Z6841 u68 68) u108 108),Z2731,Z2731⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4310,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1382 u28 28),Z5266,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6132,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R Z2993 u124 124),Z7559,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4751 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1556 29),Z5432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6392,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3319⟩,⟨⟨Z925,(R Z4858 u8 8),Z925,Z925⟩,⟨(R u103 Z1808 103),(R (R Z5644 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),Z6624,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩,⟨⟨Z1120,Z5150,Z1120,Z1120⟩,⟨Z1975,(R (R Z5861 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u120 Z2774 120),(R (R Z6864 u68 68) u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3988 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,Z5193,Z1186,Z1186⟩,⟨Z2030,(R Z5996 u68 68),Z2030,Z2030⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7029,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z281,Z4414,Z281,Z281⟩,⟨(R u29 Z1468 29),Z5317,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,(R Z6196 u74 74),Z2253,Z2253⟩,⟨(R Z3047 u124 124),(R Z7747 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4784 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R (R Z5496 u60 60) u124 124),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6442,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3373⟩,⟨⟨Z970,Z5064,Z970,Z970⟩,⟨Z1834,Z5710,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z6672 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4122,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2068 120),(R (R Z6028 u64 64) u68 68),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2877 120),(R Z7312 u75 75),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z299,Z4547,Z299,Z299⟩,⟨(R u93 Z1496 93),Z5352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R Z6256 u75 75),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3198,Z7789,Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4804 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1734,Z5540,Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z6560,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3456⟩,⟨⟨(R u24 Z1002 24),Z5095,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5742,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2661 120),(R Z6728 u68 68),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4250,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1330 u28 28),Z5246,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2150,Z6080,Z2150,Z2150⟩,⟨Z2942,Z7540,Z2942,Z2942⟩⟩,⟨⟨(R u103 Z342 103),Z4652,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1528 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6368,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,(R (R Z7826 u64 64) u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4836 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R (R Z5585 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2525 49),(R Z6598 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩,⟨⟨(R u93 Z1082 93),Z5129,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,Z5800,Z1956,Z1956⟩,⟨Z2752,(R (R Z6847 u64 64) u68 68),Z2752,Z2752⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4318,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1391 92),Z5278,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2199,(R Z6142 u108 108),Z2199,Z2199⟩,⟨Z2997,(R Z7613 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z466,(R Z4757 u8 8),Z466,Z466⟩,⟨(R u29 Z1566 29),Z5449,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R Z6400 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3324⟩,⟨⟨Z929,(R Z4874 u8 8),Z929,Z929⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z6632 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3596⟩,⟨⟨Z1139,Z5156,Z1139,Z1139⟩,⟨(R u103 Z2009 103),(R (R Z5872 u60 60) u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2778,(R Z6869 u68 68),Z2778,Z2778⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1144 u88 88),Z5164,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2019 103),(R Z5960 u68 68),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2802,Z6950,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1412 u75 75),Z5297,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2215,Z6154,Z2215,Z2215⟩,⟨Z3016,(R Z7622 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R Z483 u12 12),(R Z4769 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1582 93),Z5462,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6418,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3333⟩,⟨⟨Z934,(R (R (R Z4895 u8 8) u60 60) u124 124),Z934,Z934⟩,⟨Z1823,Z5662,Z1823,Z1823⟩,⟨(R u49 Z2577 49),(R Z6644 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4006 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1197 u88 88),Z5202,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6006 u68 68),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u103 Z2829 103),(R Z7153 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z287,Z4469,Z287,Z287⟩,⟨(R u93 Z1485 93),Z5328,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),(R Z6212 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7754,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4789 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5507 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3390⟩,⟨⟨Z985,Z5072,Z985,Z985⟩,⟨Z1845,(R (R Z5722 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z6682,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4178 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),Z5230,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2075 120),Z6046,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7390 u75 75),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4566,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1501 29),Z5372,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z6270 u75 75),Z2329,Z2329⟩,⟨Z3209,(R Z7801 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4814 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1750,(R (R Z5548 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z6572,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3464⟩,⟨⟨(R u92 Z1024 92),Z5105,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z1917 109),(R (R Z5751 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R (R Z6805 u64 64) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4272,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1346 92),Z5256,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2170,Z6092,Z2170,Z2170⟩,⟨Z2978,(R Z7545 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z347,(R (R Z4698 u60 60) u124 124),Z347,Z347⟩,⟨(R u93 Z1534 93),Z5417,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R Z6376 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u120 Z3299 120),Z7835,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z906,(R Z4847 u8 8),Z906,Z906⟩,⟨(R Z1788 u39 39),(R (R Z5605 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6606,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3545⟩,⟨⟨(R u24 Z1096 24),Z5137,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1967,(R (R Z5840 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u120 Z2763 120),(R (R Z6855 u64 64) u68 68),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1148,Z5177,Z1148,Z1148⟩,⟨(R u103 Z2023 103),(R Z5974 u68 68),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6958 u64 64),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z255,Z4382,Z255,Z255⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5304 u60 60) u124 124),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6166 u64 64),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3038,(R Z7734 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z530,(R Z4773 u8 8),Z530,Z530⟩,⟨(R u93 Z1592 93),Z5467,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6426,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩,⟨⟨Z957,Z5057,Z957,Z957⟩,⟨Z1827,(R (R Z5677 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z6654,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4015 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1202 24),Z5208,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2060 103),(R Z6014 u68 68),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u103 Z2833 103),(R Z7169 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z292,Z4529,Z292,Z292⟩,⟨(R u93 Z1489 93),Z5334,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6220 u74 74),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7770,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4796 u8 8) u60 60) u124 124),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5529 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2494 49),(R Z6544 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3425⟩,⟨⟨(R u24 Z990 24),Z5082,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1865 u108 108),Z5733,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6692,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3719⟩⟩,⟨⟨⟨Z88,Z4194,Z88,Z88⟩,⟨(R u93 Z1299 93),Z5236,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z6062,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7498,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z332,(R (R Z4580 u60 60) u124 124),Z332,Z332⟩,⟨(R u29 Z1505 29),(R (R Z5379 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R Z6278 u75 75),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,Z7810,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z827 80),(R Z4819 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1754,(R (R Z5556 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6580,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨(R u29 Z1044 29),Z5116,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R (R Z5776 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4290,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨(R (R Z2185 u74 74) u108 108),Z6118,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2990,Z7552,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4727 u60 60) u124 124),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨Z2381,Z6384,Z2381,Z2381⟩,⟨(R Z3313 u124 124),(R Z7848 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z921,(R Z4853 u8 8),Z921,Z921⟩,⟨(R u103 Z1798 103),(R (R Z5614 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),Z6614,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3559⟩,⟨⟨(R u24 Z1108 24),Z5146,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1972,(R (R Z5851 u60 60) u124 124),Z1972,Z1972⟩,⟨(R u120 Z2771 120),(R Z6860 u68 68),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3985 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1158 24),(R (R Z5190 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2027 103),(R Z5990 u68 68),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2818 120),(R Z7019 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4395,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5313,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R Z2241 u75 75),(R Z6182 u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3044,Z7742,Z3044,Z3044⟩⟩,⟨⟨Z618,(R (R (R Z4781 u8 8) u60 60) u124 124),Z618,Z618⟩,⟨Z1604,Z5475,Z1604,Z1604⟩,⟨(R (R Z2458 u16 16) u64 64),Z6434,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3357⟩,⟨⟨Z967,Z5061,Z967,Z967⟩,⟨Z1831,(R (R Z5699 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z6662,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4040 u8 8) u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5213,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z6022 u68 68),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2871 120),(R (R (R Z7277 u64 64) u74 74) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z296,(R (R Z4543 u60 60) u124 124),Z296,Z296⟩,⟨(R u93 Z1493 93),Z5339,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z6238 u75 75),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,(R Z7777 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z758 80),(R Z4801 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1729,Z5536,Z1729,Z1729⟩,⟨(R u49 Z2499 49),Z6552,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3452⟩,⟨⟨(R u24 Z996 24),Z5090,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5738,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6708 u64 64),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4242 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1317,Z5241,Z1317,Z1317⟩,⟨(R u109 Z2128 109),Z6072,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z7531,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4614,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1509 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6362,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,(R Z7823 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4825 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1759,(R (R Z5574 u60 60) u124 124),Z1759,Z1759⟩,⟨Z2522,Z6588,Z2522,Z2522⟩,Z3498⟩,⟨⟨(R u93 Z1070 93),Z5121,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R (R Z5787 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2734,(R Z6842 u68 68),Z2734,Z2734⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4312,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1383 u28 28),Z5267,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R Z7605 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4752 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1557 29),Z5434,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6394,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3320⟩,⟨⟨Z926,(R (R (R Z4865 u8 8) u60 60) u124 124),Z926,Z926⟩,⟨(R u103 Z1809 103),(R (R Z5651 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),(R Z6626 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨Z1127,Z5152,Z1127,Z1127⟩,⟨Z1976,(R (R Z5866 u60 60) u124 124),Z1976,Z1976⟩,⟨(R u120 Z2775 120),(R (R Z6865 u68 68) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3990 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1190,Z5194,Z1190,Z1190⟩,⟨Z2041,(R Z5998 u68 68),Z2041,Z2041⟩,⟨(R u120 Z2822 120),Z7087,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z282,Z4418,Z282,Z282⟩,⟨(R u29 Z1469 29),Z5318,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6200 u74 74),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),(R Z7748 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4785 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u92 Z1639 92),Z5497,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u80 Z2471 80),Z6444,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3375⟩,⟨⟨Z979,Z5066,Z979,Z979⟩,⟨Z1835,(R (R Z5714 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2612 113),Z6674,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4126,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1260 29),Z5223,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2069,Z6030,Z2069,Z2069⟩,⟨(R u120 Z2878 120),(R (R Z7370 u75 75) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z300,Z4550,Z300,Z300⟩,⟨(R u93 Z1497 93),Z5358,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z6260 u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,(R Z7790 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4806 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1735,Z5541,Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6564,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩,⟨⟨Z1005,Z5096,Z1005,Z1005⟩,⟨(R u109 Z1905 109),(R (R Z5744 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2666 120),(R Z6798 u68 68),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4254,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 Z1335 92),Z5247,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2151,Z6082,Z2151,Z2151⟩,⟨Z2946,Z7541,Z2946,Z2946⟩⟩,⟨⟨Z343,(R (R Z4662 u60 60) u124 124),Z343,Z343⟩,⟨(R u93 Z1530 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6370,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,(R (R Z7831 u64 64) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4837 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z5598,Z1763,Z1763⟩,⟨(R u49 Z2526 49),(R Z6599 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩,⟨⟨(R u93 Z1083 93),Z5131,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,(R (R Z5804 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2754,(R Z6848 u68 68),Z2754,Z2754⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4326,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1393 92),(R (R Z5282 u60 60) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2205,Z6146,Z2205,Z2205⟩,⟨(R Z2998 u124 124),(R Z7614 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z476,(R (R (R Z4765 u8 8) u60 60) u124 124),Z476,Z476⟩,⟨(R u29 Z1567 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6410,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3325⟩,⟨⟨Z930,(R (R (R Z4886 u8 8) u60 60) u124 124),Z930,Z930⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R Z6634 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨Z1140,Z5158,Z1140,Z1140⟩,⟨(R u103 Z2010 103),Z5935,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2779,(R (R Z6873 u64 64) u68 68),Z2779,Z2779⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1145 u88 88),Z5172,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2020 103),(R (R Z5962 u68 68) u74 74),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2805,Z6951,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z233 65),Z4336,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1440 92),(R (R Z5300 u60 60) u124 124),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨Z3018,Z7625,Z3018,Z3018⟩⟩,⟨⟨Z524,(R Z4770 u8 8),Z524,Z524⟩,⟨(R u93 Z1583 93),Z5463,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6420,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3337⟩,⟨⟨Z936,(R (R (R Z4901 u8 8) u60 60) u124 124),Z936,Z936⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R Z6648 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4007 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1198 u88 88),(R (R Z5205 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2057 103),(R Z6008 u68 68),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2830 103),(R Z7155 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z289,(R (R Z4503 u60 60) u124 124),Z289,Z289⟩,⟨(R u93 Z1486 93),Z5329,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R Z6214 u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7761,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4790 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5518 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),Z6538,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3412⟩,⟨⟨Z986,Z5074,Z986,Z986⟩,⟨Z1847,Z5723,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6684,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4179 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7493,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4568,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1502 29),Z5373,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z6272 u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R (R Z7802 u64 64) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4815 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1751,Z5549,Z1751,Z1751⟩,⟨(R u113 Z2513 113),(R Z6574 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3465⟩,⟨⟨(R u92 Z1030 92),Z5106,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u49 Z2693 49),(R (R Z6811 u68 68) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4276,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1348 92),Z5257,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2179,(R Z6098 u64 64),Z2179,Z2179⟩,⟨Z2979,(R Z7546 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4699 u60 60) u124 124),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1535 93),Z5420,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6378,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u120 Z3304 120),(R Z7841 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z907,(R Z4848 u8 8),Z907,Z907⟩,⟨Z1789,Z5606,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6608,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3546⟩,⟨⟨(R u24 Z1099 24),Z5141,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1968,(R (R Z5844 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u120 Z2764 120),(R (R Z6856 u68 68) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1149 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2024 103),(R Z5976 u68 68),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2815 120),Z7004,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z256,Z4384,Z256,Z256⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5310 u60 60) u124 124),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6168 u64 64),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3041,Z7735,Z3041,Z3041⟩⟩,⟨⟨Z531,(R Z4774 u8 8),Z531,Z531⟩,⟨(R u93 Z1593 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6428,Z2435,Z2435⟩,Z3352⟩,⟨⟨Z958,Z5058,Z958,Z958⟩,⟨Z1828,(R (R Z5690 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6656,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3637⟩⟩,⟨⟨⟨Z35,(R (R (R Z4037 u8 8) u60 60) u124 124),Z35,Z35⟩,⟨(R u24 Z1203 24),Z5209,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2061 103),(R Z6016 u68 68),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2867 120),(R Z7207 u74 74),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z293,Z4531,Z293,Z293⟩,⟨(R u93 Z1490 93),Z5335,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z6224 u74 74),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z7771,Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z4797 u8 8),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5531,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),Z6546,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3427⟩,⟨⟨Z992,(R (R Z5085 u60 60) u124 124),Z992,Z992⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5735 u60 60) u124 124),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6694,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4206,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1304,Z5237,Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6066,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z7499,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4583,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1506 29),Z5380,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R Z6292 u64 64) u75 75),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3242,(R Z7816 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4820 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5557,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6582,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩,⟨⟨(R u29 Z1050 29),Z5117,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1934,(R (R Z5780 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2719 113),(R Z6839 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4304 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R (R Z2186 u74 74) u108 108),Z6120,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2991,Z7554,Z2991,Z2991⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4730,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩,Z3317⟩,⟨⟨Z922,(R (R (R Z4856 u8 8) u60 60) u124 124),Z922,Z922⟩,⟨Z1799,(R (R Z5622 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6616,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩,⟨⟨(R u24 Z1111 24),Z5147,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1973,Z5852,Z1973,Z1973⟩,⟨(R u120 Z2772 120),(R (R Z6862 u64 64) u68 68),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R (R Z5191 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2028 103),(R Z5992 u68 68),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7022,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z276,(R (R Z4409 u60 60) u124 124),Z276,Z276⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5315,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨Z2243,(R Z6184 u74 74),Z2243,Z2243⟩,⟨Z3045,Z7743,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4782 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R (R Z5478 u60 60) u124 124),Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u64 64),Z6436,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z968,Z5062,Z968,Z968⟩,⟨Z1832,Z5701,Z1832,Z1832⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5215,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u103 Z2065 103),(R Z6024 u68 68),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2872 120),(R Z7278 u74 74),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z297,Z4545,Z297,Z297⟩,⟨(R u93 Z1494 93),Z5342,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R Z6242 u75 75),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3195,(R (R Z7781 u64 64) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z776 u75 75),(R Z4802 u8 8),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1730,Z5537,Z1730,Z1730⟩,⟨(R u49 Z2505 49),Z6554,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3454⟩,⟨⟨Z999,Z5092,Z999,Z999⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5740 u60 60) u124 124),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6712 u64 64),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4243 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,(R (R Z5244 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2133,(R Z6074 u108 108),Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z7534,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z340,Z4615,Z340,Z340⟩,⟨(R u29 Z1510 29),Z5389,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6364,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3259,(R Z7824 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4827 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,(R (R Z5578 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2523 49),Z6592,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨(R u93 Z1076 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5797,Z1943,Z1943⟩,⟨Z2742,(R Z6843 u68 68),Z2742,Z2742⟩,Z3799⟩⟩,⟨⟨⟨Z194,Z4314,Z194,Z194⟩,⟨(R u92 Z1388 92),(R (R Z5274 u60 60) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2197,Z6138,Z2197,Z2197⟩,⟨(R Z2995 u124 124),Z7608,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4754 u8 8),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6396,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3321⟩,⟨⟨Z927,(R Z4869 u8 8),Z927,Z927⟩,⟨(R u103 Z1810 103),Z5652,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2555 113),(R Z6628 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨Z1128,(R (R Z5154 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u103 Z2004 103),(R (R Z5867 u60 60) u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2776 120),(R (R Z6866 u68 68) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3992 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5197,Z1193,Z1193⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6000 u68 68),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7099,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z283,Z4425,Z283,Z283⟩,⟨(R u29 Z1476 29),Z5321,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6204 u74 74),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3049 u124 124),(R Z7749 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4786 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5498,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u80 Z2477 80),(R Z6446 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3382⟩,⟨⟨Z980,Z5067,Z980,Z980⟩,⟨Z1836,Z5715,Z1836,Z1836⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1261 29),Z5224,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u120 Z2070 120),Z6032,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2880 120),(R (R Z7380 u75 75) u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z314,Z4553,Z314,Z314⟩,⟨(R u93 Z1498 93),Z5367,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R Z6262 u75 75),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,(R Z7797 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4807 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1736,Z5542,Z1736,Z1736⟩,⟨(R u113 Z2509 113),(R Z6566 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3460⟩,⟨⟨(R u24 Z1008 24),(R (R Z5099 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1906 109),Z5745,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2667 120),(R (R Z6799 u68 68) u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4258,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 Z1337 92),Z5251,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2152,Z6084,Z2152,Z2152⟩,⟨Z2965,Z7542,Z2965,Z2965⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4663 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1531 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6371,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3292 120),(R (R Z7832 u64 64) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z883,(R Z4838 u8 8),Z883,Z883⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z6600 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩,⟨⟨(R u93 Z1088 93),Z5132,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1962,(R (R Z5808 u60 60) u124 124),Z1962,Z1962⟩,⟨(R Z2757 u56 56),(R (R Z6849 u68 68) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4330,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u92 Z1395 92),Z5284,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨Z2999,(R (R Z7617 u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z477,(R Z4766 u8 8),Z477,Z477⟩,⟨(R u29 Z1568 29),Z5457,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6412,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3327⟩,⟨⟨Z931,(R Z4887 u8 8),Z931,Z931⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨Z2574,(R Z6636 u108 108),Z2574,Z2574⟩,Z3614⟩,⟨⟨Z1141,Z5159,Z1141,Z1141⟩,⟨(R u103 Z2013 103),(R Z5954 u68 68),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2780,(R Z6876 u68 68),Z2780,Z2780⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31760 ok31760)
