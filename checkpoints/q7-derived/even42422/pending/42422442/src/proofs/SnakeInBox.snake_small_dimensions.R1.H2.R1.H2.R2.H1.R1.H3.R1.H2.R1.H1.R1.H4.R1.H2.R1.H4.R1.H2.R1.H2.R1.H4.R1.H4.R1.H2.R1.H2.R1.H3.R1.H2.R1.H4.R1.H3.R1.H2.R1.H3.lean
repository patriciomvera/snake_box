import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s34621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 6641539521041959993372) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 1130531059214909452) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 1153051256106614792) (lf 16040911047) (lf 16040911047))) (node (node (lf 13355901063) (lf 878307490923020316) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125925) (lf 9298077833243826683932) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 1062934734277804054) (lf 1679437) (lf 1679437)) (node (lf 17248886993) (lf 972891878788300822) (lf 17248886993) (lf 17248886993))) (node (node (lf 25840603750411) (lf 963875884313002048) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 7896125292435443646508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 188024407908422) (lf 140754334187576) (lf 188024407908422) (lf 188024407908422)) (node (lf 2072701) (lf 1044953873154637880) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 819750799357165614) (lf 14429642899) (lf 14429642899)) (node (lf 2056347) (lf 9371900864724097204300) (lf 2056347) (lf 2056347)) (node (lf 17248821457) (lf 1130534363923857512) (lf 17248821457) (lf 17248821457)) (node (lf 3309861) (lf 140753059381352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 774704903049543708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 1130511268139532302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 972891878117212172) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907717) (lf 878300893987373086) (lf 9731907717) (lf 9731907717)) (node (lf 7449468943) (lf 9372080982320913285148) (lf 7449468943) (lf 7449468943)) (node (lf 1062963875027697804) (lf 1062939682415673380) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7852679221) (lf 7674728330355460833316) (lf 7852679221) (lf 7852679221))) (node (node (lf 783713206178758790) (lf 954875284275494988) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 918829986730311726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 1130538759554515012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099733975230) (lf 8707800059272789360708) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1237129) (lf 963869285968166964) (lf 1237129) (lf 1237129)) (node (lf 12685058221) (lf 698136016694919176) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 1130537662861443182) (lf 1925351) (lf 1925351)) (lf 3375413))) (node (node (node (lf 4630683653) (lf 100065222352950) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 6715425576528734748700) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 738675560972320788) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484301) (lf 7305739393590442262542) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 900814488306475052) (lf 13624270987) (lf 13624270987)) (node (lf 167130062766124) (lf 7896071241543333707806) (lf 167130062766124) (lf 167130062766124)) (node (lf 123709085556937) (lf 1130517866820010022) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 1044953871812460580) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 918820095554846748) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 8265105214304626065460) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1130538759688732742) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 8707800060372300988486) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 954868683783176256) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 1130517864806744072) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 7674584199774221926408) (lf 7315693637) (lf 7315693637)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 123156242235488) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 864776895597117468) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1098963531162615828) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 972867689397911572) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743109) (lf 819754099167117364) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638464533) (lf 7379508371979579588652) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 891813891691561016) (lf 1744981) (lf 1744981)) (node (lf 1144050111280234678) (lf 1071975469710950438) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12147925125) (lf 1008893187614048286) (lf 12147925125) (lf 12147925125)) (node (lf 417835) (lf 9298077853035035983936) (lf 417835) (lf 417835)) (node (lf 630813) (lf 140754334384208) (lf 630813) (lf 630813)) (node (lf 3244303) (lf 1044953874765250640) (lf 3244303) (lf 3244303))) (node (node (lf 1581215) (lf 116557896908878) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 698139315498287116) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1153030365385375752) (lf 1892455) (lf 1892455)) (lf 3375457)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 7526983236581629083676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1098963530625744908) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 972859992279531532) (lf 15503777959) (lf 15503777959))) (node (node (lf 145136138895364) (lf 954852741669879836) (lf 145136138895364) (lf 145136138895364)) (node (lf 846771849111306380) (lf 1008892084881047580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1130538756467507222) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753462198480) (lf 1153049058022850582) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9961593105863866925062) (lf 918844280247222307) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857884217955877012) (lf 8265105209906579554348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1130517868833275972) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153060609606975676) (lf 1153049060304551992) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642887) (lf 95667175931950) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 9371954907919625748556) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 1130538761970434152) (lf 942181) (lf 942181)) (node (lf 3227943) (lf 140753462034542) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 89620667826204) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9297933718055750565916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 1130517865209397262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792233005) (lf 140751985016844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 900827138461597726) (lf 13490004101) (lf 13490004101)) (node (lf 131403384971431) (lf 7895981169550786134046) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 1098968479434702884) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664576213) (lf 8707755005684329529380) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956873) (lf 139651063988302) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 9371954891426951331886) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 1130517868967493702) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304359002337) (lf 1062968272469459012) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14564139159) (lf 864791193677463606) (lf 14564139159) (lf 14564139159)) (node (lf 16980091053) (lf 1130485978969063432) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 140754334629998) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 109962102702152) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 7822230220953321111580) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 882790749048438804) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590573) (lf 1153030365788028942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957888523) (lf 94568939372588) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 8265060166213724373022) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 1130531060959739942) (lf 14027432081) (lf 14027432081)) (node (lf 8523800631) (lf 1108004266595762212) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1008892088102420508) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331252) (lf 8265006136212335362102) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1728667) (lf 138003206504528) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 1062968272603676742) (lf 3482023) (lf 3482023))) (node (node (lf 1279055281468375052) (lf 1144019868133081152) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12819292319) (lf 1130531058946473992) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1153022668803866632) (lf 6778560549) (lf 6778560549)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 139648916652158) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 9298023790048298139676) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 1130493676490096662) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773485231) (lf 1062968269248233492) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552868493) (lf 900827139937992756) (lf 112711552868493) (lf 112711552868493)) (node (lf 93089501971846011145191444) (lf 9371756731943835041836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 138003206307896) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913385) (lf 9076861025044543668262) (lf 7986913385) (lf 7986913385))) (node (node (lf 117108525670533) (lf 810742500590780460) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 8265096213702441074752) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 138004548747372) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 1108004269548552272) (lf 3162391) (lf 3162391))) (node (node (lf 1581213) (lf 139647641436238) (lf 1581213) (lf 1581213)) (node (lf 1614019) (lf 747682759690207244) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 9076734907762302648328) (lf 7047274535) (lf 7047274535)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 8264852999531353325596) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 698139315632504846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 972867688861040652) (lf 15638257865) (lf 15638257865))) (node (node (lf 145140366778374) (lf 1008895937198424092) (lf 145140366778374) (lf 145140366778374)) (node (lf 8707709974640019669132) (lf 8265096193911231774748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 882795697320525860) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 7674593222366639472676) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387271) (lf 109962102161480) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 7379517380278345973806) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 1130531062973005892) (lf 135804116164807) (lf 135804116164807)) (node (lf 210015244697662) (lf 1153056756886061112) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 118209782145171) (lf 1135002773273673774) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 8265105231896812109908) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 1130534364192292972) (lf 843843) (lf 843843)) (node (lf 3391789) (lf 9076861061328427384936) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 107213927612460) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 7379481341585722294300) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575395639430) (lf 1062934733740933134) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726093) (lf 1153003977508569102) (lf 15906726093) (lf 15906726093))) (node (node (lf 1646729) (lf 1008895937332641822) (lf 1646729) (lf 1646729)) (node (lf 131404458745999) (lf 7822203200455068467230) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504262754050629646) (lf 140748495478820) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 139104664461493) (lf 1153030367264423972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114908697043081) (lf 1135030264486920288) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968320663) (lf 8265006135112823734324) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 1130531063107223622) (lf 14564384969) (lf 14564384969)) (node (lf 141304358772929) (lf 8707908145663846449220) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14564139157) (lf 954863186225037366) (lf 14564139157) (lf 14564139157)) (node (lf 4362592303) (lf 1130494775062216712) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 140754334679156) (lf 1990819) (lf 1990819)) (lf 3522875))) (node (node (node (lf 13221601413) (lf 112163273441356) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 9371756723147742019612) (lf 101166211170440) (lf 101166211170440)) (node (lf 119311039013063) (lf 936833944576983060) (lf 119311039013063) (lf 119311039013063)) (node (lf 1957999) (lf 1071975468100337678) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 900815587817930787) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 9298167906335885885470) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 1098969578946330662) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140204310421687) (lf 972878685722312742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10537312403) (lf 783713206245113886) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 8265096208204882935862) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 1130533262801600592) (lf 794709) (lf 794709)) (node (lf 3227913) (lf 140751985492038) (lf 3227913) (lf 3227913))) (node (node (lf 157234323775510) (lf 1135017066924834888) (lf 157234323775510) (lf 157234323775510)) (node (lf 17114325151) (lf 1130534357481406472) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 8560172030501967134728) (lf 15638241445) (lf 15638241445)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 878296495806578716) (lf 9597689991) (lf 9597689991)) (node (lf 7315234859) (lf 7896107269240841109532) (lf 7315234859) (lf 7315234859)) (node (lf 8560226109437932765320) (lf 1130511268676403222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248936173) (lf 7305649325995941199894) (lf 17248936173) (lf 17248936173))) (node (node (lf 112711552966797) (lf 864791194952532022) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573477) (lf 8265006130714777223212) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 1130533261190987832) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105818216) (lf 1153029269094957112) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 30238650327059) (lf 918828891647868972) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 9298167925027583557696) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 138005085618292) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 9076861048134287851600) (lf 3408159) (lf 3408159))) (node (node (lf 1843393) (lf 1008923973939626070) (lf 1843393) (lf 1843393)) (node (lf 1613893) (lf 1130511268005314572) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1098997065461956616) (lf 7986798663) (lf 7986798663)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 43435608825863) (lf 1130493675953225742) (lf 43435608825863) (lf 43435608825863)) (node (lf 1908937) (lf 972886380558991372) (lf 1908937) (lf 1908937))) (node (node (lf 110510650499207) (lf 1144021518205829148) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449468971) (lf 9298122869240100470812) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323533) (lf 118758262923300) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 972878685588095012) (lf 16577880243) (lf 16577880243))) (node (node (lf 711647915559436422) (lf 963880284506996808) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93694038668630720082395158) (lf 8265006131814288850990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 1130534361507938372) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358953183) (lf 9076689904751377694788) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 7896026205551422750854) (lf 900818891184865332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 9371954913417183887446) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 1130538762238869612) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 9076897092324469669996) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 107214061830190) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 7895990175650529263644) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1107970730014720014) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 8781388847497343172622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 878297596391964716) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 7822239229252087496734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 1130511269750145062) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513980596) (lf 8781587017975575740452) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 810733704497758236) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 8265060178308352278580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 1130534361642156102) (lf 15101272265) (lf 15101272265)) (node (lf 1157564759124213952) (lf 1153052359644790852) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 14564139145) (lf 1144014370574942262) (lf 14564139145) (lf 14564139145)) (node (lf 8523341879) (lf 1130511267736879112) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 6789041405042750504968) (lf 7852597349) (lf 7852597349)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 116559172468820) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127555698213000) (lf 8264961085922410414108) (lf 127555698213000) (lf 127555698213000)) (node (lf 128106595147913) (lf 1130531059751780372) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 9076861011850404134926) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049483) (lf 95668451000366) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 7527055302971760164908) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 140748629696550) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 972891879862042662) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136283283) (lf 918821195066474526) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515701) (lf 8265042170506912530496) (lf 1515701) (lf 1515701)) (node (lf 696397) (lf 1130537660848177232) (lf 696397) (lf 696397)) (node (lf 3195149) (lf 9076870049835984470086) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140077751713934) (lf 963882480107700300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 1130538755527983112) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 7674737322161552801800) (lf 16443547845) (lf 16443547845)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 810737553593761820) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 918820091125661724) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 118757658902550) (lf 15772262603) (lf 15772262603)) (node (lf 17248936145) (lf 972868789043773462) (lf 17248936145) (lf 17248936145))) (node (node (lf 7527046286980976582794) (lf 1144021519950659638) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915996881045) (lf 9298059827641410191404) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098995421161226388) (lf 1130537659237564472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072827) (lf 1153030368606601272) (lf 2072827) (lf 2072827))) (node (node (lf 10256632915856606773254) (lf 1008900884195442732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466523) (lf 1008918473160114252) (lf 1466523) (lf 1466523)) (node (lf 17248821471) (lf 17181925592) (lf 17248821471) (lf 17248821471)) (node (lf 3178789) (lf 1062977069904658536) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 1144037460319125600) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 1130517865075179532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1153049057083326472) (lf 16577798375) (lf 16577798375)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3244399) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 6715326497336932417564) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1062934733606715404) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 1153052355618258952) (lf 16040911015) (lf 16040911015))) (node (node (lf 13356032135) (lf 900827138327379996) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 9371864809538799108124) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1071941933532561430) (lf 59928820162629) (lf 59928820162629)) (node (lf 1153052362330144976) (lf 1044953870872936470) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 43432789794827) (lf 963877535526600768) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 188024407908374) (lf 891820488761327684) (lf 188024407908374) (lf 188024407908374)) (node (lf 141304224719085) (lf 1098997068683182136) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282224791) (lf 864786795630952494) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 8265105227498765598796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564909264) (lf 1099005862830047336) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326245) (lf 1099008065946943596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109418018) (lf 7822194192156302082076) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 891797947900542990) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 1044953870201847820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499205) (lf 819744752982736926) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049777679) (lf 7379472335485979164702) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 1130533259848810532) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566549) (lf 972885282657959972) (lf 8389566549) (lf 8389566549))) (node (node (lf 79724190736521) (lf 1008918477656555596) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 8265060175009817395246) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 140750642962500) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099197104318) (lf 9076734940747651481668) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1515671) (lf 1008905282241953844) (lf 1515671) (lf 1515671)) (node (lf 12685058205) (lf 1130481580922486792) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 1108016360619688046) (lf 1990887) (lf 1990887)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 105564056191040) (lf 4630814725) (lf 4630814725)) (node (lf 12416508041) (lf 7379508363183486566428) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 1130493676355878932) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484269) (lf 7674674275065304383502) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624500363) (lf 900827139401121836) (lf 13624500363) (lf 13624500363)) (node (lf 20401471532) (lf 8265006123018195828766) (lf 20401471532) (lf 20401471532)) (node (lf 14027432137) (lf 118758397141030) (lf 14027432137) (lf 14027432137)) (node (lf 8523800691) (lf 1062968270321975332) (lf 8523800691) (lf 8523800691))) (node (node (lf 14161191059) (lf 85771571281948) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9298167918430513791028) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 140750777180230) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 9076734941847163109446) (lf 3293443) (lf 3293443))) (node (node (lf 1269899) (lf 963875883037933632) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 118757658787848) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 8707601867903835865096) (lf 7315693605) (lf 7315693605)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 123158389719136) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 7822284264148849655836) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1107970730417373204) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718439) (lf 972885281584218132) (lf 17114718439) (lf 17114718439))) (node (node (lf 112709673787525) (lf 878301994975412276) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704818709) (lf 1130512370469748792) (lf 5704818709) (lf 5704818709)) (node (lf 1112522164304265398) (lf 1108004266729979942) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14295408773) (lf 1134993977180651550) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371881738282) (lf 954868679756595264) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1024029) (lf 127557845606504) (lf 1024029) (lf 1024029)) (node (lf 3326223) (lf 1062968273274765392) (lf 3326223) (lf 3326223))) (node (node (lf 1843359) (lf 117657408553038) (lf 1843359) (lf 1843359)) (node (lf 1153027620231151800) (lf 698140415009931276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 972891877848776712) (lf 7449944167) (lf 7449944167)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 10773348927598900822020) (lf 711654508266242076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 1130537656284774412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 6789140486433576091660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1188989884648439812) (lf 954870333855924252) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 1134992876326469660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082885) (lf 140754333909014) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753462165712) (lf 9076861016248450646038) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9961593105864873598986) (lf 918844286085726280) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9002857885867424645268) (lf 9298167914032467279916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 118760410406980) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606910140) (lf 9003074058645175894072) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14429905047) (lf 954858788178526254) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 1008922871206674510) (lf 4362575901) (lf 4362575901)) (node (lf 827459) (lf 140753058881640) (lf 827459) (lf 827459)) (node (lf 3260711) (lf 1108019663248212084) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 107212853870620) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 9371720694350722990108) (lf 12282355879) (lf 12282355879)) (node (lf 963880284776317062) (lf 118757658837006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13429788191944845590604) (lf 9076861010750892507148) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1187977) (lf 89620801503262) (lf 1187977) (lf 1187977)) (node (lf 105015105872015) (lf 8264916051025648255006) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 1130537657895387172) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664576181) (lf 8781541981979301953572) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114908697059465) (lf 1008922875703066708) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 7379517383576880857140) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441764553) (lf 118760544624710) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304359002305) (lf 1071975471724216388) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1220745) (lf 900819990696493110) (lf 1220745) (lf 1220745)) (node (lf 16980091037) (lf 738675560167014408) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 1108019659154571380) (lf 1925315) (lf 1925315)) (lf 3309881))) (node (node (node (lf 13221568645) (lf 109964250185800) (lf 13221568645) (lf 13221568645)) (node (lf 15637880997) (lf 7896017197248293535772) (lf 15637880997) (lf 15637880997)) (node (lf 119310502125765) (lf 1130511268542185492) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497500845) (lf 972891878251429902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42333143932933) (lf 107213927071788) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557187603) (lf 8265096195010743402526) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 1062940781927301158) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 140751985213476) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509587) (lf 1134992877669023772) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639157) (lf 7896107283534492270646) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1044949473161969744) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 1071975471858434118) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 918844284810657864) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 1062934733338279944) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 7305793433487435923464) (lf 15906709733) (lf 15906709733)) (lf 3227975))) (node (node (node (lf 2617434119) (lf 139651064135806) (lf 2617434119) (lf 2617434119)) (node (lf 15771984011) (lf 9371810766343270563868) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906121) (lf 747682760361295894) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773452463) (lf 9076861015148939018260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 954862087988478004) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 7527091331768779194412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 1044936279022436408) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913337) (lf 1153052357631524902) (lf 7986913337) (lf 7986913337))) (node (node (lf 117110136348821) (lf 819749699845537836) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 9298113881832055013440) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 130856380489838) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 140751985573968) (lf 3277079) (lf 3277079))) (node (node (lf 1843357) (lf 1008922874427998292) (lf 1843357) (lf 1843357)) (node (lf 1630403) (lf 1130494775330652172) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 1153035862943596552) (lf 7986864231) (lf 7986864231)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 9297870667660967264284) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 698140415144149006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908967) (lf 1153011673955860492) (lf 1908967) (lf 1908967))) (node (node (lf 145140366778372) (lf 1008913529384468508) (lf 145140366778372) (lf 145140366778372)) (node (lf 1062952877763625100) (lf 9298113862040845713436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 1130511269615927332) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662547) (lf 972868789983297572) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938927759) (lf 109964249645128) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508519) (lf 7527091332868290822190) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 1062957274601717828) (lf 118211661586583) (lf 118211661586583)) (node (lf 210015244632126) (lf 7674737355146901635140) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 100615985488007) (lf 1144009972528431150) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 9298167936022699835476) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 1099008061853302892) (lf 843811) (lf 843811)) (node (lf 3457327) (lf 1153055660595642472) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 95667175669795) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 7527055294175667142684) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1071941932995690510) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 6125057700878335901710) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 1135014319085289502) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 8264925058224903012382) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 140754334023716) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 972891879727824932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026940557) (lf 711654512695427100) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 9298023803242437673012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 1062958374113345606) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249050849) (lf 9076843027138708570180) (lf 17249050849) (lf 17249050849))) (node (node (lf 1515657) (lf 963870385479794742) (lf 1515657) (lf 1515657)) (node (lf 4362592287) (lf 828747552714588168) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 140754334695542) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 10939924558) (lf 11074183301) (lf 11074183301)) (node (lf 127555698213028) (lf 7084369465202851627036) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107132035271) (lf 118757658886164) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438291503) (lf 1108004265119367182) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86321394720907) (lf 900827139535339566) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308936883) (lf 9371954882630858309662) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1130537658029604902) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 972885282792177702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12147925139) (lf 810734804009386014) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 8265105215404137693238) (lf 1515703) (lf 1515703)) (node (lf 794701) (lf 1071971070926241872) (lf 794701) (lf 794701)) (node (lf 3260681) (lf 1153049061244076102) (lf 3260681) (lf 3260681))) (node (node (lf 157234323775502) (lf 1144024266179592264) (lf 157234323775502) (lf 157234323775502)) (node (lf 1581121) (lf 1098963530357309448) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 8707745983091911983112) (lf 16443613413) (lf 16443613413)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 783712100156727324) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 8265042150715703230492) (lf 3020201997) (lf 3020201997)) (node (lf 8560262138234951729288) (lf 891797948437413910) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960209) (lf 7674584207470803320854) (lf 16040960209) (lf 16040960209))) (node (node (lf 6346382602072256233604) (lf 900827140072210486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973625493) (lf 7527172396562072010796) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070630109380) (lf 1071957876786708536) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 206716105818168) (lf 7674737348549831868472) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 47830836371475) (lf 94567664304172) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564827) (lf 9371954901322555981888) (lf 1564827) (lf 1564827)) (node (lf 23623114832) (lf 135254427000950) (lf 23623114832) (lf 23623114832)) (node (lf 3440927) (lf 1153051260938453072) (lf 3440927) (lf 3440927))) (node (node (lf 1008911880251736208) (lf 1135024763506229334) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 46734412161093) (lf 891797947766325260) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 140751984984072) (lf 7986798631) (lf 7986798631)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 6715389547731715719196) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 747682759824424974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 8707754992490189996044) (lf 7449976939) (lf 7449976939))) (node (node (lf 1122439) (lf 774708756708950046) (lf 1122439) (lf 1122439)) (node (lf 3154436111) (lf 9371909845535072895004) (lf 3154436111) (lf 3154436111)) (node (lf 130305886822541) (lf 138003206144036) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 8707691955289546227748) (lf 16309182643) (lf 16309182643))) (node (node (lf 783705509597364358) (lf 1144024269602144328) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 7527172397661583638574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1098986071620747332) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310257855) (lf 1153030369411907652) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1237141) (lf 918833289694380084) (lf 1237141) (lf 1237141)) (node (lf 12953559213) (lf 9372081019704308629600) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 140753327317100) (lf 1990885) (lf 1990885)) (node (lf 3309873) (lf 1153056760375722092) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 98965710602275) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8264925057125391384604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 140747891392526) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484325) (lf 972868788506902542) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 810742501865848876) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 8264961087021922041886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 891803996086911014) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513849524) (lf 9002947946860493013028) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1543675923) (lf 819740903752515612) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 954862082686828596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638600) (lf 1098987171132375110) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162371) (lf 1153055658179723332) (lf 3162371) (lf 3162371))) (node (node (lf 972878684649324680) (lf 900825488254632000) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4228243487) (lf 891797947497889800) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 8707502788712033533960) (lf 7047258181) (lf 7047258181)) (lf 3506497))) (node (node (node (lf 1105927) (lf 116561319952468) (lf 1105927) (lf 1105927)) (node (lf 127555698196616) (lf 9297978754052024352796) (lf 127555698196616) (lf 127555698196616)) (node (lf 119311039013061) (lf 1062934734143586324) (lf 119311039013061) (lf 119311039013061)) (node (lf 13503584176538449985582) (lf 1153052356020912142) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112710479093899) (lf 107214061289518) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 783720898397323308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 140754334040102) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 1153035864956862502) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10537312389) (lf 86871082909726) (lf 10537312389) (lf 10537312389)) (node (lf 1581241) (lf 7822338327135587500096) (lf 1581241) (lf 1581241)) (node (lf 1024085) (lf 1107999867945271376) (lf 1024085) (lf 1024085)) (node (lf 3244301) (lf 1153052359779008582) (lf 3244301) (lf 3244301))) (node (node (lf 1302685) (lf 1008918476381487180) (lf 1302685) (lf 1302685)) (node (lf 12953575609) (lf 140747891343368) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 972886380290555912) (lf 16443547813) (lf 16443547813)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 878300893853155356) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 7822338307344378200092) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 138003206029334) (lf 13758980235) (lf 13758980235)) (node (lf 17248919785) (lf 972878684648570902) (lf 17248919785) (lf 17248919785))) (node (node (lf 7527046286980775231620) (lf 900827140743299136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702859460773) (lf 9371846803936382615596) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098997070629994644) (lf 1107986673805738040) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2089211) (lf 972891881070002232) (lf 2089211) (lf 2089211))) (node (node (lf 10256777031044682629126) (lf 1135001673762045996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056371) (lf 7896161338824648720460) (lf 2056371) (lf 2056371)) (node (lf 141302345441489) (lf 1062977065811017832) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195173) (lf 1071984269159415912) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 1144052853481914492) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 118757658820620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 8781713103371979554824) (lf 15638257863) (lf 15638257863)) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 7084261378811794538524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 1071941932861472780) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 1153055654153191432) (lf 16577781959) (lf 16577781959))) (node (node (lf 7305658333200028598407) (lf 918841536836894748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 954848888547295260) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1130534358420930582) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753462198504) (lf 1062968269382451222) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 43433863667727) (lf 1008911880586788928) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 1008900880974069804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1540295949585793046) (lf 1130512371275055172) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 141304224719037) (lf 1108004267937939512) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429708439) (lf 900815592649981998) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 9298122895628379537484) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 1108015265201700972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 7895981168451274506268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 1130512367651176462) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 1062968268711362572) (lf 1941613) (lf 1941613))) (node (node (lf 1122437) (lf 864780749256523806) (lf 1122437) (lf 1122437)) (node (lf 91277957943849737030778894) (lf 7527046288075924013086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027648652) (lf 1071946881670430756) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389566517) (lf 7674737337554715590692) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956877) (lf 1008918479804039244) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 8265096203806836424750) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 140754334285892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9408965512754617893054) (lf 1153035866970128452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1777815) (lf 1135006071808557108) (lf 1777815) (lf 1777815)) (node (lf 16980091061) (lf 698139315229851656) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 1130538762373087342) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 107215269789760) (lf 9463472261) (lf 9463472261)) (node (lf 15637880999) (lf 7527082315773431414812) (lf 15637880999) (lf 15637880999)) (node (lf 57729259970569) (lf 747682760227078164) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 972885281181564942) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 918828892922937388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 20401618990) (lf 9298023791147809767454) (lf 20401618990) (lf 20401618990)) (node (lf 114912724066449) (lf 138003206160422) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 1071975469576732708) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161436819) (lf 954848892573876252) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 9371954894725486215220) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 1153035867104346182) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1008911879311720512) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 138003205914632) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 1543626759) (lf 138549405024380) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 7896071240443822080028) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 140754333892628) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 972886381095862292) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 864790095440904244) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 8264952087519248678956) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 936849887965347896) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050110474928310) (lf 140751985229862) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14295670933) (lf 1144001176435408926) (lf 14295670933) (lf 14295670933)) (node (lf 1564861) (lf 1008911876090347584) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 138004280311912) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 1071975472529522768) (lf 3195157) (lf 3195157))) (node (node (lf 15100797073) (lf 123154966773838) (lf 15100797073) (lf 15100797073)) (node (lf 565315) (lf 738675560435449868) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 8560226073697495678984) (lf 7986815079) (lf 7986815079)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 7822131141761518780444) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 1107970729880502284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841))) (node (node (lf 1188989884648439812) (lf 963859940924637212) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062944631225090188) (lf 1144000075715428380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 747687708499165220) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753327947984) (lf 1153055655092715542) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 9961593105864873598982) (lf 918844288233209928) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1499191) (lf 9371954890327439704108) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 138003206406212) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054703804) (lf 9076861034940148318264) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100615985488019) (lf 963865987433283630) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 1135030259721961550) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 140754334580840) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 140753864687732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 89620802043934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 6641611578635998052380) (lf 11745419399) (lf 11745419399)) (node (lf 1035937878814244998) (lf 1044920335231418382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13429720636300764741676) (lf 1153002877996924942) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13490069641) (lf 963859941058854942) (lf 13490069641) (lf 13490069641)) (node (lf 131404458746023) (lf 7379481342685233922078) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 1107975678689460260) (lf 61028197523471) (lf 61028197523471)) (node (lf 134706483601589) (lf 9002902910864219226148) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14026940559) (lf 1008923975214694486) (lf 14026940559) (lf 14026940559)) (node (lf 105015642742935) (lf 8264961099116549947444) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 138003206422598) (lf 14564384981) (lf 14564384981)) (node (lf 17249067233) (lf 1098997069488488516) (lf 17249067233) (lf 17249067233))) (node (node (lf 1515669) (lf 918834389206007862) (lf 1515669) (lf 1515669)) (node (lf 1564735) (lf 1130493675550572552) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1130538762775740532) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 112159850332195) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 8264952078723155656732) (lf 15637717129) (lf 15637717129)) (node (lf 128106595147973) (lf 891797948303196180) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127393965) (lf 1044953870336065550) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217805837) (lf 1008913530458210348) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 9298113863140357341214) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027399313) (lf 1130533259983028262) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 9076861023945032040484) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 1144000076923781148) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 7822338321638029361206) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 1130531063778312272) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 1098997069622706246) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 109960827093064) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 1130533257969762312) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 734173611149213724) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 7527172387765978988572) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1130504671606538262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144045712696983726) (lf 1153055654958497812) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093893) (lf 954870335466537012) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 1130531062167699512) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986815033) (lf 972885284000137272) (lf 7986815033) (lf 7986815033))) (node (node (lf 7822230220957683957892) (lf 864785696119324716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 9371900858127027437632) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 138004682965102) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 9076843033735778336848) (lf 3391773) (lf 3391773))) (node (node (lf 1581201) (lf 1135023663994601556) (lf 1581201) (lf 1581201)) (node (lf 1663171) (lf 828747552983023628) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1044953869933412360) (lf 7449927751) (lf 7449927751)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 9371657643955939688476) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1130485979371716622) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 8707691942095406694412) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731907719) (lf 1134996726765027356) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 891802896575283236) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 7305739405685070168100) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 954873085252239432) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 819750794927980590) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1130533261996294212) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563640382) (lf 972886384317087812) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782210711) (lf 819754097892048948) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9371954912317672259668) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1130537662727225452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 1153056760107286632) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 95668451541038) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 783712102304301084) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 1130534357884059662) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 7674584203072756809742) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 1144021518340046878) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260774) (lf 9297942726354516951070) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523156041) (lf 1130504672680280102) (lf 44535523156041) (lf 44535523156041)) (node (lf 134705544077493) (lf 8560226089090658467876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14026940553) (lf 774704907478728732) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 7527172400960118521908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1130533262130511942) (lf 15101272277) (lf 15101272277)) (node (lf 17249050817) (lf 9076861041537218084932) (lf 17249050817) (lf 17249050817))) (node (node (lf 1777801) (lf 1008906381753581622) (lf 1777801) (lf 1777801)) (node (lf 8523358271) (lf 1130504670667014152) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 972854494452875272) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 13087408206) (lf 13221666949) (lf 13221666949)) (node (lf 127554490237064) (lf 7527091322972686172188) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107668906183) (lf 138003206012948) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826438094895) (lf 140751985033230) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95117487743115) (lf 918829992434565166) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 6641611587432091074604) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 1107976778201088038) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323415) (lf 972886382303821862) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14295408787) (lf 864777999537930270) (lf 14295408787) (lf 14295408787)) (node (lf 12953526453) (lf 9298167919530025418806) (lf 12953526453) (lf 12953526453)) (node (lf 1024097) (lf 1130534362313244752) (lf 1024097) (lf 1024097)) (node (lf 3293449) (lf 9076861042636729712710) (lf 3293449) (lf 3293449))) (node (node (lf 1288063580368977934) (lf 112159850348620) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592313) (lf 1130537656016338952) (lf 4362592313) (lf 4362592313)) (node (lf 15906676933) (lf 9076680864566774104072) (lf 15906676933) (lf 15906676933)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 783715955829489692) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 9298059818845317169180) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769480) (lf 1130512368188047382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17248936169) (lf 972867689532129302) (lf 17248936169) (lf 17248936169))) (node (node (lf 7526974222789667537028) (lf 963877534855512118) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 900814488709169196) (lf 134702591025317) (lf 134702591025317)) (node (lf 972894631594852500) (lf 1130534360702631992) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 206716105719864) (lf 972886383511781432) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 47832446984211) (lf 954857688666898476) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056383) (lf 9298113886230101524552) (lf 2056383) (lf 2056383)) (node (lf 15101321433) (lf 138005219836022) (lf 15101321433) (lf 15101321433)) (node (lf 3473695) (lf 1153055658985029712) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 1144031962760986710) (lf 303139) (lf 303139)) (node (lf 42336097181701) (lf 1130512367516958732) (lf 42336097181701) (lf 42336097181701)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 7379472334386467536924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 828747553117241358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 9076689873965052117004) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 878296495940796446) (lf 13490004103) (lf 13490004103)) (node (lf 7449468967) (lf 9298167905236374257692) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697860) (lf 1044925283906158628) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224480056519836713138) (lf 9002839860469435924516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206245908618) (lf 112161125417036) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407855638) (lf 900815588220796974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1130537660042870852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099734106334) (lf 972891881875308612) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10134659209) (lf 98965710815284) (lf 10134659209) (lf 10134659209)) (node (lf 12953559197) (lf 698134917183275016) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 140754334613612) (lf 1876163) (lf 1876163)) (node (lf 3326257) (lf 1153056760912593012) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 98966986424372) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 9297942725255005323292) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 140754333843470) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 1153012773601722382) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 810742495423397932) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 7379562407478526738462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010252525640) (lf 1130512369261789222) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1103514964915290292) (lf 9076734923155465437220) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3422740499) (lf 864776900026302492) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 1008905279020580916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1130537660177088582) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 972891882009526342) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 918839886764146752) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 1130512367248523272) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 1152999579059339272) (lf 7047258149) (lf 7047258149)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 117658684096598) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1071941933398343700) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503584176538181550126) (lf 7305649324896429572116) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552835723) (lf 1135014320159031342) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 8264925065921484406828) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 882806692436803640) (lf 16309182611) (lf 16309182611)) (node (lf 1144050111280365782) (lf 1044953871946678310) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12147990677) (lf 954849992085504030) (lf 12147990677) (lf 12147990677)) (node (lf 499763) (lf 7896125303430559924288) (lf 499763) (lf 499763)) (node (lf 696349) (lf 1130538760359821392) (lf 696349) (lf 696349)) (node (lf 3162383) (lf 1153055658313941062) (lf 3162383) (lf 3162383))) (node (node (lf 15100797085) (lf 1135019265948090444) (lf 15100797085) (lf 15100797085)) (node (lf 12953559225) (lf 140754333794312) (lf 12953559225) (lf 12953559225)) (node (lf 15369543845) (lf 8560181037701221892104) (lf 15369543845) (lf 15369543845)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 819744752848519196) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 7896125283639350624284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772246155) (lf 1044920335768289302) (lf 15772246155) (lf 15772246155)) (node (lf 15906709713) (lf 9002839852772854530070) (lf 15906709713) (lf 15906709713))) (node (node (lf 7527046286980976582788) (lf 107215269249088) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702859460757) (lf 918828887218683948) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1130538758749208632) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 9002947957855609290808) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044238822162438) (lf 1144008873016803372) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1400987) (lf 8265096220299510841420) (lf 1400987) (lf 1400987)) (node (lf 15101272273) (lf 1130533264412213352) (lf 15101272273) (lf 15101272273)) (node (lf 3227941) (lf 1099005866923688040) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 6346391615862070296604) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 138003205947404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 9003074032256896827400) (lf 15638257831) (lf 15638257831)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3342703) (lf 90119) (lf 90119)) (node (lf 10773348927599370608674) (lf 7379409283991684235292) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377247941) (lf 1130534357749841932) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 1153056753664835592) (lf 16577781927) (lf 16577781927))) (node (node (lf 1122313) (lf 107212853329948) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 963856087936253980) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1107970730551590934) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723298000) (lf 1108004265656238102) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9961448981879698046982) (lf 1144021520621748288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 8265096202707324796972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 936856485035114564) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975724) (lf 140751985377336) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159239) (lf 918829991159496750) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 9298167931624653324364) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 1108013062084804712) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 140753327816812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 116561319460899) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 8264916049926136627228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044231) (lf 936833944174329870) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792478797) (lf 1108004264985149452) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13490004101) (lf 878307491057238046) (lf 13490004101) (lf 13490004101)) (node (lf 96218744414351) (lf 7822194193255813709854) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 1130534359360454692) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852433461) (lf 972886382169604132) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697059469) (lf 1135019269370642508) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669463) (lf 9298167915131978907694) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 936857584546742342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067261) (lf 1044953873959944260) (lf 17249067261) (lf 17249067261))) (node (node (lf 14563860617) (lf 1144013271063314484) (lf 14563860617) (lf 14563860617)) (node (lf 12684992669) (lf 698140414741495816) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 140753461534830) (lf 1892515) (lf 1892515)) (lf 3408183))) (node (node (node (lf 10000343173) (lf 109960827043875) (lf 10000343173) (lf 10000343173)) (node (lf 15637733513) (lf 810733700068573212) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874249) (lf 1130494775867523092) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 972886380693209102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 918841537910636588) (lf 1155085) (lf 1155085)) (node (lf 20401618988) (lf 7822338308443889827870) (lf 20401618988) (lf 20401618988)) (node (lf 15101206733) (lf 1044926383417786406) (lf 15101206733) (lf 15101206733)) (node (lf 8523800663) (lf 1098997067341004836) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 963856091828633628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 7379562420672666271798) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 118761215713360) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 1044953874094161990) (lf 3449251) (lf 3449251))) (node (node (lf 1946329101) (lf 1135012668878323776) (lf 1946329101) (lf 1946329101)) (node (lf 12819292335) (lf 1044920334828765192) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 9002839845076273135624) (lf 7852564517) (lf 7852564517)) (lf 3342661))) (node (node (node (lf 2617368583) (lf 138551552508028) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 8265006121918684200988) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 738675561106538518) (lf 128107668971721) (lf 128107668971721)) (node (lf 17114718383) (lf 972891878654083092) (lf 17114718383) (lf 17114718383))) (node (node (lf 112710479126669) (lf 900818886352863267) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 1130517868027969592) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372058511608756486326) (lf 1153049059096592422) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626117) (lf 783720902826508332) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 1135012667535769664) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 129756868862060) (lf 17114603743) (lf 17114603743)) (node (lf 3277077) (lf 1098997070293794896) (lf 3277077) (lf 3277077))) (node (node (lf 1286289) (lf 138548129792078) (lf 1286289) (lf 1286289)) (node (lf 581699) (lf 1130493675819008012) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 8707800026287440527368) (lf 7047274567) (lf 7047274567)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 7895918118056491204636) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 140747891376140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621353597059760200) (lf 7674584201973245181964) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1188989884648439812) (lf 963877533110681628) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763674252) (lf 7896161312436369653788) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 1130494776941264932) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 7305658340891777351716) (lf 1990771) (lf 1990771))) (node (node (lf 96216999387275) (lf 109956397858851) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796951) (lf 8264952088618760306734) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 1044942876092203076) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089087) (lf 1153055657374416952) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532435) (lf 1008901983707070510) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 1144037459110920270) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 1071986464089030764) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 140753998905462) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 94568939913260) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 1130531059349127182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 972859992413749262) (lf 16980484331) (lf 16980484331))) (node (node (lf 13490069641) (lf 963877533244899358) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 7527055295275178770462) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504246261309030414) (lf 1130538757407031332) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 139104664461525) (lf 9076689887159191650340) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731940489) (lf 1135030262339436640) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 7379562419573154644020) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 1044943975603830854) (lf 15101272279) (lf 15101272279)) (node (lf 17249067201) (lf 140751985475652) (lf 17249067201) (lf 17249067201))) (node (node (lf 1777813) (lf 100065222443062) (lf 1777813) (lf 1777813)) (node (lf 4362592311) (lf 747682759421771784) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 140753864188020) (lf 1990851) (lf 1990851)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 112161125957708) (lf 11074117765) (lf 11074117765)) (node (lf 15637880969) (lf 9297969746852769595420) (lf 15637880969) (lf 15637880969)) (node (lf 110514274869385) (lf 1130512368053829652) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 1062968268845580302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797112474035109892) (lf 1135001675037114412) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282405043) (lf 9371900839435329765406) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 1071947981182058534) (lf 15101206673) (lf 15101206673)) (node (lf 140204310421719) (lf 1153055656032239652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10182981059645083369476) (lf 774706006990356510) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 8265060179407863906358) (lf 12953526455) (lf 12953526455)) (node (lf 1126021966727823514) (lf 1062963871671484496) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3211529) (lf 1108004268877463622) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1008916277358231624) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1071941932593037320) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 972885280778911752) (lf 15638241477) (lf 15638241477)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 774708756574732316) (lf 4765048839) (lf 4765048839)) (node (lf 3020251173) (lf 7822320292945868685340) (lf 3020251173) (lf 3020251173)) (node (lf 7969930299079227113608) (lf 882790749182656534) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960233) (lf 6789140491931134230550) (lf 16040960233) (lf 16040960233))) (node (node (lf 112711552835717) (lf 1008905283517022260) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 7527136367765052981292) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 1062950677531951160) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852597305) (lf 9002893914660080746552) (lf 7852597305) (lf 7852597305))) (node (node (lf 1237015) (lf 900814493138354220) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 8265105220901695832128) (lf 1564851) (lf 1564851)) (node (lf 1144037465621446814) (lf 134154915373172) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3359007) (lf 1153049061915164752) (lf 3359007) (lf 3359007))) (node (node (lf 1843345) (lf 1144030863249358932) (lf 1843345) (lf 1843345)) (node (lf 1728707) (lf 882790748511567884) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1062968268442927112) (lf 7449927719) (lf 7449927719)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 6420241642551826022428) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 738675560569667598) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 972885281047347212) (lf 1908965) (lf 1908965))) (node (node (lf 9731907719) (lf 1135014318951071772) (lf 9731907719) (lf 9731907719)) (node (lf 3154468903) (lf 8265105201110486532124) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 1130512369127571492) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 7674674287159932289060) (lf 16577880275) (lf 16577880275))) (node (node (lf 6420178585566483398790) (lf 963880282359513160) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633159703) (lf 8264961095818015064110) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 1071964473856475204) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358953199) (lf 8560181070686570725444) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118209782145159) (lf 864790094165835828) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 9298167937122211463254) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 1108015261108060268) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 9076870070726705397868) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 95667175841838) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 7822203199355556839452) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 1098963530759962638) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639725) (lf 972867688995258382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 783720904101576748) (lf 2885804043) (lf 2885804043)) (node (lf 1071952929991475342) (lf 8264952079822667284510) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 882796796832153638) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980628) (lf 8707800041680603316260) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 936828446616682632) (lf 783712106733486108) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 8265042163909842763828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 1071965573368102982) (lf 14564368585) (lf 14564368585)) (node (lf 17248821441) (lf 1153051260133146692) (lf 17248821441) (lf 17248821441))) (node (node (lf 1777849) (lf 1135007171320184886) (lf 1777849) (lf 1777849)) (node (lf 4228309023) (lf 882790748243132424) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 8707493781512778776584) (lf 7315726437) (lf 7315726437)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 116557896908835) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279761125512) (lf 7822239228152575868956) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119310502125705) (lf 1044920335634071572) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538450182190) (lf 1153049057485979662) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112709673787531) (lf 918841538044854318) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 7379481350381815316524) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 1130538757541249062) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323383) (lf 1153030367398641702) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626131) (lf 900806796556959774) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 9371954895824997842998) (lf 12953526453) (lf 12953526453)) (node (lf 794653) (lf 1098992668690514000) (lf 794653) (lf 794653)) (node (lf 3326217) (lf 1153051260267364422) (lf 3326217) (lf 3326217))) (node (node (lf 10671546511) (lf 954875280852942924) (lf 10671546511) (lf 10671546511)) (node (lf 4362575929) (lf 1107970729612066824) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 1153029265873731592) (lf 15906676901) (lf 15906676901)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 13355786375) (lf 13355786375)) (node (lf 7315365933) (lf 9371846795140289593372) (lf 7315365933) (lf 7315365933)) (node (lf 8560262142083443753096) (lf 936833944711200790) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927441) (lf 9076536757075279380502) (lf 16040927441) (lf 16040927441))) (node (node (lf 7527046280383705464964) (lf 1008906383028650038) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025301) (lf 7822320301741961707564) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070630109332) (lf 1098979474550980664) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 206715971502136) (lf 9002902921859335503928) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 47832447049751) (lf 963864887921655852) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 9298167929425630068808) (lf 1466539) (lf 1466539)) (node (lf 15101321425) (lf 17181638811) (lf 15101321425) (lf 15101321425)) (node (lf 3490079) (lf 1153056758496673872) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 1135030261064368224) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 936833944040112140) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 9076842994153359736840) (lf 16040927463) (lf 16040927463)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 882790748645785614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 1153030365653811212) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004103) (lf 810737553727979550) (lf 13490004103) (lf 13490004103)) (node (lf 7449600047) (lf 9371954881531346681884) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 1130531060825522212) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007157) (lf 9076626836764408348708) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908614) (lf 112163272900684) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104703966975552176150) (lf 8265042160611307880494) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1107993270875504708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106302) (lf 8560226106682844512324) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416376981) (lf 954862086713409588) (lf 12416376981) (lf 12416376981)) (node (lf 16980123837) (lf 1130480481410842632) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 1099009161364930670) (lf 1876131) (lf 1876131)) (lf 3195187))) (node (node (node (lf 2483200005) (lf 100066498052150) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 9371729701549977747484) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 698140415546802196) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 7231952417295469838350) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 900814494413422636) (lf 11476787339) (lf 11476787339)) (node (lf 4362461229) (lf 7822284265248361283614) (lf 4362461229) (lf 4362461229)) (node (lf 1513262256791060552) (lf 936839992360697894) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135041811574325428) (lf 1153035864822644772) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10134659219) (lf 900805697045331996) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8265096207105371308084) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1107994370387132486) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 8560226107782356140102) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 105562780581952) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 936833943771676680) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 8707538817509052563464) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 117660831580246) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 7527136358968959959068) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 1130534358286712852) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718443) (lf 7674584206371291693076) (lf 17114718443) (lf 17114718443))) (node (node (lf 86321394720901) (lf 1144021519413788718) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 7084360466799689891884) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 1130511270958104632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144050111280365750) (lf 1062968270456193062) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14295474325) (lf 963857191340261406) (lf 14295474325) (lf 14295474325)) (node (lf 516147) (lf 8265060184905422045248) (lf 516147) (lf 516147)) (node (lf 1024077) (lf 140751448268880) (lf 1024077) (lf 1024077)) (node (lf 3211535) (lf 1153056757825585222) (lf 3211535) (lf 3211535))) (node (node (lf 1302673) (lf 1144026465202847820) (lf 1302673) (lf 1302673)) (node (lf 17248559293) (lf 698136016963354636) (lf 17248559293) (lf 17248559293)) (node (lf 9003074085041038983332) (lf 9076689871766028861448) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 864780749122306076) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 8265060165114212745244) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 1130531059885998102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17248919761) (lf 972886381230080022) (lf 17248919761) (lf 17248919761))) (node (node (lf 1171471) (lf 954868685058244672) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 7822338316140471222316) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 140749837656120) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1153035866164822072) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 810743600102408238) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 9298113888429124780108) (lf 2056363) (lf 2056363)) (node (lf 17248821465) (lf 1071984265065775208) (lf 17248821465) (lf 17248821465)) (node (lf 3260709) (lf 1108013066178445416) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 6420178592157042720796) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1044920335097200652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 9076861008551869251592) (lf 16577847527) (lf 16577847527)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p34621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b432b8299053e09dc1eb836303a604f40bc427786920b1c13b90fb06c6073c16581788d430cfc34f86a1035e397c183813b21de053c47384e508c23a82350c6a705ca1a841fe8e5f0b2a3a8487b88270b9e43a602a90e8a1eb1af427084eb21e943ee33a8eb9095a0b1c71a8279024202e470750e18c364382871c1f70bea089a0bac06321d602343aa87df0f1a1d5c3d988070f9e1d3c40b873f07ce069473990bb1d7a438c74881f70bea089c20f822502ea0a5414d800f1c6a02cc87cc11b03be048287bc4e109da43d61fe8ea0a1e742ec0d28e72a1e317b487350ef82f2003c0e780b30206048471a50e38bfa07f411d82951d7e438c1f3841f09fa1b8438787171d7243b630d8656a1d700bc01b80331cbe3a8427683e90b9e43a62308410a1bb07dc188822721ba1e12873ceb90cea3afa872c29b0449438e2f690e18cea3ae286fc2950241437640a874d0121436e3e690d30449436602a81baa1af06d475950d5802200842ec84eb0821434e3ef878ca1a317fc37390cf8b5219b2866d0450fdd432e14e8224a193186423a452585ca053a291c5230a7a1492863c0831fd5431629690c389a61482860c6910bb216ca231c5d909d6118a3f4c3e90fd142fe18b90a4a17b00d40188e0ea17717c427f841ea1731fcc85bc08f216b1f7c3aa433b8c0a01dc217433986720dbc19d50b3808a048c84450b180ca02d4007503983ea40e2857c6b705a61aea852c1f7214942b63c4876190161d82855c50d085d42a60fb8225214f419404750a58bd201ac11350a387d610a2850c1f702760c44113909f82fa1e2c84ec8050ed50c2e03e842c860f0c2c1b38306966706142b5852095cf057c27b4adf8a1610a235fc6bf16660e5c56f46bf871a0e1c1c48ae68d771afc2cd86baa137177410e509989d2153a84bc0b901e5425634886b8a1271a442ec86b8a1230f241e6823a82af0fa42ee821d02ae05ac01680db0825423e1e38332a11b16c401647f5a11a3d8213dc7b30fe908260fa803b04f60822846cf670dde3bea845c16b0609422605c80f6a10f1bec37c87388dcb1a4435e46e18dc2168c372481183fa1efe303823a8f6320941b187bf0f611ea640887a8a10b1b7c36e83310a3d420e05c80f4a103070c0de80f4a0ff135434e507d8172046283dc1ff04c600b283cc41d0f92024283bc06320a541d61898226a0e7007c2d950718bea10761f3841ca0df3e2c3778f04a0db0f9c037841ea0d70b3c1c150698dd63c02833c1fd0c0616ca832c11f0e99412621e9048a0c70dac2a750618536262282fd05f134a1a8c4cf505f8d4a1a9c4f6505d811a1dee3bd905b902e1d3a3ccc80b0f314166307822520af047c3f7504f902a1e52824d049209e023282ad0450fa5414e1f3841d20a302343e4c7c9209f20543a65015803a4052826c44708762ef2231c3e908c6012c208504b8b661bf434b854ea0930f9c0fb87850f92089c365841e901f0e2c1ec47478e8e203a1fdc3e507f5411e3bc9045902a1f22821c54d093d41060fa8208a0771bf481d503f87ca16ec22083faa07b1d6c3be503b8d26153a81cc2e10b7a00fc10550378d661c2207ec56d07a21c8a07cc0f9002603f281ac6fb0ad21b643905033877604140e950318d5e1aa42d947318fc61f943dd470b8df60f142b387310e4217fc1cf870b0c3a40aa817c5670df61cc41e28722a05b140c3ed8772a0571be4384870b0d22174c2d9502980aa10323a0c00f0e821cfa813c62108fd10c60408430a04b3ea43f0443187d6146c3028430a0470f3c39250218b9e102a80fc5bd04111e0e1f58782a03b0f2c38f501b8a1610ba80cc4e70a9d405e2b881f2a02b008c08c501385ae0e0a808c3eb031610c2392c6fb0e4910ae1f5842aa01f0fa40fd805700594036269854ea01711347fe47ff902a1ffa804cc351866153a803d0030fe140162ee8057081d1f163ef87c4a007205c3bd50018d221b8a215c50d08a210aa7ffc4531ffb17ec7fb47838a1a114421747458e8a1e0a062c1c301893fee06081189ff30fac2154ff787d610b27fac60905693fae1f58fea9fe7158c2ab8b0a9fe3008c0cc4fef8ca20ae2257c4af0e931d243ba4fed8cfe0f8a7f5c60908593fa60fe823a82c705540b1802c9fcf098415c4fe587d610c27f1c3eb0c1210c27f0c1fd0c1208ea7efc7c30eb7202c3ad4767900a1d9a3fcc80b0ff13f7634886b69fb70e947ecc6f90e151f6640b87c08013002400085c10c5a0fec3fc880b0f851f4640e87d88e931d243e8479190321e423eec7e50fb91f6e3a387da9faf1f143ef87808e3f1bec38f4fd58f82205c3f84fd3837e070c08c481b903620743d04fd184c20ad27e7c5970dbd3f362ff86de857b0cf41bb82bc9f9707fc10083829f9309841474fc788f6153a7e2c6f9075219343864fc380f204623b6c7b710321db27e0c20d07420a227dfc7b70f4720643d14fbd87da0fbc2a74849909621240164fbb810210b27dcc2cf1f6f09841d083829f6b2734082895690130b2418e47e98bb210423dec779023f20543c2411d823a006c08f474b8e961ef239ec73d0fd216523c9c8090f253ece26984f69f6301c408c4faf8f6a3eb640e876e9f57208c3bbc7e50eed3ea640e881a9f4f0e841454fa5903620743da4fa3876607427d0c47909393e7e311837d0a9d) (ReplayFast.packedGroup 6 0xf1c7dc478f8f661e3a82cc7170dc13eee23d84a09c6b17fc71a4ebd83ee0a7482c4eb7a0ae183a759ceb71d653aee866860e9d6f06d40024eb588ee3fda56fc60515bd3a9601b808e9d43073c0f94e978c0e0c9480041438286153a1fec3e507f9089e0fb82269d2307dc2f490fa9ce707dc3e082a321b538d638b86dc8f7f01fc0fe83310f7d1a862e986a09b8307dc865482788963fda403c5e921c9201603e8fe48ec716ec2f1860e800b0014759442d8d221764413442181063f8a13dc75704f6183a002c0050c1a040e0db825a819f09ec3ab40059d6a033c2fd83eb020610cc002842d1b81001675a80cf0bf60fac0818433000a1082114d065011100160028229062e3af43b18eb28f93145c3e447f7811209e43aac75505861f7c3cd4785810242aa3b5c5fb08530fac3fb4005800a3aca210cfbb1ce5001611481f700c2001475e85f3044e1e1440a874d1d6a43ac0444005820610cc75a80cf0bf608a403081f702fa39cc210807d1c6a0a6c11087850f162054402874d0ed600120bec3eb0102146c2174005820608a40308eb5019e17ec1f58433011200140be84fd08511d8e75a80cf0bf60fac3b1810284533ad406785fb07d6040c21982291d21200e03590a0885b01dc21647f7886610b23b1c43315bd1086067810308663ff475a4229810610b209ec29b0bea07dc1f384ad0fee200c403880b0f661f2c3c48763084208a40bb810c819f04f4067809b1b811fde25684118c361962067ceb3036e033a1ebc8170fed033e74b8ea51d6604f402d841100fe01ec73983d7019e3af209ed0f502791d7640a875c9cbf202c4014e0f84f2170424490f690af413c161483b82420a54161476f804604823b4c31709fe427c871413d827a3aca3b2c1f721fd04f609e8ea48ea719643c787b3100d1cfe2e78768847709e424480d0827b08ec09e8411810e094211dceb30476018c0368dc1034e39ca11dc1a51d6a3a5c73987531ce608ec067813d836a3702067ce351d6a17f40fe8e9707ce040c2198087087243ac750808907d2173c3a788170e7e1d643b2813d082240843b780510902397c7078137027602d485880d1019e215c13c814d1d6e20ec31890c1060d08ee0d2823a8ed313b43b7423b9d6a3a5c739823b0ea73af41eb82471b810f5e18a84ff02063ad421c90eb1d42173c1eb876f1cbe04ec0be80890a4b1dac402875287af13ac3758eba84773ad41238e731d6a17f40fe8e97020610cc6e0843921d63a841f485cf01121d3c3aa874d102e1f7c40a87650f361da409e84110ede004c0288e0f0a4a0c3411d829507ae442c16145259ce6397c09d8e971d6a17f4081843302fa05e427e81cf0a76444475d830703de0b944ca822b022d04f627084ed09d6397c75d813b0a49040e75a813d020601f471a80771b82020c748805b01221d543ef878d21ca17bc87341039d6a040c09e50e583ee439286bc6910db9040e87a90d702051f062f684ad0839040e08181a51d651bc6082907682073a940818eb300b63a5c6e08e730de23a442fe83e721d61184298853701163a843a78757102e1ecc3e087cf21763af40d78e5f22223aec2e284e507f944462e686910d7a1adc37182cf074a0c02081c1031d49443e04790650b7d1bc62fa90dc82073acc0d781028b7f0c44871410380b639cc1f38dc121d6023c3ab87b30f9e42ec75e874d102a1da43aa87df0f1a1d3c40b87650e7e1f0474b801f0042397c09d85bf029e1384378841f083605ec2c985f5001e3a44081807b1c691bc602d84fd0a76078c0f7895702ee26ac87182311d2116fe2fc90eb07ce0b741728ebb0b9a1a4437886b90b6618bc2df510d87d617ec22c842c827b04f486b8dc0a21709e475b510987d21042883c41d220b04243b087caa207151429f851ca203423c1e38377056543fe11282c5209f413c3c250fd902a1da287dc311044d3afe1f480511d7d024e0fb8092a1ef186c31650f5836e3aca879c1cb01e943c609d817ca15717ec1f58455215543be0eb8118a1d316942d3802ca1c30f9c18b90bb21c6434e86987cca0eb018c047505b8f82205c473501b87d6172c028844d1d7f126c2074eb98922153a3e4c5110a9d0b2e1f585f908aa406a09eceb5059604f23d5c7c90121162e34a838286570cac197838285970f5c75b85c11d420fa42c585fb0595162e2c58ea500c616fc2fc8ebd1d6643ac04687570f661f3c87945bf9d6e170475085bf1d7616d42c58eb300c60fa4875846109d6023420890210eae005c02887b30f9e128423c90c10f55239e3a7808a904f13c417b86bc8fd707dc03080938be641d2048c0910002024a3d6c3e5006e0ff209eceb507ae04f23d5d0f31d791dbe1f490e88de31a4487a46a18d221c0c35b43d78cf63afa09eceb5027a09dc759434984d20e0a165c44d08590a7e82d87c0853307dc2f98317044d09de2fd817587d61154216413d9d6e3ad475283e700c63acc875808d0eae1d543d987df0f9e1e340ba830d21c63a4409e8e97064a0c8c75e90bb1ce504f675a90f100c63ad4875808d0eae1ecc3e783e7034a39cc85d87550fbe1e340ba830d21c63a443a688150ed21e6c3d588070e9e205c3b2873f0f821fac83b841f09fa3af475a85fd061a0f9c1158ebf21c21a8475d86f10d22203436e881d0e1e1c5c3b787ad1d72)) (q (ReplayFast.packedGroup 6 0x3a62866c433089643d479a478f8bea01bc14e84a70f1d21062f3843b083a1f2c82287590fde210273ac2af0c063fa23a1c7431ce942ee8888e708fab0f2419b4179827605e23e9c03d090a12f43ea87d30fb24114889505780d21f041509104a0ab0b3c180503785ae41fa032c0b100c93f7e13485b2821b19c42c1410b821a001c0854e779cee1072764c2a10cb13b1e27884129d8b0a844c447c38f8639c2756c5c1016a00f413c80d11fbe0fea755c483207d3a460358e909d33415c4034e958d2238d2747c61d0fc939de82a84bc82b305640a34e71807a4382737c5c507f9398611390d3083d39762769108908312f43078481108138de2dd8e729157012c429c5cf081d139e14d90ac80cb06d471b8853222e139c03281a11d6604bc0d98247115612a486648ab9d2a39c47478311053626ac880898490a738dc88b84e700ca01147598ea7095201a476085e7083a1f2c82287590fde12f487a860f09023a8c420c5b5081d1d0e27f8ec88e3702f407a44e79d66139c0da903689cf3b140328ebf008a068475981b5025e445c85d85cf2212103c24882471d6606d40d98e9903561d0c42984e7060e13dc420853d09aa07c42c18e351cb9139e85d84e722423b1c4878eab0ada22ac38d47439d6606d485d81b31d3206ac3a1830709ee14f442081f10b0619d472ece991d560cea420ce6f097212a44d18e5d05ca3ab23a1d0bb1d32139c89087430ace15e4487833910823ac2487c5f921ad1d0e3a181cf217639d42b7871b1d8e243a38dd0bb10a617e43f286910e36188c37183770665243e7308ec91cee3a9a19dc99d068e26fa032c1b500c904f62c283fa80cb38dc759813d206e068419d8e93035639d40328ea71d46384473083e7095200f405a84850276243a892c4f50a8a127a19dceb3027a40dc19d91248f871d643e1433b867606cc7608ec90dda3a6281bd06900ee40dc75184411d8104f60da813d1c6d243e48787410faa12f209ec1b5222e04f47599125a24a12a4753512581562732755c4ab09523aaa88cc4f10fd1445e03b8ff8827b04f4762c1b51c6d3a4e03b9036827b026c09e48539d320ce4753884189523a4c42089ae827b445c12381b502791d0e42984b910c104f688b90370096173c207910903423acc12780ab03561d0c88c85f91d8a04f434886e30dba0f24891c56d03b1446676384f70a8a19bc2504ec78bee1a4437186dd0cbe0f2c3f2820106651d0e73a87431d92398473bce930ed304ec3b447438672383472e8e8f1d5e04ec2f98e76827b3acc3a185f91d8a1a4409e86dd0e5a159c2c14ec59d320c1c76284a91cdf39847378ec69d8b39747558ead095639be172899c8e8739d419c87431c223b247308e93016a17c409d8e6e827b139c09e85f90d221b8c36e83cb066608041b382cf0fca424c31887271fb104f673a9119091e1d0c7628e93027a3b0a3a1c3391c1a39747558e8f016a04ec01c85ef0e854466250867b223215bc890cc991936153a88cc71f06ca0f140e681f2a22f3acc88c8077222d447e23d80c4a23b325464b854e857b0f1c15e511b86ee0cf288cceb31ff2445e0da90ba9cef02d4737c0390e87019c73b87431cde0c5c74f4e7780ce1d0c420c311062639da3a1c1f71082089c3a1878ca22b12141fd511387f6161420e51119faa43d282bd05721e9442e87a85bb00821fc43ec83fca1ff179c20e480780ce201a87dc5e9044943d62dd860ea1d7180421750e1890a40fa866ce331c6e3a4c838c5f505361e3e3c79070a183175420740d381a600b271cc4a9094e38e2856c109215a089285dcea708763b02842c06921ce17d414d878f8f9e1e3c11250699d4e10d475150498c1210ba81bc5fb085d40be0808740a03f17cc8244f9f8c0e421209ec06702793af603090a882af07ec0ab4e738bd23af240ec5b70c1d20662f68e728ed301bc3b448178dfe3e7a40ac3e92199202e02e88068fdb018487247e587d243023f1c06f21c11f7e1f390ba8b7f01bc2df47d78dd241a23e6c1f5203d1ece37c90368e171c2c817420783ea081a102c1f50409082e0fa820a87ef0f941fb43f987ca0fe21ffc3e507fd08860fb8220883f0f9c20f422583ee0892111c1f70445106e1f3841a8f5f1f943f1479d8f661e723abc7b30ead1d0e3ef87428f4b1f7c3e6436390320d8a3cfc81d0f491d6640587d6859b205c166473b902e1d62007c815001d16563f6859486c71ebc1b142cd8f3e0b32007c73b001d1d0e3a1800ea1cf17d403784a90839438e30090a28f8301a43e050db80de438a19dc3eb06750c2e1f5830aa12307f4848509b83f6426a83fc6fd20fd08262e18208a0e301bc838502787da409a814c3e9205110ae040842aa0430fa4810478381021e0a0a3c1c1028d1a7637e869c8e3b1bec38e47218df61c82391c6fb0e4511fe1f6847e839b06f40e6421d83f60872206c3e90819104e1f484128c471bfc31147098df21c22383c6f90e0d10be1f5842e85b7080416d44df87de137a0ecc1bf03b11c3637c870c881f0fa4207440b87d2102a0bec60502f940d61e5903481fb1bec07e4fe181063f82802c3e9200938ce034806f1c65433624b840ea1970ddc1b883348527134c28e428d851a0da414950b1889e3fda855c0771fed42863008ff6a13f115c1f5850b06753afe2ea8ebe9f73) (ReplayFast.packedGroup 6 0x3d547cd86791ee214247388e2a8a13002c30180831f0a002c6cc8d971fca142405e9026a203002c7c890f38cea3e6a877cfe50a1a3e127cbc79905853b262f3843f006a16262de8dc0827316a42cc86bc80173e5c0058f91027238ac2c48ec91d9a43362de85e3225244e2848c03100ba0232764cf85212242d43f98589027238ac7cb800b1f22178c8998dff21ea183c7648f350b6a16e47b880571f3244f42758f55219a4422870c061058942462c49133012237fa7f1c50d08964122764c5891f2e002c7c885e30c1e43d42da85b91e6a3e6422d84eb0fff015c8844791811e1d3c80191388b131e442c48e8a8f23002c7c891331bfe111c7b8843f1eaa10ac7c24589827238ac8998dff0062017c04491331bfe002c7c884451e6a3e1421f8f55088e3dc42198d991b2e1d3408f85890f2214242458ff70b2e1684207801308fd16260058f911f2e020c03e85888f2344cc6ff800b1f2210fc7aa84331ff1162677490ef1cb1142628485070a9d04e60058f91226637fc09c8433088e10fc2228f711eaa3e1479a8051092e414c802840d0b6a165c2ec8ecd09c213b43c18f99006a39ac74582e70276063e870820a82733e5c0058f910bc644cc6ff81391d9a16f4805417b89020fea09cd091226637fc09c8e5900ba023c09c8e590b123d547cb800b1f22178c3a690b50ffe1fcc87a860f1e6a161c2da8ec920a612ac7b84139809e07ec84885891eaa0fac0058f91226637fc05c807d005a04e4092907d039e3f8c047874d023e43f43c884fd031e05ec7454fe3a26637fc02f80611d163ba40c78fe28f2301f408d8fe5052a18243c850ef854643ea848c5891eaa002c8998dff006a00dc7668f350bba414c3434827904e3e12829c449061d402e30788418fe6197685a80908b133e5c0058f910bc644cc6ff841500c61624805841d20ee1f2c0178035006e00cc3ac8ecd1e6a39ac32e85dd1ee2196c25e88410b72120423a8f9909de104a805c4ad094e39640938f708b1344cc6ff80631f2e002c7c885e30b1200bc0288f351d7716ec6e0d0b90c1d1e4687d8ee88b1344cc6ff80631f2e162472c87c10f9e1d5c047800b0d0e19768998dff006a00dc7668f350bba0c3c22d8f848b1302e48998dff00c63e5c0058f910bc6162401b80331e6a39ac8798481092e3dc42538e768b13162479a87911ee219747c24791a26637fc0318f9700163e442f190528cbb116c2be849709a1196e2f184a71d7516268998dff00c6416c0058f9105bf16ec09f42cd8b9e1174187400b9f2e44cc6ff800b1eaa018c1669113087238ac7c28f3500621cfc73585890e9e1d34801811f058a3ba41208ecd04e6081417082de8b1344cc6ff8e2b08a700c404442cd9f2e002c7aa85ed226637fc03182cd1e6a173c2298ee9053a1e3c1128f710f1a117485a830f011a00c47154453859a3cd47cb800b1eaa17b48998dff00c609047668453006a45347b844538b9e11741878e2b226637fc7668035011a1d3c8018273227208142e382451f323c341708e6b07ab015488c430f80a22052166cf9700163d548998dff00c600dc046874f0e9a1f6408f82c51dd2090476685c9027f0ff42ac83fa821704b4877400ba26637fc005805f1d161e147c2400b9f2e44cc6ff810b1cd600cc044874d023e0b14774874f2006002c09f8f35059a172489b82df848a3c3209fc07d2015042e00591431ee201f48998dff027e042c01b900b1e6904fe8998dff088644047c2410b9f2e002c8a18f7100fa0fac8998dff011a1d3c3a687510fb2047c3cc82c51dd207f416f8e2b01720134085802d027e3a2a16fcffd089a3cd48a782cd84823b32085c16f1f2e0b1477481fd001601f42fd83eb017201340858fe9005a0b54122833721220482162c5ef1b81042e026800b052a0b0c13681cb024a425a005cf97226637fc72c800b1e1a042c08f80b7048a3ba2085c00b1e1a042c8998dff00ba09f63a68088821744cc6ff803504963b32005d1331bfe002c01b80331e6a39ac39f8f848017451471591331bfe3e5c02e915d0e9a4114085800b1ea9042e88987c0816f17bc3f6400d85c64542005cf97054244cc6ff914500ba45743a7874d0ffe1d443cc84530eba042c084800d001602dc80182c3058a196c1c483d50e22207c411879106c61ddc13e82df03a2082c18785890599196e32d858f0cb9114e7cb84ab22b6114c7b85145a26637fc7cb82a100ba00c405a915d0e9a1d7408484ab095a456c8a28f70a2bb44cc0448dfea2b744cc6ff805d1f2e12b47aa8ffd01060224774874d0bde047c3f65159a16a02228abc0811ff9455624091538b920fea8a1c5fb228545462e3820aa29f172488a514d894e41da8a5c1650609452623c8622a28f0b3c19b514588a63d52870d0e1029d444e8998dff222610e40288f34a287114c1855141889a103a89fc5ed227b018c0189053894e414a889d1331bfe10cc21e84392225414602e90510f8144ee21d860e9d773aec20e4fd587f63f543075139807609cc820513780820b84105513580d60c441135133836a3e12898c2cf078e0cda897c5971fed44b60b28fb2a25706040a35129a0061fc430751278f8e1d14105512180de17d46e051139ee23cd42e78814a2230dc4147510d80ee4432882c0771ff9440639f8f34a1c31d9c3bf4e998bd2))) (q (q (ReplayFast.packedGroup 6 0x7f401683e907d6128c8f38c031a2634cc01e91ed194208fc1208bcb1af611148f9c06323e3179c75d51ed87d2344c01e8273118e12146a788c323d319dc6bd507587d2344c2e4803d07d634cc1238bcb087247a2461c83107d634cc1f48d13086e1f344618781015e42d483a8bcaa3cf15341f484a307d6479413a85c3118e479c5f78bf3008647b45ff85e7086e47be89487cca3db15341f484a304ea231c8f38bef090647ae33b8bf6a3cf0fa4244848723ce341a8f4c0630f21479e1f486791a4547961f583e923ca09e44638489090e341c6488d03106208fc1208bb71a1e10fc26688c2a3cb2fbc5f98be50b8208fc1208b9d17fe00dc222806323c7179c6e051e1980a300c2db836b06fa0a3c0e0837303862fa415a829d117209d45f281fb201e00b45f783eb17e601bc21b8e72917307040e188b9116e00b28efc27517c942de0e181c1201e2fbc2f181fd23ba00b41f58bf3086e08fc3078b9d0fe600dc03190b6a3bb070c0e0900f17de01245ce844520151ece1d287b2a3b708ac8ecc35304b1475e0b283590375085e30c825503f600b410b85b2a3ab18c431e85b2a3a717542e984f2a3a30ebc18c83d90f731ea43dc51cf8dfe1886310854ea39b07fc0fe82b2a397130c2018476a393130c32084d30a5610048dc84f31f4240c28d5c4d30a5613d217fc2ff2355471e13382b8a38b18ec31785b2a3871aac35885b2a383168c2cb86bca37f190425151bd8456423c12c83770cea0ad28ddc1cd07aa12928dcc611084611b28dbc5d907aa44248dac0ed03993cfe2a2853f0a413c7e29691a09bcb3c7c6f284391e7d46ce11582b6a363187c23f51af87561c228d6c15d060d46ae2ed821ca35308b412842bb86a608c412842b785760dc415b51a78c8212728d2c22b0671468e396919f8cce467a8cbc6d9232d2cae1a38345165546860af84f4a19708ac86582b4a33f0f3c3914b758d4a1a9c5ba519d89b6051a8cdc39f1fb146660be90490669465e0c58336a32b0efc38947b18d920b243d8871085d309bc17447478de61d1c3884fef81fe3fba8c9c5db0bae1c328c8c3ab1fb10d861b0826f05d5463e11b908e8c6718fc31985b2a31b0ed4899518b876a1c428c4c20d05a20c028b1c3a922c546160709184a30f0834180518581aa00b28c1c53f094146062ea9108a2ff1b040b78338a2fb1514250517b843e0c6a0eac3b702ee1b2c0ea831d22f31ea43b951778bb2103a8bac667079e0ad403d82b8a2e7135c0a3516b8e96204a8b1c7331f0944ce3638710a1e7057418250ef841a0c0a7c8c4d30a3d3e163218fd89ee319143a4c0e9051d12c63a484b09eab0efc3888f359f56074a786c60521453ba632a8712895f05dc20b84af03a93b36184837705151d1e3a388209d270f0c15c4505882e1412745c6cd0e2139ae1dc86c90e211f763ee88229c5718148554dff88fe153a6ccc0552181209e27786ba8b1b05bc36083368a1308ac15942b181023fe213fc5c9227107e622c8e9282f301740444141a2de44da005d0f3001502ce2fa82248017002c8998dff0166016c02f806100c63a2c7748f550c0643ba059c0b31eaa002c284807d0c02458c8b240b3a2d63b348998dff082a02cc0178037006600c479a8e6b1c5617740a0817922123e6c0d8849708e905e62768f84828345ac7668509001644cc6cc8d9704b201ec05c85dd07d207ec016814102a6055410e8f9b050609fc07483830562046a059d1331bfe3e4421f8509001645cc3a7874d216a047c87e87f322ea3e140fc90fb1dd201ec1578f0d061a179c1f38509035e39ac0bc813b039e048408e80b3025a1d047b8858d227507e68998dff1f2210fc8b9874d22ea3e1408f8509001607e41868f0d1dd216fc4134f0d80f639d20fcd1331bfe3e4421f91730e9a41142f391751f0a047c20f841d21fa1d3c1f385090016194486d8ee900f607e40bc8f0c83f30a5407f81cf206605cc1dd81210eea02cc3c9874103f20a928bad1751d151dbe0eb80790ede06628bac1a51f0945ce899808f1bfd45c601a905d204d45ae8998dff22d63d540318ec91f2145ae1018509001644cc03e91711c5602e412a82af22d545c67c8800b0c02142403e8429226637fc01a8203204e096c12a87811cea42d4191808d00be3a2a8b7c65d0f0145b605c916b824a046a8b4c5e922cf16f4307516580fa42828b1cfe50a623e12737c4e51cdd398627e830d1cc145862dc860ea2bf16e404790b50fe644ea8aec7d9006e0b7a8adc5dd08b60c3a8a8c107229b05c43a045099f0a06bc28451458e9a44f608f880aa2331d5c048502f8e9a43f408f874f03ee44d4188813b0b2208848178178a2030b8410245099cd643cc2848f908fff17743ff4e598a1a3f92284c5091dd244cc6ff80331cb201741148806a1e743cc0054f998b8e0b9c044877b04153c360d78e6a9cef01442064e5d88963972413c1b71e1914268998dff1cb201748808509104e3d547648ecd047a3c347c291331bfe01747648ecd00ae17742f3843f223212047cc910908b63dc42548e769f3313ac3778f98a23344cc6ff90051f36116c2768f711cd612a40199076904f142400586030106209a889c5191fc9409e2de91389f37177402b84128a13002c8998dff1e6a111401b85bb011a1d3c85a87d90fe60fec87a84810bce) (ReplayFast.packedGroup 6 0x32c08091df005e070c0df868f1fd2205c3a8879910e2194a40bc091005e15342a1854908660224031805f223a319c0c590488e7b0c2c88e468f8bc218242fe8c95193a018c2db843f1b81194e0908c16827f170c09f8ad906d60df414780cb042e040430d91df038606fc104877d0ff21e643168871090e194c5df85eb1741194e09f836b06fa0a3c06582170202186c8ef85c304121df43fc862d090e1e64438878105860b1c14e8653216a070c0df868f0242309a347c1c3037e04841e980cb005e06f40df868f03e6160461d468f899a02240318feb1845194e0e181bf183632fc2f5c12d022d04fe56c836b06fa0a3c06582170202477c2a1854d0a92205c0178be5173a170c8208779023e04fc8708be8827f186c5f285c3005e41043be87f90c5a400c3f88781216a1de487e81f5002e00648f08bff0bfa09147f485eb17de47341f2813f0e7a1a3c30b85b2827f17b45f99143027d17ae5f68be503ea005c00c836b06f201542e78be1060216cc170868f117a2b5439e85eb0ca630343688ae8a3c3178c3078433088a10fc5f78bf317f601547f190491fc22f845f184fd061a477602f90f095b302940654aa5838606fc8fa487185420b0a080d1df194a170c602802f04121df43c0875b216a1f14080804b179e15342a18549038606fc0bc83ff82424022080cc05005e15340df84a31a2e122456c8aa507f604040528bce820315342a185490872110c22280d11a6e354c6bf81012286402210bc0cb06d60df4147854d038206f42a481c3201e014c25182171a2e301462e848904f2287c4b8821315c6053457f84f503da06dc577834719e5085e2a681c30382403c25180cb06d60df414780530092070c0e0900f005e084c10b827907fe2edc4388cb720eb0a742f7806111870b0c827822490e3070c0e0900f047a090468785e310e22276420881c90e30dcc1bc8433087e111c6818d071a163f8482486090f06142c19b43ff84f206f424485c11c1e2b6450f8ae30ff60a743e283fb07fe05346228ba50482111462b42178092070c0e0900f005e2fbc5ce85c1042e2fa41208bff0bc6477210bc1c3037e0a742f78061044a1e3485a8121027f05e45ef40cb86d60df4147854d03820dcc0e1813f019607ec101900f005a128c1f5821710e209e48f28c0517de2fcc5f491e1056a0a745ff824d0c322e7421c88d290e30fac2a684a306fa06f41b98c031b1e344c6998871056a332c14e88d7019a21da438c5ed007a08fc1208bcb1af610e40318eba842f0dac1be828f0196070c0e081fb005a153480784a3027e0dcc46382171806363c68984851062353c43888b9025a0ae2438c2a1025a30c210bc36b06fa0a3c2a681c30382032c80784a303f600b4101813f06e6479415a889c819704fc1b5837d051e07041b981c3042e477c463907505720ad40fe802d07d2032c8e6812d1061032e8ef81bd10e2300c65080cb118541d68ef81c1038622e48f3889d1b1e328414e803b199607f401688c3918641d46bd489d9172070c0df81210382070c85481fd005a0fa444e51e79172070c0df8c05054204845ef51dfa3ce477c6014217827e0dac1be828f0a9a07041b981c309460fa401681fd056a237485488b923ce085c60151e784e609e465050a9a1520a8414d8ccea15315342a1854918360a7480448dd838606fc0904629996e0a6c60f421797d22f7c5f2829b04ea22e209fc13f06d60df414791e70a9a07040e1821704ea09e45f281fb201e00b42518bef07d62fcc31491cd17ee247c254843517be24347e980af0c3211c2314c27907d62fcc0e181c104ea2f948078bef0a9a128c5f4837d06e642a41598bdf11ba0a6c31488d6a15301bc2fa91f7173a00dc21c889a91bb2fa41be836b06e60acc5ef829b0cf23f6446e489b838606fc09082952151085e1b5837d051e479c09f82170a9a128c44d8fd3118e04b48e651f987660f62463c1c103862314463802ca39b4734243848317dd47365fb84891a0d23260948fd291370df40e08373038606fc15988b9113a00b4464889b239a231244ec1bf1196231c44e91cd820a307c2448bde842f0dac1be828f23ce07040e183e9005a085c1b5837d051e070c0e083e9005a167c8f3854d081e12840e181c107d200b40df889b1192403c1b9867704aa47dc8e688b90cf2041461d51f782563f4a2d6c12d1fa504fe1b5837d051e479c2a681c10386300c665813f005a07ec2cf85a7194209cc8fc8d1323f634cc2d6840f094247dc3c39003204e47a22d6c36b06fa0a3c10bc5ad0b4e16c40e081c3105e02bc10b51fb9fee113e227844d04a947e61b5837d051e332c0fd8ca1180609cc2d3854d07e209fc2518779118a047c2428d4f105e47dc6998ff71ffe02bc12a51f7838606fc2fa806f23ed04fe1b5837d051e479c6658c03038606fc1f483eb1a2634cc01e85f500de04fc65082730b9241048fc8778827f332c1f58d3300de17d41f48d13007a16740e181bf043a04fc6bd824d179610e4046874d23f3047c8fbd0e523db089486f8c30827f332c1f58d3307d2344c01e84370b7647b48fb87c5027d47de03785f5038606fc3c687f3100e089489d8c31052a353c8fac12b022d47b61f48d1307d634cc21b860d199601bc01e8bcb04b20bcc17a808d18b6364c3a787d91cdd479e2a681c10386)) (q (ReplayFast.packedGroup 6 0x2ba646e82af15d2332a88cc5e32176353c185900788a2359a756c445038606fc03185e7011a42d4090889b0fe6332c3b182af1b1d2b8e00380cb0ca6344c0178c0315b235ec22285bb186242443a7874d216a359c3ec811f0fe639c44038d4f19962b8c3074c5388a24282571c5e50bce365c699850b08a2412256ccd1315b210cc21c8ffd1a652b666898ad919422b8c3a6811f18a63ab469990070482332a803c1c3037e17d43f691ec9d5b359c165800b0482092c665809319dd314e031805f1a663204577c7851acd2b8e575808d1ace320403187851a652b6613f8781216a2b8c6bd8ad91a66018c21c808c95c709fc3c090b5088a424404690cd186201846c788dd055e332a56cc27f0f021f1485a876b2122453c61891431a9d194e601802f00ae012c8ef8ca11796194c5718d6715d6320456c8d7b0122022421f80611a663f8c6654ad9805e2bac640878515b234ca575c05f01112b8e601874f2006410410290270b6a171c16e8d7b1b26359c2a6836b09d6102c35d84a10d023f62329c04b1796015c65091190e9e400c8138d7b089f11846b3400986d606f41bc8a1f15fe053457183590601001e065836b06fa0a3c00380090ca61524025804709ea15342518049089e09e4575848915fe314c0de8a1f06d60de40a68ae303660c02575c04b1a15194e00480071785082605a80d080130dac1be828f01960024003844f04f215340da8aeb09422efc2438971026e2bbc3298bb704122bcc8b28bbb08762f1c755c67517b508262e1846108962f1c5dd85e72276401c1044aef84f2121c0de8a1f15de157429b8afe95df2bcc8b2843517752bae003836b06fa0a3c065844f04f215340de8aef07e212242518a1f0afa2baa577c0cb0012001c0da844f005e194c5db81f500aa082422d90a117760f9c75585ad174202d45774eab838601a40368ba102162e9a577cba50ef2003c09d81a5174d113e0528b9c800f0024065802f000e2bbc5f986011d5a2ffc2db8eab089e1e047fb90b5223310cc0484eab805e07040e1900f1d5618047fb845117f53aae5f7844517ee3aac85bd1190f8d3ab600480070cea303a577c0070012032c0178aef17be319c5ff8ead087a47aa756c02f18ce2ffc031808d0e9e1d34801811f1d5a09045f485f521c93ab65f285c3089d2bbe01785ad17ee10f413d444fa3be41045f2427b80c6070c0df8121055e2fa42fa889a800f0024065802f06d60df41478007089e2bbc031827b18ce30b446e8295055e331c2fa822511361e1c21c90031a1e082402b8c9c98cf018c2db843f23c509ee031802f04f6319c6878057193a08246e0d1590f01319e21c813e84f716dc21f85e704f64242577c02f15de09e46978c670e9e1e5c161829511ba05e46114c678b6e15340e085430a92070c3ec9003041244748078d03091211141fd4aef8a9a18047fb8433089211442518aef0b5a319a67fcd0f15d232da633c279183e1224266897095df04fc685473da0ca4242227c00704f2032c017844f090e47346a580571d66409c3be87810f3242d4161829511ba05e4613444f8e7a1534250800704f2021c00480cb005e0dac1be828f038606fc4b88137089e352c6939165086604841578cbf15d301842f4889a889f09e40de8a1f010e1a345748af3089e11dc2bf8aeb8aae2c0a574c433088e4594697444f80ae070c0df8af315d20484157844e95d3325469787f7a2de409a39ec54d0942001c13c808701960dac1be828f037a105439e8a1f0fee10f45798471080a157457f47f780c6105404381c10386352c764843f1d662bcc80784708e7b018c24391cd1a96015c7648eb2800f0024065802f0e7a170c89c8781216a2ba456c85c322721e0485a877d0eb609e40178aeb08660224003805d01a2121c3fb4aeb8b8644e43c090b50efa1d6c13c87912122001c0688487239a309c693844d22c92ba633b800895b3018c04448bd81a2001c04448179a5610f46a347f7984e4594693473d801209e4065836b06fa0a3c2a681c103861cf480782130496128c3fb8ae306d60dcc33a83e315de0d1c67f47fba0b60fea3fbc67723991cf633a8cb08d1f070c0df823b855e048209fc4891d5904063fd87c507f500261be8101052a032c1b5828f001200bc09f868f173a012c0248bef23be2f942e0823a8d1f09e4161879707ae400c70782090ca7194c02b804b1755194e5db8049192104fe2a68c05179e09e402584a31a2e1224050897080130df41b98101056a0ae414a80cb005e00248ef813f0b8608ee82082179f2e1df2004c37d06e6040415a82b901960dac147854d0382070c80784a3038607048078295005e002410b823b0fee2fbc21c868e8477070c0e0900f011a1d443cc82c304f22fbc2e090b704822ffa10bcc051a2e09e42448213045608f45718aeb068633ca004c1c30382403c003821701221d3c3a887d90e761e640048c050476345a004c05f00c60024161827917de2fcc2e0860907f62fec3c191cc8013186c5f18c6f04f21224004421780c610cc3478653042e34da347c433042e2fca329c27905861e5c1eb8e0f1a06085e304830a827f00bc2a685430a92477c34782c30f3642d404880890866018c39e410181960dac1be828f042e477c0808ad9027e2eac32990751919194e10b8ad9027e2eac1b5837d051e) (q (ReplayFast.packedGroup 6 0x480c9088bff1afe2f1c01883230bd616b46638061058a1e1c3c69003216a02342198ff5185a10a4574805500a6343c13f8c9c8b5b0fac0e081c303fa1824016805500a6343c64e827f0f0242d421485ad185910a621490908bd70c8c08192110382070c2f58feb201e1fda7f5c10324222f1c19192030bd63fd45ff8c2d1afe315c68792091fd6331a904c3e5016a017401881f7058a1e1c6b18741085604ec63e45eb88a2358a191c1032422480c1be83731a5e48240819211178e480c6bf8bff038606fc90a81fd0646343c21c91ff0bd630b2191cbff000e07040e183e90baa403c24a802d00aa485c6b1845b0645485e62b8c9d00c600c47cc8d82a42b480c08192111afe17b45e3806317fe00c40e081c3198e0a74112878d216a023421c92139a1e403c12a52118cfa001a907cbe9199e32ec8ff8c1aa41b0ad446e520b806200dc5f752098b5a0ae2903c5ed20ed40f681e80d0a40b1ef411252038ce6001a8facd2b0872342a8f9c03500622f928f6c4330872428469750bd80a60bfa085c11f0fda30b2081c007020619cc0854d99977610dc5db410b800e040c30e810b08660df40e0836b06f215240e191eb07d2175480782891b322e745d58bbf04e600ec813843b0efa2eec5e1875b0c0245948758ba1026e142c104882f090216cc205864f0d521a726ccc1c30382042c8f5900f020610cc223843f17ee42f47598d27204e45943c08c27216a05e2081c10b0382070c6cc8103201e47ae8f58445088e341a8f5cbbf08822eda081cd99021618348f58103178547ae2228447087e341c6a38bf7217a354c7598d2704e6409c3be87810f3242d4161829d197e3f8c8f0caeb18ed36660858433000e47848f58445087e47b45fd8be517de2fcc01a85d5092a36642058ff517c213ac5ef8c0900ba3e628f6c7bf0c1a1fda3dfc0310a9a150c2a4911d1a0634dc6958273204e175424a840b0efa1e042758799216a34ec1618aeb0dd20a5414e8c731a7e1efc65d51eba3ea001a8f0c10b000e47848fa51e5819a259a8f0c1c30382403c00384450cfe348a7fac37d06e6070c0df81211fea0c2a8ccc7630f82307a63ccd6b0ec6342a3fbcfeb04a90c8e275840a84770a5446e410ba3d6001c0e181bf021631e401887f704760c8c2f380631d9241dc75984a70952329460b889b02420abc64643238c1a15342a18549223a45c4866806100ba017c69b8cbb184631cc73a832304b533fe6818ec9192108ee018860d0382070c0df900f2332340c68385e720ee44fc2548d17183e08ec67f5199806247848f98d268fef47ac003810b18f207040e187f71a8e466464c900f1a16478685b8e70a33345c4866806100ba35ac661868f18551fde30681030c1a042c00391eb18f21fdc34580310382070c80791e11a2e178c420860f0b72346c8cc8c6f00be2bac3a6811f058a32dc00381c30382403c8f28d1f0dda06dc66e51e58a161a8429b9048a33307041b98379037e06a4286819919ba466437685370d42347a8f0c8410ec643d42f085e523da368a3fbc7f707d600c40e081c30c3a19c430080910e9e42d43ec87f3196207ec2eb900f23c216cc6918e7121ea39bc2f28d570d22356a8f0c1c1038607ec807802d00a631447388c4898f32fec63c83eb23c22f942de803501221d3c85a87d920061fcc105916917d207f4901860f17de178c2f2844b180a479428590eaa4070b745f280350b7a0dac1fe876321ea13843538c050bc21794604861d0ce2479481586baa3c331e41f581c1038607ec2eb900f005a2fbc017805317c202443a790b50fb21fcc737876321ea302460285e50bd218746068be90d22419a63cc1c103862fcc8f085e700c6403c5f78b1f806e3aea085d1eb000e19cc0858b1f000e19fc339854d0a86152463c91e1240644748668d36a4073b2465851e197ca2fcc764c0631d9131e6003867f0ce607040e1900f18f22fbc6028bf3006e1d8c03190b898f3070c0e0900f23c2345c69b85e718f147860e181c1201e178c63c8d0323fe480c60f4c79806243d43f990b521220234031920318452c7e0e081c317f635ac69580310bc643340318c99011a403c85a91e11a15042e003867323d607040e18b1f17f635ac01885e3219a32648078d0b21ea1fcc85a909115d630ac0858c78963f001c3398451163e3f4c228837d06d60dcc1bc82b9130a42a43048fe920921e0c2858337047a0d3c14489bb057e25ba58fc1bf06fa0dcc0e184cf09923fdc30482b5024242a458f8553163547ae00391eb23eb19fc5ed51eba3ea2f3c2f191eb176e2e7485d8bbea4070dac0de8373037e04b42be81f3036e0f8a900c06f1ce547fe05a91fd895a415a8fad1e7000d47b62858fe4a3d72e7400381c1038647aa74bc50b1d2d47ae8078bab219a2f3c8f3c67117b547966068cad22e24334030805d1b4633543478c38a3c7478c30185ff19a9478e6d18607199d47863f990f4a39b018c20f516f8c3a419a8accd3f1a861a8469d49178382070c48b8919005944662ea8eaca1d30864144508d8382070c2d7908ca1c3175422d8ead892a103a574c1c1038643a22cac7450b292b8e2348d66819712144b84007800e032c56ccbcb0ca706d46b340cb800e032c3298d13180600bc56c8d7b088a2b8c7568d3315d2363c3b191190fde182408f90e11995) (ReplayFast.packedGroup 6 0x9cc71c48399922307c65b827309520a6c56d47d386d60de4219843b230232746b184eb09da09cc6c18c5706120b9c45d479b86fa0dcc90644e384f6138a32ec2731921138e1be80070a9a0fa424f80c906e6138a273c0c90012001c2a6837d03820dcc0e181fb201e012424f802d020609ec271c2b309c6139c854866f0cba331c60d8cb7087612a403487d28cbb17d414d8c1f086a42ec61644e791ae236c24284a9183d138e5f48bdf064712a414d88da84f72324004410387d600245f98d03090a214409483eb19760df41b982b318460a6c46b40c9801207040e181031a4e0fac064820583f6012401640c9819232fc5fb800906fa0dac1b982891d6609cc09482b3184e0a6c05088b8820732fc00480c902062fdc00385f500de070c0df8121184e02d427384ad1aa605d63388d5e82070df41b98129056503267e98cbf17ee00241be81c106d60dcc0e182b3184e0a6c41c8835005a01241448eb304e6259a004c323020605d40648009000e19ec6af414b8bea41da004c20512120024081832302ea0324003814b096a138c32e848517e609ec202465d9a06129c3378d1689c700241028909029612d4191810302ea0324003854d0382150c2a481c3201e19bc2028af7223a34dc13984e30cba1e6a57bc54d0a8615240e181bf00c6129c2548ca5201209cc090808d052a1d52202c40517e524260e081c323e6403c905414b840a05d40a58bf3087a0c8c0038103019241dc2f692108297040c1918175019200242428909040a340c21e814b000d242610283230012040c0ba80c9000e0df40e0836b0386403c14484810cde070c0e0900f0b9615342a185491636447469b827309c624243cb8619102e400c205913909d62bda58dc67b03860704807843d12122bfe1398cb09213186457a400980120812473c35904a108160ba810306462c6c0644009800e040c1918175019215340e085430a92070c004843d08862fcc681900f223a09cc10284e3117b19bc69b44e3838606fc43882c321be308a102c0310f2e1e6c39d90b511790026191810302ea0324004820517e510162538c04840b018c0e081c3040a2f94807920b17de02343a787510fb21d641fd829f0b0a301483b827b895209ec5ef420580c6001c01a808d0ea21d6414f92108013040c19181750192001c01888e70b5a0024681814b8cde138a004c3230296239c1b5837d04060a240ba81bd040a287c4b888c715e604dc02a840515fe00244848c4c840b0fa41b5837d04060a24191810302ea03240e081c3040a00b430c88be95ef171c69d420586d60df4101828900620c8c0ba81bd00aa100c204896f143a2bdc09b8909189a0534048877b0409242601881c3037e018c89f8791011a16143a79003040a048444d814d188a31741158e7491cf0c8c08181750192001c2a685430a92239c88e913f1075239e0a580310646001c0818175019224241208cbb00c202343a7874d0e76047c10482c511cd24260318323029600c408181750192001c046913f0e9e1cec10488e7848219bc1ffc54d06fa150c1b98549038606fc15a83fe89c744fc68b429f894e12f20a5c0910e9a047c3a782730646001c08181750192052c14f913f09c620ee3378ca489c744fc3ec80310a9a07042a185490386403c3378d1707f6161483b84a92012226c1208cce853f09cc64a866f1a6e0b141208cba82970c8c08181750192018c0308cbb04823252045c031011503262a681c1037a070c5ff8bc71a9634bc018843d07ce018c271829f04e632740fd900f093e11c46878a6d12122434064802d00a6315c47387d90e82052c1fc429f97fe2f1c6a58d2f09c6018c21e80310a9a07040de81c3107632740fd900f093e11c46878a6d15e6243401680530432315c59a814d01160a7c1fc483b89c6018c21e8031038606fc89f808d0f2235fc3a785850e760824616889b02420abc66344e380c610f401881c1038606fc2428d0f201e3274139808d0f221d442c2879920ee12a441d8c2c82eb040c0ba914f178e138c5ff81c30382403c64e827307d607f4016805518ae00bc6b18fe318fa2bac3a790032202484a271c1030646453c6a58bc717fe070c0e083eb02ea07f4016802f1a1e110c24285ad193a014c62b921518fa017c045874f0fb2138c1fc52158c1239646b15213836e33aa2d6c4430b59362e3388d8aa407342c2218d46a29f001c7fe84550cf635da58dc23b000d1dae0c581ba847719ec5ed417584761dac11d80070cde05d45d78323173a08ec1be81c106d60dcc0e182b5179e0a7458d900f089a0a245d5827315ad2c6e5df8b9d0a9a127c5db84850c322c6a0bac23b000e05d45f480612406453c905808d0e9a047c16292118cde30128a7d20302ea2fa403081c10386403c8a791f3180a482604690650589480e0ba8be906462fdc0e081c308862fbc807914f23e617ac602417584761dac0ba514f847619bc0034feb997e110c65b45eb80c208a416242779aa6110c68b41758476001c337803102ea0184046874d023e0b1413b8d6a82eb17ec0ba8cc2885300c42148cbf196e32342d6c27f1fae453a214c03100c202343a7874d2006047c1628ca504fe345a11dc323020607040e18bff178e352c663921300c200c42428443011a1d3c3a687d9023e0fec2c287ed044a08ec61643238206))))) (q (q (q (ReplayFast.packedGroup 6 0x10f489f4103999632046998cef1a9e17d421e90dc8073002402d8b9d00722e8403d8103027e2f2c13c8eab175e04a45e7413f8476040a094c29d10ae0b12081c00900722e8403e8bbb00f62ebc2fa8079174e2e7402d801f178e04a414e8bcf02062efc21d87e321762f5c5db85ff027e18743f28bd30b7244ec3f7811f208a436c20f830d09fa41645ed413f801200e45d0807d17762f1c0818bbf087601ec5ce854d06fa0dac1478bcb094209e42438af304b206dc23a4103801200e45d08b9d02520a540814129974201ec5e38259174201ec5d7805b00fa2eec2fa82250f121e640948bcb0f0e400c8138bab0bae004409f81c784da032a09fcba100f62ebc02d807d177617d44614103837e04b408e4039801200e45dd8083175e0a6c1b980ff06fa0acc5ce836b020604fc1478bcb04f2259c09b868117b504fe081800900722eec0418baf05360dcc07f837d056619bc33e8bcf177e04dc2558988825309e41614103801200e45dd808304b206dc5e140cb86b2087201cc0ff001206fc5e180cb00fe2e9c1188039177e04dc09484a90482256c4d78bc702ee10ec4f18531139900e6065803905422f3c5e183e7173a02d4004801106fa0dac1bc813f047a040c2ee90e108b6442486a828f09da0c1410e413f801201fc5d38b9d00b62eac09f8ba5036219dc12d413f807609cc0fa813b001e1de48139101178e09145d94129973a2eac139836b06fa0a2407f8bbf026e12a44b940398072002411680ca820710545db86730cee2f2c5e38d99027d00e607f8039177e04dc05440398012032c03f8ba717860f9c5ce80b500b606bc5d2813b0072040c3a0875f021212b45e7867917b5040e0de81c710e5032e5e1841501fe00240d28084815312a44c440a3806606b45f04009801202c40038009014602bc1b5837d01520a241078ae9042207ec84680cb0c7216cc1f58249049a08fc10681bd0a860dcc1bc8549037e06d40d081ab09ea05d4199851f122a220c45488e911e6245c0a68177187d02a60038009014607040e180a903f60124126802d07d602bc0e081c3026a21240da81748153001c00480a3015e07040e180a9020604d44178831107102a6094803d0012032c054848104fe09cc3be875b0412002405181b523ee30aa065c009014a032a0bacd0b1ac610dc69540cb800e028c33e812903860704065802d000e002405181750ce619fc13d823f15fe04d4418427b86fa06f41b982b5154a42a443b88b9019a235a0bac1c30382032c01683eb000e002405180af06fa0dac1b9826d051208fc20281751a0632dc33982b51a2e2a9414e827b183d101633983eb1a5e331c1be8373056a35fc552829d185a09ee25688da82eb0fac1be83730ce60ad455290a911a610dc65d8c231a6e201c8278870825300240da8bfa8197001c00480a306fa0dac0de837303f607f414486730cfe0ad455290a9117221d446a80cd181d02be2ea804b08be3ab2054c1b51931028e05480a302ea001a054c009015e07f43e981c1038602a4123823f01960fac41c40cb8196343c64e8d2f090a00f413985c9208210d47eb83fa819715342a18549019604a473890bb0f8e179c3a29027223904a66818c910bce409c2de9128819710ec2208d028153002405781fd0fa62fbc1238243047e2ffc5f68be5014a010c2dd8441038206f40e1802d07d62fcc2f3913b0fe21f6480183fd041640e427082dd02da2f82051c009015e07f43e981c1037a04a4121823f0196028c5f28bff180a2fbc5f680430b7a11043b187f10fb2400c1fe820b2072138416e8be1008e05b2051c009015e07f43e98129048608fc065836b06fa0a242a6849f0152101405181030192110413d40a38a9a002405781fd0fa6127c094836b06fa08fc1448243019602a400384e30142028c4b944059a5e32746bf8d0f094e09cc2428afc815307f40e081c307d6182401680a91fed032e5fb8d071aa6352c6728eb3219a10dc6a38d27213e1bb46ad40a3880a139c24280cb01462bcc21a84411a5d139e68184a71a2d138e0e081c3005a231c2ce85ab0c9e232c34584b70e66233213dc273090a327465287c3053d04a60048247015d040e32e8bee815f02bc7e980af02520022064c54d0a8615245f98273223902be13d836b06fa139c14480c90012001c2718103215219bc45b803b04e62364813877d0f021d6c3e280af1ce218a2057c5d500961f4c41780af081e12041048c2300962ba485848d9985a0a6c66348b7991a0a6c60b410389c60dcc1be82b304f60dac2738289001206f408185a7116e21d413980cd192a235485890428207032413d80090a9a07040e187d3093e040c41cc0a500591f4e0e081c307d2012c01644e386e60df4159827b019200245f98be917be0a6c1f581c10386138c574802d1fee02bc41a44e38a9a012c24f80a1130e262425a80a9130909ee064800906fa07041b981c309c609ec15987d317d22f7c254829b11b22624050802c8fa70dcc1be827b05661534271836b09ce0a240648009000e1f4c57b849f10721214484891d04e62bcc05180ca923b32347198c170bea12a405a829b220d24260e081c3005a231c484891c95ef0dcc1be82b30fa607040e1804b005a02c445f8911121309cc464c4a9182d1f4e0e081c3086a20e4025802d0fa619bc85488b711b2) (ReplayFast.packedGroup 6 0xdf41b9807d010230c41598c81053602344c2874d0266003c05a8c02840b320403c8c31214e1fb20bcc6531796111421c80371af634cc0bc8ca10b92001c01080110eaa332c6508081190201f4618805b06fa0dac145829b040a300c05a9139001e1de2102c007002202646a781bd038604cc0794179800e0204640802100221d54665807d1862016c081824b19dd040e14d831102f241941104007800e02646a78133020635ec04c8d4f0b5a344c2dd844f1a6642846c78205005e01145e5844510e60fec24084be90e702646a785ad1a261f643f88762840b040c6bd80991a9e113c69990a11b1e178c1f585ad1a2616ec0e081bd03862ba40798755005a0c2c1368ccb03f630c465080670546010c10245ad80a2125c840444f820635ec04c8d4f097e125c68984370132353c25f84971a2612040818d7b15b216ec01b844f07f512fe1be836b037a070c07a80f9009e0a2a227c03700c6416a081c0070132353c0818fff1a6604cc7e98c31095a19dc6c74123809a03ca081c0991a9e040c5e58fff1a6600241668d13087204cc4e6410386fa0dac0de81c3049a00241458131008a03ca04cc4b30246040c601809906fa0dac145812f020d048e0918c311796017404c8ca1006a16b404684bf0e9e1d346779003208a00346c9844f1a6612a483b87c1083617c46c784fd1b2e3a546cd444f81322f2c2d68103180612fc227805107d21d5412845ad824630c402e8099194200d40818c03089e0144219843d088e34cc6bd8d670b9e39748848c5b09d63e646c944bf8386040c601844f00a206f41be809906d60a2c07d84811942048c618805d006a0fa41b9808d0e9a1d4408f87590b5a34cc25f875519960acc403829b1af611342ab8a308eab07040e181fd010600b22d6c099194200d40918c3100ba02343a69045095241c483b87c10836332c2f88d8f09fa365c6cd832520b1113e04c8ca11a261724259854d093a048c6188103180606f40e1844f1796110c02e840504da03ec0268c5b028233bc0db8d66889f0df41b581bd0386011414580fa880b17240218323a0ba4102102d2052081048e04c8103180612cc1be836b05160494083c54d037a070c07c80f300a2127204cc103180612cc2a681c1038607ec02781071996081404c900f005a344c24e83eb210234cc03785f50646048c5e5803711350c8e0818c030386013c0e0809903f600b41f58d33020e332c1be837318620acc19140998132113c6404099880a34cc102810719960df41b9816f0b5a30c425482b3013241822d6c0711796041c66584051a6617d402d82050206300c0df80910e9a047c11282950a37049408e444f880a34cc1028107199601e48428c3081330df41b980ff09520a6c04282b301322c72202c05b040a041c66581031806013c259854d037a070c03b807d179630c42028d13093a00dc07d826d05361d540464405810201f403b8bcb00b630c46408205020e332c0818c03009e10146bd85e921ba33bc14d880b0f121e343cc90b505860234136803321360bcc62d4405990230c4665837d06e60de4226824b056633bc199829b06222c42102c1071996081402d8405179610f422384430a3634cc6bd8d131ace320403e873f1862316c019824b15d640bc6774405840a01dc699843b049a35ea102c1031806013c0fd81c10386403c227802c820f07040e18107080a2f2c03a8205201e113e1f58d13086a34ca202c1070382070c21e84431a66344c041900e820f041c02d807b00ea020c6188bcb1a6612a41208d7b0bce41e2083c1031806013c0fd84b30382070c807802d07d634cc0838c310952244c11f824108e1041e0818c030386013c259854d0382403c24e81252101040e0638107186221cc2d6844f080a2f2c0838c310966031c43a8d7b000e018410f807d00f2092c0814875880a2f2c0188061011a1d3c3ec844f020e30c4259854d018e12840e081c30c1a39c4689900f200a3e6c03e853708e9113e2028bcb1942113c6bd844710ea332c030917090eb041c61880c700f6001a2d6cccb00f60022227cca10b5a113c6894873880a2f2c0638874889f173c259854d018e12842278873081d16b62028bcb006216b2202c1071862031c0388006840b07040e18204820f031c0838bcb080a12a46998077000d10162028ccb01fe12cc2a680c709420df41b581bd06e60a3c159829b146a2c840668ada880b041c5e580c700ea001a083c0ff0966153406384a106fa0dac0de8087020e00241478137010610146994107818e041c43ac4b30a9a128421e8447088634cc6bd8d130b9e4504439c011000d041e05a805d1996041c6408031212216463a6829b001d041e665803100ba146c848874f0e9a1f6482290e71a66164408f8227061a041a2c8c5850bd217cc6bd8d9702fa113488a8d128a3710f42238d3315de35ea083c74d208a01740e081bf21ce34cc04081990a36002c049810683ef0a8c2f784ab2159041e0d18cee801f07dc3ae811f044a0884083859102e2003a438c5390a5e428a424c29b130d10162548404907301f446e483180f604823e3d1eb1d76341a3e1cd53058a32fa3afc5eb19751d6e819865d9f5e0f62314c27b09c712ac2548d3688bf12ac6024405928625cc06689d484f715342a18549184e40242538c22841306f40df81f2827f)) (q (ReplayFast.packedGroup 6 0x2402d854306e610fc2f3808d216a1fcc336860f0e4216e43488dae8193003c004805b000e03240b98d2f18462fcc05a841b21221d343ae827f02120a8425f8d3684ff0024008827f097f001c3388d42889f3ed411689848837111c20d8d2684ff2fcc61180071a6e138c693827f083710cc22280991a0509fe0039091216a1fcc3b18d0321c234aa0b9c0070192003c004805b002209fc21f85e70836113c018808d20ee1d3485a90450fe61644615817304f630cc870919882e7016c03f8c130fbe30e42f380070bae0084328861d097e419c0b9913a8b23002403f8007095212b425f8c770ce6320a25fc5e700b6107c27e8007003e1f7c25f85930b2219cc6b54593843e478c0038d071aa6356c30e87e51aae1bbc672832520b2357a2c8c011000e43843398d16897f179c87a444f8bce10fc0038bdf01221d3c3a687d9208a10742548bfb17ee438490582df17dd106e21f800900b6001c20d803117be2fa440c9085180a19cc5fb441b801210fc02d80070a9a150c2a4808d0e9a047c20d8c1b058a40243388c3a883710fc004805b011a1d3408f85e7087e41dc2548007100e483c3398cbe87cf16ec1fd427f800e30b45ff8009002209f48ff8d8b1afd0326007800900b6001c8f98291011a1d3c801827f1a5e03243e68c9484ff002402d91f3000e003c148808d0e9a411413f85e720ee0f9c764820487cf021c00386731d922324002427f8012021c12a823500fe016c8f98007001e0a44046874d208a1d3c801801f193a2ffc6168c7d04fe1e448ff87df1a1e171c6bf8d8706133a3c6c142918012004414882c7887e09f613e843d1a950a462198d2f17e6111c2228d270ce61efa13ec43f0872358c8708d0e840b305c3e08ca482e312b483b40d18ce6001a007c009010e020c0078254816f112488c400f801201f4041808100b6021c003825901a219cc0c7800f016e30cc6168c1b1c6e307a05bc1710e9a42d408f87f3038e202c05b8d7e838f331c6678763196d063e2248098801f001c21980992416063c0078445196e31bc405878d216a2baa007c18f24162ffc63e8cc711b2003a0c7cc2d088a307a068c0870012020c12c837300fa0df4159808100b604dc068818f185a111c613418f831e111c63b8bf7197e00c41f3418f97fe31f466388d90062003e05a800e81a301f4040808300b603445ff8c7d185a331c46c844e81a3016c041808100fa05e406890a91312063c60d8c3317be00c42f5418f82e212ac3a6913d199d05e66138c7717ee32fc0b88031016a1642068c01f000e18742eb80210c0216cc03e80810106016c0688c1b18262f7c2f48031011a1d3485a811f0fe642fc3078c3902e716e43488c3681a3020c02d81710e9e1d343a887d90e76047c3cc880717d200c405a8e71196e001c2eb8011038e001c0de8543037e0344163848107a640140f9844b021905c604690910145026624a9004812b04bc04a8008812f0044022800880e712648404007800e02646a780731af6119c6b340738132353c003807315c62f2a039c0070132353c03990071a6501ce003807300c6344c01b8433011a45743a740738132353c003845b1acd001e04c8d4f000e00440bc8d1302e201cc618807d00e201e46998bcb190210fc6bd8d67059a173c39f90d51806442462d8d93040a00c4270813b1942171c173818e80e705cc665817102f2344c00380110132353c1be836b06e60de407f8097190201cc0408bcb1a6610fc6bd8d67059a1cfc86a8c5b1b260814650829106120b9c159829b23be2b52102c73f059a0df41b5837904960a3c182909a812f05e46898007002202646a780970ca62f2c01a80311942300c2ee8814812f001c04d8bcb0132353c0bc8d13012e16b460180b502e6332c003805b04f9025e0b98ccb02f2344c003805b002202646a780971796081460183e7816a09f614d800e840b0b3440a85dd04a9003e007827c82e705c40bc8d13000e016c04c8d4f010601d46998bcb087e35ec6b382cd0e7e43546018c5b1b2600c41208f99194105c600380991a9e0df41b581bf0ca62f2c102807b010601fc6188d33190212fc099828f180600c484880b50e9e1d34822822d02e22ab455182bf03da2af20b8c3e700b608c411681710e82164c37888d082e305c40b98b11020a106a25fc007040a020c69983e700fe320403d8c310ca62f2c0bc8d1300b602646a781bf0b5a300c0189091016a255c423874f04621d040b889aa840b194c5e581791a26001c04c8d4f040a30c4096807d00f216b46408c03006212fa102cccb0ca62f2c0df81791a26001c02d80991a9e081464080811a6617d439e85ad180600c4848907712ae1d34082811f04491cf604c8d4f0266300c39e87ec840b332c3298bcb000e016c04c8d4f040a04cc601829b089f00c484880b5001e1d32102c653179605e4689800700b602646a781bf0b5a300c0189091016a1d347da800e82f3001c1028075179600dc03d8c31010634cc0bc805b0132353c046874d208a1f046c7844f0bce47a2227c007040a020c699807b186205e403a8bcb006e016c046874d208a1f046c790b50fe602646a7867721ea35ea102c179000e016c6658653179600dc2278d330bea081425fcccb179634cc6b3805b036e443c677444f9996194c5e5803702f2001c02d80991a9e) (q (ReplayFast.packedGroup 6 0xbfc62887630ce6317217fc0a307d61d54007804f108207f41f880910e9e1f642c842918a9a150c2a490090522354a16fc0a3001e0bfc16f801100a201340278587097e1a3c2c985bb10821d8c87a8ca518ba17940a08da319e642dc3b18e6f1b3e3a5c63c4593992216f468b85e3201512fe028804f009a0fac00384bf1922312460f85bd00ba02343a790b520061fcc105860f05ce17942f18d1b1a3e194c68b44bf80a2013c0268017216e12fc42090030b760ff4270800721ea17942c88c4118c6082c16e86a718c2174c3724591a1ea17943b190030b760ff4270860907d6001c73786f104160b742c9800706d635bc63c85911ae51bc66528cad1952194e30e86910ba6419a2c9d00309c216ec30483eb000e0dac105814105ba06dc6798cf719f6164630e86bb0d4240aa2c4c125037e41f22c3c091001e0b7c027804d00a2005c17f80a3216a1fcc2c38589216a1fcc3a787d907d6001c65b81c7188a18743008e6f21ea33442f285d319aa1a442d94589a16a1fcc8b4458799223234273c5bb083717a430742df85fe028c1f5800f000e07040e1875505be120424d841b09ce02343a7874d0fb2047c81f8c91196e07ec405802d00fa0b1a273c1c10386016c030802d03f6323220dc0a307d61d54043820304a90b7e05183eb0eaa0bfc00781bd038603ec840826d05be1f343c090b5011a018402e812518350b7e00381c3037a03ec14383eb0eaa323403085e9011a1d3485a811f0fe6202c87d90f505bd0bfe05183eb001e021c00381bd038600bc01b803500661d5408b849b1d7e03ec225828719310b7e16382951071045e6488c490bae0a1c10e82f304b1028e0078087000e028c08b802f006e00d401982df0966106c24d8cff1892175c143821d05fe0bcc68d86ef19b9106e0de81c301f60a1c6488c410baa3afc20984ed08e90b7e0438007037a070c21680fb050e001464890e11931045e08b841b000e0b7c031808d0e9e1f64273848107ce10b2273c063011a1d3c8018007037a070c07d826d050e1f343398eb285bf001c0de81c31a4e1264039812701f6308c136828700ba3254046877b0f99045e20d82df0e9e023402d806300ba045c0928c2285bf1f64801858705be139a2c3c4b3010e001c2a681bd0a8615240e185d509363afc20980fb08ea13ac13682870f9a447465480630bce457a273c007037a070c67f8d0304060a1c2f380f320ee049425482c6822f070c0df806300c2017465d8c23055e045a20dc04f00a2106c25fc74f0121106e67f87d905bd0ffe3e690470839028e00780a303fa106c1ff8d370bc612fc271c8410ec512fe00381c10386340c1f48051005a09f402d858887ff001c0de81c300c6179c83b808d0e9e42d43ec90030fe612fc27182df1a2e0ffc24d87cd04da03ea271c05105be345a25fc007095a129c3b18ec9097e01440278cfe897f10b40de81c3058e03d407d8127050e3aca216c4990936341a20dc1fd000e07040de81c3000200bc0018037006a00cc1ff827d23fa0b1c03d802d07d233fc624828705fe03ec68d84990b72196c683427d8a9a06f42a185490386447413e8d0287ff06f40e18d1704fa3292163c1bd0386307c13e8c168523049c7e9427d8936032e14380fa81930184008802f1135028e051806106fa0dcc15a800f0192032c008802f011a45141ff40cb8192018400381bd0386032c24c807301f6049c1438c33194a00d4084d1450119032e0648d370a9a150c2a481bf1aa6421428d9008819317a40308007037a070c14e82c51ce604a43c4878d0b0e16ec1368e5f216a1964046802f01f6126424d84e71a0d028e0078087000e06f40e18cbb199e018c7648c8d0bae0a1c0278259043a03ec17a849919a232fc2dc865a801f001c004801100b6003c064807b0146032c0848be91976333c018913f011a32fc85a87f3038e438466141098012032403d80a3000e003c065827d00f2016c2f48291241600c40198bf317c604246028be1240243742dc8bed085a3022148c00900b602343a6811f21f60a74004805b0bd201e46418d6b21ba09fe0db8cf284fb002402d8bff198e35fc0189208819700240088291019609f469740cb887e106a051c0070c3a0024064807900f6003c02d80110ce619c413f84bf1a86028c14a81110cce0b1c004805b001e032403d80791a86166c0658bff17d204242f390fb0d22047c60487ef22c1032e00480c900f6003c02d80870a9a06f4018808d0ea21e6412a80cb093e11c44e5893f019a0b0a065c009019201ec07f8011010e001c0df80cb12ae40144e982590c8a0efc10e81d306961ddc4d588231cd5032e00480c900f6003c0088087000e11d412c85371f36191406544bf8012032403d801f0042021c00385b30bae095213fc0070ce617fc13f8d2f17e632ec6398d271a7e00c422390a7217d09fe0038109006209fc13e8cc718fa1f8c6c3427f8bc210fc764808d0e9a42d482287f30c1e43d42dc827f18d631dc80f8c8684ff17843ef8cad19aa35cc68f8dab21ba13ac67d82f5238104265ff8be317d2303421f87e28147001c3388009019201e403d800f00b6350c084803117fe2f8c5f4843f0bce43740518bec8213002402d800f019201ec03c80070ce2350c008810904fa331c63e85f521ba05ce9098d628213168c00386710c3a) (ReplayFast.packedGroup 6 0xdf41b98755010201f48a082b3026e482c046874f049605e45f48be317be040c5f6417986f20dcc19981bf02f232dc6358c1b07ca121405a884d12b245344d64179840a05e463781c71825081666e8c1d038f1214424417986e60de419f831102060ccc60f84851359050602d80211a4e2fdc3aa808100fa00c465f8c7702f2309c0818ce48213120400480210146001c002808706fa0dcc0a081090eaa01f41598137130a19bc85441098012016c03980050212001a0a0d0430902002402d8073000a001c226810997e600c4046874d0ea2047c3ac866f00b634dc16284bd197601ec3144073800a04240398031000e19ec6074109800e00140518073019600d401b800302123acc648849b2102049416384a920ae20ea084c007000a028c0398037037a070c143824101f603cc24d842d196e42140928c1e819700d401b81bd038603449058c910932032a039c0630146001400381bd038604240bd814101a21264039812701f609b4143808d0e9a41141028405183e1f0468b414182f604240318415014600140a08241038e02343a69045040a09fc13d86290f82354a13fc063011a1d3c3ec8007037a070c83b82910bda09b407d84810936454c68b41c7837e01ec16f414186fa0dcc0df82b50a36071c20a907704f618a40a08cbe82e300848394109800e00143378108827b02d48a84109827a001c002810902e217b433d8da682e315342a1854920ee05c480484a91aa6119c6b54171894e12b4613846718550426031808d0e9a047c004807b021205c425382c5197e119c661417180c602343a6800900f6071c03c811f199e35ac0b88c82838f17b42fa8cce827b018c046874d023e00240028087000e19bc0a5813d00f601e43e181a9023e333c6b58c830bea05c689a827e827b105400481bf026e04f4227827b1399052e003867d000904f620a920f215202ca084c14b20ee17b466740d188ba4462051c0110012013c0268051005e001400380a302e205ec09e81c7048a042403182ff061212fc04780d10e9a411410244bf9a2e414460f430980220024026802f18ba414460842ff99e6414460e40d1a0ba0342084cd03189a32540848ce085bf049483e42918e9e1d348019045083a16142f690411949071e0088589001106a6253920682f70014337800682e305ec0518007000a19bc008800900a232dc65d8439005e333c3cd85ed02e2306a0bdc0a3000e001409e867d0cde087c01780110f3605046118c270f1e30ca0a0c061043e02343a6811f208a0b143e190e71a6d04f6008800900a219f408bc1170872110c69341179a0610f4683410b858a08942f98da2821317240a040d18b9244da051c005001e1864002400f80223ff2002c087000e003c00284331d7e028c21f8447088a47ac2168d0301a2004402787f681a30fac00381bd03861d5403980fb196e049c13682870bd2307c64887ed006a1ef43e640a3800a003c00384331d7e343c2218d4b0146032609980728147358c2218d4b087234bc01b843306fa0dcc008804d23da315c6bf8ff5185a0ae402e80890bd61d3466390fd0c1241247f0878309fa0c348788c7c800b003c00280a31a1e00dc0848cc7022e34bc06885f500c20234064810b0e9903460028109198e018400780a31a1e00dc043800701a2023464e874f0bae0a1c10e87d904b20bcc17a8c571cde360a08bc0050212331c030800f0146343c01b8007037a070c08b801100fa0344616808d193a1d3c3a682870fb2047c07d90e5090204f208bc3eb000a003c0e081c3022e32740b9c1fb009e00b208bc00f0212001466380610146343c2e4811701a10426002800f0146343c08483eb0eaa013c64e85c9022f013462b814102e504260518d0f006e001c0de81c31a5e018c0848c9d050e013c07d80f3090212640468d4b0e9e1f641fd81250b0a30b425490768213018c0518d0f01a2013462b85c900c600dc003808d02821d3c3a68ceb0fb2400c82283fd1cde082c2708d831ac60b742e986bd0d22361c3ef81a918f903460518d0f016f172401b81bd03860234202874f04da1f640bd80fa8147001c0e081bd03860fa42ea805109363afc20980fb210209b41438c9d006a028c66381fd0eaa00b4697805b00f601fc0468c2d18fa1d3c3a69003208a41043e087df0b8e35fc6c391e30611028e01a808700c202343a7874d2006047c82085850b8e1fb41128d83185a0a542758127107211d2002c00f010e001c0de81c301460fac16f80b7005e00dc01a80330eaa10b408b80fb038e0a1c00240b785be028c0078007052202dc08480d1000e0fac3aa80510ce6341a084c00f01460a441f581090eaa014402785928213003c05182df052202dc00381c10386042480781c71d66354c65f85bd0b0d042665b84bf00c2042404641c78baa414a084d0a9038d02de003801100b6020c03e8109016e023465b9145183d0a4616f80a3001e001c0de81c307e20bfc148801100b601f408484990ce603ec1368287011a101445b81c68213042465f429185fe0b7c003829101a319cc65f80610bd2034444d81098212309a148c2ff0b760fc416f800f097e42a4148805d011a071e3a690b5023e1fcc87d81c68523306c148858780c239ca25fc08701fe3f4c14881270bc632fc03087c685ff003c05183eb0eaa013416f80071082)))) (q (q (ReplayFast.packedGroup 6 0x34ac68584351a8d00be04a802f01360022017c0970145003e0d08520800b06d40038003001e10cc002844b176e11545e385bb07d601cc3aa802f007201345d2804f1756027c5e9845100ea2f3c2f1876322161fc4270900304160b7435d87030d1501d600191e7000d01ce2258bb708aa2f1c2198baf0bd23a6487a8ba10fde01f408f80730c0220e47f282950a1a08940358ba680e701f43cd400f8006003c01c81250006001c002800f00e62f1c0648bbf0f0a2e9c1f5837d06e60de45d0866f179e0ae425582a11ffa2b7c0418bd7067a040c5d740738006003c01c80071d7e02dc09991ea801f02dc0018039000e3afc002800f178e01d48f5400f8072003c03940b7800600e4002800701a22f1c05b800f174200e403a8bbf07d60df41b98755175e0acc14d866f179e12ac58e40d18006001c01c8ebf176e00141f580d10eaa04245d781251d322e82068c5bb002203443f887630c1e2f3c2f290eb0a162f5a084c0030072028e039800680eb0dac0de8373037e01d2002c003000e0dac0de8373037e06d401c800500eb15f409981b71fda07ca002c1b5000601d4002800700723afc6cc8bb70b762eec2f38bbf22761fc43f7904501460346801804d009e2e945d59039036e2eca051c0030072001c068805b083a12a405140d181a212a42c48ba081a307040e18911122600b2002c005000606d45e340cb80de2062064c1330071027e73782e7224d01d621980050006001c03a809f00722eec5e38baf00de032426685ad0ce62edc71b8bce819301d4001809f175e00145dd80390866001c2388bbf00a24214051c073024a2e8204fc0a3013e0022051c0c9000d01d600380a300ea0024064c045025e01ca051c433000a000c00381bd00722eec5e385e7014613342d6849900e62edc07c804f21ea09b45d587f120060222051cbc71776179c0fe8433000e07040de81c308e22efc1f485d500a2126c016841301f6016c03d84ed04da0a1c5d08ba5175612a401f83fe800b000c003800508d608ea044c0430b924102002c0070cde19ec33e8003000a002475f80a3036a0222051c24717b50016003866f0cfa000c1be83730022001475f8073014601d403d8bbb177e2f3c5db8ba1057218a421a82a11639028e097808997762efc5e78bb7175e10d43c74073837a070c079864501e90016001809b0071000e003837d03820dac1b983790386021c00280a300e610cc00180d1019207f433780890cfa19ec08b83e91d7e1cfc016807b057204dc0658241048a0a8418083e3183a09ec19d40c9800e00143378007014601cc001800501a20424044829d0191042665d8439087a32dc8708cbe81a347d406888168193001c0518073000602241be8373056a10cc00280870192045c75f873f0012016c065813700f2042c3c690b5021200c40198be082170b143e1843d197504268f0843d15d631ca065c1bf023a2624314827b095a349a064c0730006001c00280a301a2022406580c908721d7a064c5eb196d022669b8439087a345c6a990e11ad5000e039843301460014043800706fa0dcc1f585fb0eaa000c004805b010201f4159866f2152052c09b90a3131203240848d6b010e04dc1b9837d0566002402d8379058a1e3485a80890666260408584ab18ee0c44672410b98260c4460e40898012016c12591f3011104268548989019220cc41b837306f2142c19e898102161e1c3c48761021215342a18549180a40246418031027904262fd81bd037e17bc3b283d310e207ca064ccbf183612ac667400380e610cc002800300b63ff2001c003016f01f42c44003800e001433783eb01461d540398433000e3afc002800322ae02da001c007000600dc0658cb71a0e307c0fb8d16816f0fac051875521520dcc1be82b300e610cc0038ebf06f202dc7f5920304ee2b7c19e80c90886307c6378d1f0956040e18b8b148193309c63b8103036e339205bc00701460322039c007000a19f403980a3000a06fc08481290282090464a803502f634dc0bc8d03016e016c02e82df184505e60fe8007038206f40e183e9093600b407d805b00f609b40468c230ea20a847cb414180e604a408480a3000e00140de81c3197601840a08203050e09f412580fb006e3384240808d0e9e1d343ec811f07f20fec04984e10b8a45620a0c12900e632ec0308007000a325401a808d0e9a047c1024129821205042c483eb01461d54094806100ba306a094c3eb01461d540e181c1028200b40fd8109000a001c80d866f025105060848005000e406c1f580a30eaa06f40e1805b010201f433790a902520a1c12580fb0902050401b808d0e9e1d343ec811f07f6161433d822519b105066378cb71a2e33742f790dc825305040948d070f8600dc8534141837a070c6528d17006a1014046826d0e9e03ec3ec9154825306f40e1812904da03ec2408141058a1e243c68759216a12f404684ab006e307a0a0cc8d196e00d482d9152825304a46468405196d042603980a3000e00142e5808706fa0dcc0048021028204240e3875500fa45040bc82b3026e19bc85484291312117c5ef41c7814601cc004814100b6001c002808717e600c4046874d023e071c03d8cbb040b0b1445e41c786fa0dcc61181370cde34dc31482b91d8905e6051807300120504084805b0042001c00285cb010e) (ReplayFast.packedGroup 6 0x42e1d4810a8f730b241d78be10f720c6a640c22b06a604f263ec21105190e6e30b89aa86b70e6c1ad4c79a12613da63bc6a7172531ce0c3833698df1b648624c6b86ce0a3a631cb2d18c30e2c62ecbe118b71b245e94c5798ae2cc41a28b2c98af0d1c1a18b4898a30b5c19a490984560f1c48442eb85920baa626c22b18930f1c7e84b9d876a2e72622c4dd0d3931061648c40955b1b245564c418682474261fc6fd05b20e0a61dc023002a03d261ccfad1f5220e261bc387184d30ce1a08b549863083c052825a985b07ec0fe825281df083c077828c9857011407a4c27876a308e1a383d8983f19043834c118d92304260ec56b2189306e05881ba978f0fa41f68bc7237d305e1b48b349827186434641038306040a608c3b906860b2413b8f550f62208407f825d0f5245ec15943e38d221b7a1adc35b07c523761e588dc981f0f04606c34f07c530262fd85b2980b1864200853708ed2fa634f8be883b30f240ec4c038d22470436f4bfd97fa05025ffc2b506a62ff61bb820490eb21d41024bfb85aa08125fbc6c122f52fce11b82b297df0b541c14bed9f5a2eda2c6cfad1f5216341bb883897d3080c17547bd89861ef25f2c4070bbd2f8e36090c497c30ebc1ec4839877e20e22c9c3b70b252f7e2cb86b8863b05dc18e917903a12f6e2e686b88ebf0f0c1f147198e323ef43af4bd7809e0134180483b8e4e20ea5e9caf70f691b9633486e4979f16f410548b786b222da5e5c01b002203da5e3c027003203ca455c21311552efe1df81d097770e94359870c976f0efc0e94bb3884611d25d7c5d10b9a0c1a5d5c2b5056e099c7d84ba78ca203fc15b4ba5880213d25d0c07f056d2e76329871296a746541df8f34966b0ae415a807b20f92c86038907c869308bc15b41938dfe0d220c6c193031a00b245bc2cf116d2c760d582589637013402783068fab0e8c3ea4b158d223f3c35b4aff89a613e427b852b1d7d24963ee8500917b136c2a741678746059c45e492392462494016458d877e3eb47d4858c8f370c042ed83048a8705ac3cd830705a6150a38ac8230e292bf6320870c95ef3ea413b48b982c222e2577c0b115d7186412c4ae98bfa3fa2573c051212d07662b5819503b12b8e30286de95bf181c36f472f878a1cba1ddc3bb077a2b4a46ac65f11a92b6e32184bc8edb1db41ec4ad98d96052a56ac187231d0bc61bb82f1051523a61d0821911d12af639583e2909b1b040b7884c90670e844194849877e21248ca4aad8d8e2d4a552c4371bb124261df890895470b3c19949cd8d6e0c0a4d5c6130b6524762fc86de87f30efc1fc81771091245e1de913285df0bbc1c1490984c20acc7e880ff0ca224240e9491187861cbe39783e292133eac8ca48e981d60a2246ec6d90e49236e0c5821f06712366360827691af0e2c1c48a2691ab18c48a448d182ca0c1a466c6c10ca21c52465c20d05192326322828c918f3ef481548c38c0e0ad245ec213060122e61098306916f08ac09e48ab82c20c0244dc6411fb1220e3938a9e90ef014427a48758342476a329c653104921ce0c484250a45213613b88499f5607422c6c2770b1a0742251c5450945211e10087649077199c07e4839a32a3fbc0e948378c8a420a419c15d0a91206637f82650705205e3068258902b0b4c180480b841a094a3fbc52d09a62b9a3f6c1c105a23eda3efc21902c20c1a3eac16723691f1e1a28a588f8710048d547bf8d6e0c123dec40109491e6e1d1908a8f333ebc0e9479187620ecc559478586ee0da41be875c8f030b4c34e477b8abe158c53f476585a200b23b0c4010b1213ca347c6d70d1d1d7e1e786fb0dae1b443aecfcb1fbe0e0a3aac3b3075e2aea3a8c7f90ef9086e10d828c8e830144209473f8802127239ec21905191cee2b683d10e491bc60b581cc8dcb19ac2d9468f8da216ca32dc2652291194e3a583d88c5314dc8d045f38c321a1a2f7c3b303a517ae1d380f1051d171e1d380f1035a07322e2c20d02520c022d6c2650c45142630c85088b2705dc0e845918742083476645898a8a12722c3c3a102d6152607881cc8a8708542d9451b859e1f52284c0b1097f083412d44bd84c20a2a257c6610cca16ca24ac3b7095d07de03381f688d717a440e446780c2023a1b0c38f06c1117e21d865a88bb179c89d4455888242ea0abc05502ad05e62ec817888a312cc314444f8796465a15dc09b057510b62698f1e885300cc5754411874643ca202c3a121dd0ffe03390e487f30ee474540b380de02ca1f2c0411cdd0d7e300911286430fac56f431f80da1f7a184c4ad0bda0a8420842ffa0de1ba43768f0281a3175c068409f8bb2027a173c3eb0ea90b1e23288aa8523020c824427f80ae426a13ec6f9092a122c8318fd884f70efc7d68fa904ee0744360816f0a4105a60b481cc84ef0efc388423b874a05943598304840b08ac84741c78ace0f2c390417b898e160a0bcd1b7081505ce5fe8bfb0a9d052e81681d082830f1c284413d83060f24199412986ee0d9c106828a822f0dc41b28645051d042e3268fd882130f3c333871e82070f4489140d1809e0a1c10e40c9891e153a05bc32106be0c7a051c06121f5027e02a8ec6812f119488240958382070c0b940758a161b82017c0111fed001675b82248007000c002802f178501ce1ad82508073)) (q (ReplayFast.packedGroup 6 0x1bbc6694ee9903a3b863778d94815f07ec0578ee11dd23c7e2f385e919793ba640e90f51a2a19c46924ee18dfe1bf40fd83e90bba16cc2ff8d919b2233a467e84630dd233e26c8c6ef1b223b363768d749b23118c3768dac815f02bc6718d390ec61bbc6828d3d08c634b2057c5e7015e33d440e86ef1b2236847668d1908c635b2766c5bb08ba355433f8da8815f179c3b1860f0b6a16dc2dc80af197234543c78d250cfe3422057c6ff0dfa0dd437d837b07d216cc3058ecd00de1e3c162878d0f4a040427e86e10666069c6b480af1a913b36669846319893b1e6988d1108722f22762c5bb0b723472260c7ff09823e6a002c06f00093aee13a904080cf019c14d80049c2309d47084eb78bb215b238ac4350906170420e800107f500162f48004877b0ef481986550eee1c52756c4c90c8a1a22755c34517c13a6613a83229d2b00dc8f84d8b9b163d421bcc37906e60cca747cdf31ea210f47b54d879b0e3d426c5cdf308723cba6c3cf2f086a3daa080c5f520d900f6244803d0202383a658c2750111194e329918a905715947c847198a7a160a382c12f094915b62948fb282470b3c1a6914a81fb362c6c386410aae3a3c49e80fd129a048c2a889451b162eec49c8351870e230a07ecd8b1b0e3a5c2ab8e8f127a362c2a889450d6624e41a383870d5e1aa474a83d10ada06fc09186f9105220ac6588be107b224ec1d889370dca03f439283510e0a1c62658c12319613a5e32087270e0d3a566c58d870c821c9c38385571d1e24f449983b3024615444a28d8b0d6624e41c3834719620f62747cd8b1b0e3a2e1cf8735113539d63638f68996332c43dd4e73879e1c7a613c5fb2145230e2b98731184d048e2ab8551128a20a44158d8b1b0e12cc4618943097224fc3208401093a12947d0854508f640c427c8fc50245230e6c58d870c82230c25985570aa22514414882b1b16361c5dd8939128612e449f91c9080218444a3849d08e2129423d804501e6042c3938735129a39c649e8d338d8e0e1c6998c269187155c4a184b30aae15444a288291056362c6c384b9127e19048e48401094a3e84461860120623f947e28da69187190424e8545094a02f47d088c30752369c0798fe5009a17ec27c87050d05230e320882910562bf481885fb0d0d0d461bb8d871b161cec1b38551128a39c41b7882910560d4434c88c30b651cee31a914886a315444a28d8b1b0e408c39d85691266251c1a885729ce3191c357870c86a31f847d48351129a308e1df913286a31f847d6859312760b5c1b78367105220ac1a883b3127a1cac3848fd90d5e18d4372868f0e3d0d463f08fad0b2624ec16789390fce1d2c1a8893d157b0e1c611435186de0d9c1a88abc8a930d4c2a448b986b222e23bdc5550ef531161de8ee885b30b64622435f81020d7a737c37d000618941b5828e8f630ee43d84e5d878e46f261fc1c1187d10be286842e9c77373c2208dec9c730c0c1ea83009997332c71d829d1ca138de2aa8557112d38ce16781af034a0c146ecc365066d36be00d801101f5346e0a98d1a9b573ea4735480f8766203a217c081085d369e00d801101e5368e30485b29b3f13dc27a86b500a2103a3a0c49b0e81366e13586229b3335bc6bdcdcf1af637b26cbc597085d364e2a284f69b1f0dbc1b283029aff07ec6bf4d8b8aaa155c4a54a758aaa155c53a46f187461bc20acc4d702b1361e2ab85531281343e1698d0e9b07111478e47df8c862eea178c8510976212a10cc3a104321f7c17883009adf35bc79384391e8d35fe0ff828a9af710dc6ed4d6f887e111478a4b5b8aa615445ad4d6b8ffe129258dcb1b2111359e2ec90ae9a37136c68d4d5b8aa615444eb4d5784ea3aca6a9c18b1545353e67786869a9717342e883029a7f33544de4d3b8b9e442269bc3550e712dae2aa855116d534ce7d2918a9a5f25f44c982bf139129ee2ab85530aa229ea178c3a105e124862a98551124134ae1d291c30e19349e0de90870a9d33de0fd8cf6906b20d415f882e9a3f038c016415985a2056268dc2d12255345e35a83029a2715542ab85531501343e356907e9a070dbc83f4cff8aaa154c4ee4cfb89b21b3c2904a938aaa155c2a88a9299ef07f41284cf39e7a3d8421f8de299df175420547418baa1d02368c3cb0da2314202cc16100b133ae1c58389071a28a23ccc3b30f3133962ec86b699c332fc4aa4cdd85a2054c0a34cd980f201ec5514cd5930e334615f8970999f06dc27a4b618aaa154c5b047659f961d941c1480b86b2202a665c2a105363b82663c5a30b2e1ada4e6c1fb04022732661c07900e206ea473c20d11cd27362d8859f139932fe4a782bf12a1319e0188c6699770ebc18d4cb78cba074a5bfc5550aa615445bf47bf860a1a443cd87be99631ebc2b946e38b5e169437148399f523eb413083c71071007600e801102d916762d7859d0d7932b61da83b315a532a68188708994b057c0e64ca18466096263bc5db0d711a8e3518c7716851a8e35286a2993b175c10e4c9984fe08742eb849c986730cc5a14bfb86b2084c0528250863b0edc18e454982fe2fea0b4c3a70a9103ae1d380eb02d12cfe1c88c108b1b0f1c2c646a38d462cfa64ac7a306c20d8a648c4d90a9d3236302904a990f19142f54c838b46433a426c3c704560efc102884d0669) (q (ReplayFast.packedGroup 6 0x7ec17a819f07d2015c2ee8f3505e60d3c3f5845b21c20d54802878f11a617fc65a42f380c216dc2dc82f31a7a3654223808b08963afc605434f869e111c307434f8dfe152c1c085411a52356464686e91ab9067e18882f50146047c3f78b471d8a067c20d8447088a34220cfc31105ea028c3c690b500c2067c5a342278902175c143864e833f23d437c86fb1a0a34743748d251a4215ec03a834f0e71028e0308b470622092c0518433088e111421f819f05ea317c1098355044e34141628c4a844f01841138807058a3052113d0050bd20184113830d0dfa1bec870878f11a63f3465acd3d0dd2350262fc807058a30543f58d051897234c68c47eb8fd609fa60acd551a52459461447eb80ae0dfc1b687ea85e716dc2dc8d951ab2063c69e419f858a3052051c3110dfa1be46768061168e0bcc23387f3216a23d40308311168e0bcc3f990b5058a028c14a8c5f217e31c40cf808d0066312a62fcd190dfe1bec7cb8d2088cf3b1420d42f58dfa1be467642f380c22d1c2f48311058a361465a82f505e6368462f85b90066033e30780cf08cd32d603082c50bba0fa42f48227061a1bfc2a583810a821bec0fd8cb51b4a323469c80910e9a411408084fd0dc132d603082c50dfa1be43748cb49b23177437f86f905ea08346ca8c0b0936193a6c2cb47062217a403082271e6a17fc6c280910bd21bf437c874d216a41143f981010c1e1b2c2dc8ced1b59361679a85ff0c021bf437c8d410dd234f4676c2f518ed32d663b8da0968f0c4412581b71ac92cbe179827e96570f84843491d8c0234c2469c6ff06fe0dd437d860122ca0acc336481786b209fa3f5d15b21c20a3a188c0af04b2184c18845d196562d1c1a18b2e862716046a4431183f61744604881711a60c4405786ff0dfa3cd42d983131a0a00dc3f584431a521a046a247eb8dfa1bec48e8cbd1a821fac3c690b508cd0c4e1898037087232d4676837b06ea0cd437d861912361b244794ced99ae17d475e8db3053a19d46d24cb58dfa1bec48ec6dd03161b7a189c6fd0df632e42fa83131a421b7436f84fd0a1e0c3448e90db21a64732189ccb90bea0dd41bd86c10fd60c4c19a878d0f4a1bec47c80630d8e349420f843d0d02342240bc81711a60c4405781fb179217443098f3517720fc46048bbd17621bfc37e86fb0b6632d45ec8ced123a33e628786dc99db17d403786fd0df61b7473086de996b2ec41ba837b0d820c4c19a8cb50c3223ca65acbbd086a2f043408bdc98131bfc37e83eb181132263778d70989f177437e86f9189d032e37c86e9019633e42758cc691a7234c66f8f35102e184c67648d3815e09640578bb51912338c21c81fb0ba2184c65a86ff06fe1bf41ba85b31b0a0ad467a829d11a5361633a8d0091a718644694c898dfe1bf40fd83eb102e33b42e88c08902f02bc40b4c4f89d61ada60acd2d1a1a35b43008f3491eb11147524311815e096430983108d9b349421c8bdc862307ec1bd8375066602bc12c85d104421bfc37e8f350b6609642a0854707d6149c1bd83750666186418888f50d9a2f646a084391a411b3637d86cd06260c5c63648f5976232f421c8cb88d9b23e436388f4862315042a383eb0a4e0dec1ba83330df623cc48c891b0d9a33f466b8311191124765e28d2d08723432110c6fd0df62472057c23f049202bc2198221034230547158c4e990b34342208d48989f313c1bd83750666150437d854718eb147c3704c4f8866427c6278c750ffd2c465888ce298eb0dec1ba83330df614b43704c4f9e3e0dec1ba8333189e10dc6388cb919be1bf437c86fb0dde1b7c3708d1d0b2e13f435b880309de312a627cf1f06f60dd419986fd0df21bec6718cbd18ea321427e8803189e1bbc36f8d3d0b2e332627786b6990b1bec3704c15844209240da845696231bbc69e47e39a021bb46d9478f898e421c34244e789ce10ec2208d0489cf34a421b8d0888af3b3467442239a5a10dc6864221849a069e0da8d64815f093411f8249044602bc08f8ced1992069c37f86fb00d644d418882c50bc208846c88d80844702bc822811f049208fc37f83750df60dec0d0833309ce17a4111878f18f5088e40385e90fc631b460a8b1119120c4c86d822318ea0a7422b916519092c4637d909f18ea01bc0598101058a0a5427e90d119091f8e2f486ff0df61e3e0359135217e08941628cf519fa0a547cb44e7847e06d466240cb8dda33a2057c7ef049208fc12680af1992139c69880cb0fc6069e6b281a718fd11a637f86fd03f63cd42d98d110bb60f946c240cb849a08fc12487ef015e33242738d310bea01bc6c48fb5044a1e343d2810109fa032c2ff8fb681973324676837f06ea0dec15a8d8101961e3c6178d4d025604740eb833318fe0c446b2846916213ede37e86fb0db93ed61268d89047e332437f86fb052a0a746c08f978bfe19b279ac6ff0dfa07ec1f485dd0b65139e12684e71b12427c6b244e7849a08fc12483eb19da1bfc37e837506f607ec360833509ce16cc2ed86eb1b09364614a866c89cf3324189837f06ea180415a8d81053a02c458840af8dfe152c1c0854103f602bc1f584e70bba32346c844e79e6a32d42738cde9e6b0fac37f854b0dfa0e042a081fb1e6a32342d986011f2e3e663768d209f2f1d8c3768da49e6b175c2ed8ee90bd2) (ReplayFast.packedGroup 6 0x2463748d5d01463522036c6030cd901a603484a921fd018637e86fb0c0e0c9436f403da09a2f0421f8d288067343469684351a9100c6030803d0866431c01e803100c209040578bbd1a62111c2228d291a5a00cc682403d813201841208031012234c40368d29007a032c2718d38819719e46a2409183f601840c785db0c120264036803d047a0904065810101220184120823d007a01b40fd818f0bb6026430480cb07d600dc63f805f011a1d3c3ec846918b206bc6b2409181060244636805f02e61d8c67a8c5319d102463778091216a1fcc3b18da118a635c2065c0cb0203353467386ef1ab1032e3c18d65191233a204cc0990062018411e824103f6341466f8d11031e176c06540998062018411e824103f6177479a818f0c0e338c0808d3080db00c4030823d048207ec04c85db031e338c698806d1a0a3cd430381018dda3502036c1fb00c202642ed818f0062040469a82411a6200f437f86f900da1204242864f050e2fd2036c5bb006e01b2080c061048200c40fd80990bb6063c25980af0dfe152c37e8625020212742388d05090624348338686820300f4030803103f602642ed818f048234c479a85e11139026601e8061048202bc0fd8099020206c4304818f1e6a16d4113900b1a2231fc01b848300be1fea113c0830c123964259860901063ad20d8c1010c4a026401e803100c208f41208ce3044e34c2080c101013200f4030823d0362175c678822790823ba20d8c1010062018411e81fb1622063e37f86fd07d6368a080c03100c2090437f86fd03f634c46be83eb0c12063a04cc03d0062018411e82410dfe1bf40fd85e11e6a02640808d311afa0fac0c7c5d70b6504060308241047a00c401e85e11e6a07ec04c86ff0dfa178c08085d70b660fac69c86711a8904067708cf08133026466f8d1101971bbc68e40998b0a00dc241806da16e0fea01ec03100c208f412080af0dfe1bf40fd8bc9176a2ef41f586090b66176c3778bd4806302bc0188bc5007a018412080af00622f242f380991772032c5e0806d0f4a1fcc40e8bcd0cfe2f72036c0af006201b40d28ba880db00f40308241015e00c45e485e700da0c7c20f8bd909fa0402065c061048202bc0188bc90b7600f42f3845d08aa1fc43f78b9f0fb241140c78bd1033e1c5406585d71799067e30186ff0df612a433682af1745032e2f386ff0df243fc38a8001179a032c1f3418f80c209040578031179216ec22e87ef208a1fc43ec85e708aa2e7c01e86ff0df2129c22f871500022f3411383e681970a1c065409980c209040578031179208f45da8f350c0e1bb45ec403380c208f41b6837b08b600ca01ec061048202bc0188bc9082a08f41b6837b086610dc8268bb917822f14019c0330ffd00c620a8061047a0904057836d06f602640188433087a3b1c3ff8d651a9a00ce27584ed060a1faa018c0610482026403186ff0dfa00f41f485dd20ce36040c787cb0f9e1d643ab808f006200cc6008c591aca456c2768d4d1f36120414f418f81320184120803d1e6a181c6c486ff0dfa0fa42ee90671b0208cc11785e1239a1f0418f84fd185e1dbc63f403d80c2090404c80631a2200dc04780630e9a41140c78d890be20c7c20e8c7f00fe067c6c087c1094e30bc6a68d8d0cfe35f42e0803d03ae0b7c600419f8dfe1bec301866d055e30bc2548d4d0cf236320c7c6ff0dfa1bec30381010dbe13f411591cd0bda19b46c040cb8902193a04cc06101323cd430380cb0dde1bb46ba8c4f1b59032e03080991e6a181c11e80cb19f9026621f85e700c6018411e8099163e337a0b9c0372171026604c843f00c63a5204cc43f0bce1eac8e684fd00c210fc04c8c711f321bf437d860706621b9a04cc4fd0dfa1bec18f80991a41040637e86fb0133181c36e4061815e0c445a380611762026465c844502e63c7c87a87f10fb201845a380af1762026465c844506220bd40808cd282e7331417a8cd301461ba466b40a38dfa1bec051410187ca33140d88c46813301841888b47013232f42a083e903f6177437f854b0702323466b82f50dd2334a04cc0af00c22ec41888b47198a17740808cc108b60c3c04c8beb18ce3332080c2f519a616e421f808b9082117203ac6fd0df62b8a030c08b0fde047c057831100c22d1c17a8bd50dd22f645e28075061a0c9c8528ba880eb1bf437d80751f9a2ef48908bd0811702bc1888061168e17a437f854b0702150437c86fb03f6022c5dc83e90bba0bd45ea85b90dd2183c5ec8bc517ba32348268bc10af634dc3f5408b815e01845a385e901162f545e286fd0df61ba45ec90f5086e2ef4051c6050a161b72045c2f50621018618882f5168e028c08f87ef031e10fc2338311168e028c3c690b5023e1fbc0c7843f05ea1e9408084fd00c2022c2358b470a9615042a3834f033e35a40688172869f3cd420a8b470622092c37d834b1b221b842dc86e90c16117400586731ab9067e3f5819f08ba16e460580d11b29067e6a880d117f1063e051811f0fde1e3485a8b470bd20c4437e86f9033e063c20d8ced0bba0fa40fd834f0b7235c20c7c18f0837018447a8d0c85e716ec22287ac831f1bf437c8ced05e6063c69642f385e610cc224846b1a690bce2ee837f06da151c3ff830f09ee0a3c597419f8146047c3f7878d216a2d1c2f483110496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d470940058aea120400c85ab0b4a0fac1f683e90612106c24e86711e4a3d147b7859d0bce16ec2f88eb31faa00dc6f5823f0cda3b6c14a80048837106c21986790ce646442c7441b9c6e081c33c841a8be316ec0218fd48aeb155c25982070be2039c2ba45f18966081c2c740e787da0fa407345ed8bda17c47ca86eb1e1117c637486ef1e2117b67878f9d0dda3e4a2dfc1af02d116e6018828a8b3b0fac1f48f251e8a10dc7b743e592060f9447d45858aae1544445446b887e3732184c3ed07d219dc337849c80331614235872703ce464432183ab1136006401380f7039a0574184446b8b0a11ac219858f8aaa219a1a7c3cf069d16162ab85848837106c0858bc68b0b155422d8897083619045e3872707523f622bdc5570ae6116c25982070aeb155444b44d187320d5c397446d8c824642235c5550aa6249a233c1bd1f79116e2ab85531109053e1d48f848057053c0154309a32246bc321859d08b6057c112402b90c60c24015841b8992081a162c165058900ae44980190056009c010841a88b70eac00c802701ee06bc0e6430992620c24431443387da0fa426480e781ce127a184c1e70611106607386f087ff057c0b443cd8e6a190c8cd434f8cce0ae2192c7350f650c7e8b586f686270eac0e643098ac6224a162c3e907de1acc27c42c185920d0c365831c844b0fa41f784f4825304a4202422382de1b04291414f83ce218a09dc14f0c3204ea103c3ed07d2469a0bac5670e52160a09dc13b029f00fc192413b87d60fa4265846c8257159428f406f8b863aea01fc31307d60fa409d803f08d6091c0378ed31b0e3c7423586750cf60d3c79484a70c3605d208dc5650b0501be09d8435007e01bc7b183e908d60fac2c2406f827600fc18983e908d6091c21a8ed9049e01bc126857b19621de408f85bf03423a02037ceed086a3bea01fc11b062600fc1268ecb027604ac037811b007e088c1f48f2f1f0e32c43bc811f058a19dc7c4412b82360c4c01f82471dc9046e340803f844604ec18983e9023600fc7938e4d1ef2170409586791ef617b430d84ad05420c240ba831f10023b741fa9003047e3aec760412b9f0200fe08d822302760fa421b8e451e5204ac1f4813b086e0c4c2f3811b1c8a088c79485b7029e3a8c103803f1da6090c776877d2072089201fc31307d20ffc3c39003208200fc112c1ab1cc5081e09d843707d20c4c08d8e4504463ca40a782751d45053e2f3823f1da60ffc3c4812b9cbe0c2420c8f2a82370084189812b044604ec1f48027029e1204263811902360a541e684371e5216dc20c86851e560894121823f1dda3a8c13a90f70ffa1d143ce8207068e0b02112cf2b0c3616dc2f382951da601bc11287870f1207841eb8e5f0c56195c380870f0e71106633c8f2e879b009c01083130256046c09d83cd0bda17d47bd82af1db90f36111802700420c4c095814f023604641e686791f010f361f48f271ef2170414a83cd09020064189813b1ef60c7c20c8433047e3b747e882250f0e076c1eb90971c1e388a219cf790b823b042ba845b01110c7e7bc861b02ea196476e8801047e0f5c2ba90f682eb17b4233414f829e10cc189812b07d20fac0ba831f09a1126671384ff1c11088e33e867f1f020fa409d84371e5d053e1f583e90446359209dc3eb07d23c54189858f1daa091c7a384411e7a08fc75385c90086006401381350276409c3e68ebb1c3209b424c413b87d60c4c1f48f150b1e3b541218ef5047e3a9c1238f470efe1d9c3be87f908823cf42e480431ea219e433f81a103563d2c7a48e7f1cca09d487b82e102760fcc0a7458f87d60c4c2c781b31de9163e2c7833f07d63a9c10f825307d60fa478a85c900863d4433a867b1e963d2414e8275042e3aea24cc0f709323d222c7c3eb07d23c54189824d1e8e110479e85e904923bd42d285af034206ac73f8e651d22200c3c484fd1cbe1bb47a88f4f0cf219fc36e8f4b1e921c3c14e90ec8b0b19ec6c3457b87d60fa48348eb28aeb3b0413a8f7889db09cc712446b88d63c7421b8f6088d710ec21a8f26869f3d9421a8f2a86270fa41f5834f1ade0c4c3408d8a869f0c4c2358681069d11ae1f483eb1b1511a62b4854e87cb105c47e434f87d60fa46bd43238336147a189c3eb07d20c4c6e78ddb086a378a189c3eb07d20c4c21e84431e290c4e1f583e91e3a10e479e40399236244c45484a9094e2d4a019c32307d60fb41f7803307ce15fc2ba84351a8635142a7403387d60fa4019834f07ca00e2019c3eb07d200cc2598312869f0fac1f683e907de0d3c6c385770a9d0c8e1f583ed07d20fbc19184b308d2361c2bc80330072153a234c3e90afe15d46928d231f79119e037829d0ea60b1222dc75121ed11562228aa4883f03fc0e9441d868e47e220dc56112450ff616783a1230d0fee1a68d52864f133419343e78afa15fc2ba8d5f1ac23ef21f2c5811aed0c4e1898d7886470f942c0832287cb0fa47928d091a0e0d3a1c0c3b507b10d3e2bc8fbc864f0fa41f580ad08dd0c960f7884a86470fa46918d25063f15dc7de43118b863a6217ac67d05190a7e1ff858f0c59023e02f808e844f018c01a8322811f00d404741238d66048a0d8c4f522ee13da0b9c5bd08b9040602183fc819f15fc59540cb8952129c61a40af8bd2033a04cc4ab1849) (ReplayFast.packedGroup 6 0x1724220817102fa43d43f887d92006040410584e105ba1aea0bec5e50bd2002c0308ccc82e300146be80310dfe1bf42ef8d9502e217842f485b303fa33320b8c0311946172402190f50fe21f6480181010d4e082a049c245012502ce8638d048127003433a80cf049e19ec6b68031193633145e28d6904ea41d2047c6fd0df601fe2fc86dc801b35e40db800c80b704cc07c400d801a340402d82211b661bac6d882f11af1016e68080310dfa0db437c86fb06f6363437787e31af236c436f8b150b2e0892006c1e517ba016c6c6800d03fa01fc6a2818f006232cc68080350dde36c42ec8d25088a174c6ce82910316322c02f831080b7003403f8d450c12016c1ba837b1af20b2c217833680ff001400681fd03ca34040188cb30dfe0dfc37e836d06f601fc6c685fd0b6617342e785cb1a9636c43668d9d05160b8c13a8ae080ff10540068d01006232cc0f28bdd006a1bf42a083750df60dec2a3843f0b7a01fc6458337011e1d3c8018f9f040e082a03fc00d06621f8a006c30d1a0200c465981e517ba00d41ba86fb06f6336c19a833302fa351486d8787200600346d88d79040e143c105890f0b7a363202dcd01006232cc0f28bdd006a0dd437d837b00b60c3403f809319b60ccc0cb80811a8a436c3c39003001a36c46bc890f040e2f3c6c640938462016a03fc37506f631ca02dcd0103ca2f7437f86fd0a82151c02d808300fe351464580931b66149c18a84ff169608d4366843f02e2173c6c640938dfa1bec56f405b80b636cc04980751a89024e02d8db319b6340437f86fb0bea024c3c680b3226a0a546458079187a0a8c7cb8da88127336c2fa805b1b6634040188cb303ca2f7401a86fd0df61f146bc80931b6200343bc811f016644d464580790a1e30f437382a30bfe36a2049c6f90df62c5486a822109c234941798d8c80b734040188cb303ca2f7401a8cdb00b608a404941e59af2079416282470dfa0dd437d837b066a0ccc2fc8cf885e300c437e836d0df20dec17842c583ca35e4018836d0dfa1be41bd82c505e317341f68bda858b08846d98d010dd636c20f2cd011af2081c0f24225a12a13bc1804207806232cc37c82dd05c60b846d8882718c907966c68d7903ca427c6a285e7006232cc2de820708c6349402184372252082a103cd8d1a021bbc6d841e58fc6363209dc5970db9039e269852909e5037e0e684f509ee01442ec8491081d034e00283c704c20b3c7dc87ed038639bc5eb802d19b22fca04cc37706d20c0204ac00501ae347a01fc00501be034a019c0050bae45ba015c005012a0022013c027005638842418e168057121c2448f1c804f3d8c71284851e5100860ae918680330d741ec4005800a00ac00c803f0066008401380050056079c20d403f8066001401580210b0a009e013852d02ca0892019c02703ca00cc002802b07d2462c41187af013204ec216857a80431b04073802100661b24479803f11c506fe6228fab2065039e01383eb0316148c2968021000a00ac07385511229039e01383eb0316148c2968005005600fc2a888ec807f001401581e500660e1c46185570972221c0f3885480730d348984027804200cc002802b037e079401388a9115e34cc2aa803f114222cc162853a804f00840f28033000a00ac013918b1eaa208441187db0f5e00e42ab85730132140425480e7110d02660198005005607948c588230f5e00842b9855509660bc41038866807300e442f4027804e217c0138039800a00ac2ab8038804f1b1c0194021800a00ac1f383e500420c9c29b85b8804306fc002856f10aa009c01081bf0232001425d809908ce07ca1f2c005037e12ec1f483ef07ca07cc31480050056106e2a8885a87cf130c002802b07d20fbc490862908b504ee002802b03ce161201cc1e7111d00ce4358033000a00ac1f483ef007218a42ab8898807300cc00285b9005500ce48d8929007e06dc0d281e5037e22d41d98005005612e4435857303ce1f843f388991f5a1d2c1c5903303a63aac46f80ff17fa23e2002c039000a00ca01cc13b0afe16aa019c6570066246a002c5a50b5e04ec29786dd0cae06fc00283eb00660f9c45489190d8e3d54489803909563d620dfc62d037e00ac29a813a837f155c31685710836076c0df81e51132155444b86f91f7a15ac4478d33058a21ea316c1db03c61614015462b87163aaa2d5c13b0a5e00142d543e58a620c9a0f2c1e50cae00ac25d81e507d20fbc1f286290cfd0f9601581e50b7218b20f2c4bb11f600fc31589070cb200ac29789030d8e0794453827710421f6c1f2850083cb196401581e50c59196625d86590cff155c440462b8c56106a32cc1e70c59195e29c813a8c5b12ec422462b897604ec29c803311f516ae2b385aa8837006401540e78966039c20d42239f5a3ea47d182232315026600280988c37159c38e45b99242161426280e687030e2c1c045ab8e461c741e586e28b3b0f2c391458f87863f422bac0e5051112ee0f8802b03d215542ab845b1d16225a25bc031193512b60188d5688670dfc2dc40cb8876111c6e540998132032c6aa84ad1851026600283eb1a7202646944005886600140f7802a88670014015813b006614e44254005800a10cc2a98850886700140f3845a8837106c48f84bb1225106e25b84b912190fb666483008613)) (q (ReplayFast.packedGroup 6 0x228a137d16b0de901ce5e98380801301cc0048365040207ec1aa8301035633da039c009078a09bc039886884df00240f683c1078a169c2d881fb0dbe0f6c41e883f04de20ba039c0ab00e50a76150829d1c7909be364838f06861ec41378e9e873b097c1c787b08613130c39f400980120c240f6859f0b621be435c84a7000236c41f0845a861300241b686f9040207ec1ab830102ca2732004c1ff040200241cf84ba80130f740048309119e0e742b1886e86130f74184800983fe007c1008383037a1384004430987be0e741ee84af09c207ec13c830889c3005c012812f01e50f761ee81ff040212ee1c181ed095912be00184af1f9512de74d82731c2912be1ee839d095e158c0558864895f02ac41443dd83fa07ec1ee825080e707f40fd8072895b005c00f8025037a03cc00444a790ca1a9441e4467815633da231c74b23f1117e0bd84c70c82460a22ec7431d4d116e30c8c2c88af169c00f84539fee148a219c365066510be317842f0e4614fc7ec83690c4510be1b28fd8883705f480e43f78daa0b121f7c0a5041e09421f6c6670e490fae359912c87d327e436489b482e70ae40b982b287cf006c00880f487cb05dc1a186cb076e20221cdc65d03a10cd6167918e86630b3c1a68304864f19342f5431584d21cea17bc15103990bce7d7903285e317347ee42e38daa1b3c03b42cb9f4a0e02019c2611fce0acc7e4803305110b162b4871c84af0e9438440a78ace1c841218722813b029c04e802c848b1acc57f8bba848717fc7ec861d011108a603e8ff8844f017422942258aca0a4a103c0510e82104c2ec870c83f3187c05e847e800b001469541f5800a211a0f2c0050ec906e60028ca8831b00140c641a9800a1b920d3c0050a85067e002875c831f00143c2417d800a1a3a0b9c00522dd05c6002863282c70014257413f800a058a080c0052389033e00291c8816700148ea40af800a470a051c0052309024e002907a81230014833408d800a40c2045c0050e150226002902a80ef00142d9402d800a00b203acff70b4211fa030c0611ca212a47a54061894e12ac723400d80ee42c2000c00d0c1a0004018825b036a0182034c04b08190186030800d000201a437e85410df6151c7cf845680d3431c030c00d0c1a0004018806104ad019e1a08be080c3000400681a106ea0dec19984570087150437d854700ea31d201ec6fd0df2151c35c86bb0bb213d201bc6bb212613d2006c00d006e00f2020c00519ee0e6a01ec0010c2e001437f86fd19ee26aa01bc00d000215041ba837b0a8e06840da81ab048e0ccc110852103f231546968c7b198a1da46ba400d8002069c018825a8003000400683e10b02421a000c1b3006e0104049800d0062010c033808900023acc64f8ca3175a325c22385b708ba1a1c3f78255208a01a40468c18800300c437d808b007a16f457d825500c21fc43f79003208a1f34000803517822ef422f90ff033e2f42030c0611a52179c8b3406182e6459c36280611a81022e6a68d7d179234c42e1843d044d022603380410dfe1be42ea8ebf0c9e19c40448d4d17923004698813f1b010226002808900621bf437d803d117e2bec57a91d504aa1784117916715ae1fc432a9003204e301a044c0310115019e01880671d7e19c4044808b9d662eb464b8be7027e329a044c27318022e7c7648bf480cf00c403380890116328c6be8ec91a69022e044803104ea327c64b84470b6e022a046c6ff0df6180c157866c811300c45d682751799010e049804280cf12b46a840438062431c12a404180620dfc1b682891d7e10ca01bc093006e06e400640378082003401886ff0df200dc7598d09008617243388d550bc6019c04487630be21fc424087d92006193c080820b0ba613845ba8d588113063c684406780623acc684804304da1f3480187f1031e1d8a01bc1b3001a01040338441006e02243388bd0811300c45d680430b761bfc37c85e30ec617c43f884810fb2400c0808089041609b432785d30d4e2f5201bc00d012601040338091088200c42a585410a8e00dc0518671194e1d8c0d487f3223a42d4304808d096e017c2178c688147003404980911d92110433884e3218e34e2048c03104a9019e0188c930b7a06cc5dc8447006a02bc76480b319710106049800d00620dfc2a5836d0df21bec145849d008234246498d111a2a07d42e1827501222be457d8af31182189c2438bf100ce09545dc8061006a34843e685e50d861652033c24300cd024668880cf1909019e8598cb900ce3082020c54b093a024c01881710082177c05181e5040e3acc6ac817d0122139a103c00503ca00c437f86fd090611040be890b0d0e32ac2d985ff0dd232ba0f2c00500620dfc1b6828b0dfe1bf464f8d4d04ea120c57988c5086a1a1c48e85b2814700142a5849d00620dfc1b6828b0dfe1bf42f085b30146327c6a6827509062312051c1fd0bca17a40518cc10906242a020c09302e2152c24e803106fe0db414581e5008217942f480a3040e120c5798275195e018464742079aba018466040a38882139c64280a31ab9079600680930373033c6b24041808211040c7cc85088a06e45e040418b8200c40be8eb3090600c437c860f1faa1fc402087d918860fdc17b84e10d7505f62e0804304ea47ba0b8c0310df235446518d7d0086) (ReplayFast.packedGroup 6 0x1d7a397c1e312bd1c8e393814e8e3b1cc4755471589921c2e05581368e0315a41b2836b0e46473c25346218ad2134c37c87071fb21abc1b2836b094e188439146f78bb2102a2efc5370bbd1bd604687068dd70af406790c68dcf0e2c0bb839a8dcb13643c046e38c3e3f62217c65f085d1b360528549013600b227cc26504c637fa17bc3ab06260bdc0ad802c82f30eac27c81790d9a0c4a361c18901da066c18940ed81b603b401642438e2e090a2e5c5cd0b96152a04ec4c3013913e602a83d52302152a0b5c4d30d861acc5dd816b0de23afc27c46cd8e82152a362c727232246bc317808d07ef198c1fb46c389a61acc0b5852b09ed1a3e36c83ec840f199c626409f8756081c1898055013e104c2ea854a8cff46542558bb68cbb11e403b465b8e661eca32ccda71ff115ee2b2857a8caf04fc016840909e918d602887e88c67428c7fc85970022103a316c40f01cd183e39690a31e1a183a314c6050615189e206840b002244ba307c6630c3517d62cc847e8be3103420580111b2d17ae3da8c368bd30dcc1b580288bcf1b1c4929132889f0b3c1a6844e8bcb3e8404645e3871a47e22f0c6d90a45177e05681ba8baf11ec09f45018a021f7461145c98ad63e422e0c39920d516ee302800c8b73084430b825a8b6f09841b382d505163f24027802c8b670f1c11582b504020ddc19f884c8b630f1c86545018d8e14020e4c76d03910276200853702be18a42ca912509ae135405980db013a16be30884768b5718d403b45a79b1e2a8a098c131008a07ac84140338ba6187c03b4009801200ca2a1c0090a85129e00484a689c30024270441b8012106a04ec00901390b8e00482e2848700241214029801200a2069c00901a500fe004803e812b002404a45a580123022002c009000906e600481b8831b00240c641a9801206a20d3c009034d05f6004817c8a4f00242934171801205c20b1c00902c5167e00487d2827f002409f410180120402067c009019d02ce00480b2815f002405740a38012028a14cc0090fc90236004808c8117002404540898012022203bc00900ed00b6004802c80d701ac14c458b8b161c222cac3090a8a2e922c6c5651fc912ee1d286bc890f121c05a84ba8a67132c29985828b0b3ea47d681d122fe09da2bdc4d30a52148225ec21109790cb6345861d0d19012612c804904a50ca619683290705085e0378275042d15d60de856909a63ae4216454b87561c322a3c5cd0b961c1a2a1c1c1014639ba019c3c704c20acc11b86f9075200cc05181c117dd00ce1d486f9078e09847379013006515062b485408a1f0e1c287445f8e66117a1f5c52d07d50d0e1db834288ab110422a4541831631ba217c727085d0896294822487db0f3c1f64123874a048a249c5cd2129063e1b8818e83f3124c0fc453b8c72196a293c6f9118d143e1a087b88433058410c44ef836e38ca273c3871881138e1ac88aa831f0dfc0c744e18ad2408c18a82e2894f15a4171872088af12e42b9431f85ae1a7214ec573204a308a0ffc58d0f6907ee1d580a78e4e226a01ec261190d00a639480a6804b0ea43268748803f03a44644017853a396c14d8eea801300240fd801f1afe0a341d483a7007a129c22b80e9002d007e00486430c8a009432181fb03fe138400f803c804b213c2af8864803f07ec0ff84e10ac6155c18f4017802e007c01480250ac2155c49144e1874e15d2100c20123f112ee01d903d208112be1d48ada895b1c9c321919088cf06b466743db8ce60ada18fc4a7125d07f62b381fc84df159c8d142018f6a3eb47d48354807b22542aa803d112107f6396817a807b07bc4144009807a079c100835304de002418f803d07b608042d3900103fa119a1a1c17715b107f61c58029003e066419f81fd03f606dc0d981ef04aa183425688a3115a1b2c1a144ad8aae24b447b86cb02ee3a1a233c86d10fa22341ac82c110f109be1ed826f04010d565db8ba7232909be2d3859f03fa007c2d881fb06a60d640d181b7035a1af426984f523f6169c2d88f9104de148a004c03d001221fc0f7855712090c7e0ef803d84020d6425683db04020c7c41e859f002e16c40128353034606dc0d681db107e1ae435e803d105a0eac16081cd10ba0d5407b431f8012210c1ed869f04020cfc0fe81fb10520d4c0d9883f04aa183418f862a87b70f6c23381df03c62182233c3db08b7077c1eec1db01f90f6e1ee8201067e07f40fd835306b206dc0d681b304aa116c25783db235e0eac33d870c87b7119c1ed84e110f2227c47788e1073605dc25d855111d51386270887d0aae23da270c4e110da155c45844e185821384448888d0aa23ecc44444e18aba12ec2ab892a897713dc2698557125912be0f581ef107a20fc41688290582157442e856d10b1116e22d81eb094f07bc22b445b88b6079c430855510c9119e1d983af1145116e22d892f0aae225222dc5630aaa224222bc8290ac621921efc5650a52160a1eec2010012210c0ef88a506a60d640db81ad03ce23c4472887f058215744808fb311fd0f6e1c3838911750d562d385b1085a134c2008eb908ae09be2b486de840308046168cf708ce06841aa826f040a20d2137c1a1036a18340fe883f105e0ebc1a283891da239ec18b826e86ab119c004884284df09bc1ec43438dea204c3a58eab23f2))) (q (q (ReplayFast.packedGroup 6 0xada04cc28101311c26393842f0e12106e2cb866308351a1651982bf143d175e21786670bae18ec2a3868490e70d2c55147ed885e1c9c2eb863b1fb11c361458be90e19150e37d83cf0fda09841d0834f22ea043c2a180a321d20792431c26710c5211e11583ab02820adc1a48269108d21be1bb8369060921b62b0893c90d7157c4a5472f922e1cba434d1d30c41219e1c4838712d12196109825a8ccb408c5fb82b6869319941a44863878e41aa430c10f022200b242fc22b2236050211bc031046d217639387ca801300240928768843718fc10d485b951a40cc50a4781815e1e0242cd1e5126d1f3e4a680cd12f91b9e1db86e68aeb1bec2ba40df8a8a037a3d2c63f0f490be639387ce85df0be41774595878e1652361c3a1231100861ac80208b83060436143c1878217023e6c3870f991da61d4876890ab03ac045485184c205021cdc3b30735034e1d080d2909f0ea4321870c909b1c9c2178709874a02bc384484b8aae154c519484783720234338854a908b028c7e0447d88fa366a029c21d00a6013c1894047808a011a35fcceb0f9a1afa11bc261046d210e49b81bf128520f64c98965020a27a2075c83d01d521064fd855b13dd20fe17f8f7c907b07a407e483593c215744a1482f8da63142416c65f00ed1ff63fe852286b7185c03b4237846e0d6c0158382905308e4400435b85ae08e41ad45e183161782234c6fb08d1209e26984f4903b108c2fc852290270ddc0a38092901315a446e480789b20322401c59b1f9d200636d83388ffb136436f47fb81323f023fcc60507c5182e119860a8c6f18dc386862301191fce3698076863f136418f47f185e2148a3f7d0c71c560ce2042c23101090c7e369831e8fd719d412c47e5806e13da188c03506211f8e8ab851c8fbb3f8440885228fb31a2c196866c8fa730fc31c47cf885e0b8c03b866305891f361c9839114d11f2e2b4919e8f8b099446a45c5874217123e0c2e305890206269851d0102430a371d1d7016238aa270c34514b506a60d484e08a4f1b8c29340eb81d603f23dec9570972256a347c5690d1d1ee62aa855714d11eb62ab87ab8aa2298a314c7ff051906160c2856b166618a428f47a58c2e1a1a3c2c78513dd1e7602590c08f0b15744a6471786ca44422e3c1c11179109e26c863881e3109c06e802c81d706f41d380f10df615a438b84d301d60ffc296842d02be153c19181cd01b21d5c862851f089207e42e3450986b21422395c983206626fa38bc0f1095a1e3a325c3b31579171e30c868d0e2e1a1a0cbc679206906460cb8191005916fe78781b71f1905ae1068fa681e305ac078833d8aa6277a0b5c33d0b8e05ac2df80f103b6154c4cd89d512b230dc1c38351068e1ed45ce84ab17d9171e0788d5a8b7f03c42a989bc894726440df89e6880727042ad89c686470c8c216433d81e233fa191d1770fed05a6167833c81e31e141918fc50c9a042c0b480f1074e100c86391bb0d02171c58e4403864616fc7e2864d01e2109421184c30942129423d847908060a6401681811e7d0c8e7e2864d02d203c432583d5237e128c29f83228c9719340b480f109861cac2508545064706bc19146398c9618e403b478582d215c40d783ff10661e12213c42700591e3e2aa855113d91e264e98f5512ad1e1639c86bb0f07417c7c6477f8cda1a12177c03105dd11ae6f2845508d63c4a3bec0750a9d1de620384f2884f024c88f4047808e0c4a11ac427046a182a34ec4d90d391d9e1308fc10ede23a43b34039831600e23b7c359041a026c8d44067870e019a3b6c7e70e962af23abc1890ead1da63218fc885ef031417b476781b200b22d4c47f0b52168436f47658c86152a3b1c26105111d762a88553158d1d6629888728eaf06040164021874e00822ebc17d02111656115835318a10af611b82bc86131ef418485951b4e175a324c5510aa62dea31bc6490c6e01da3a9cbd30c551d461f3907c8e8b185c36691da8e771bf4809472f95363114543472b8c8a03c48c145eb8afa37ca2dbc5810afa3cba1eec6450f790f363288b9c878b155c54c435b82e216da193d033020a1954258408b864e27c4045872e864f022c1ee895e839f058c15c408b81160c9c1ad84ad01160d6c8b18ea101160c9c1ad872b039d0d6e4f9835b13e207ac3a2435b8aaa27ca0e7c3c506b5022e045873b0116073c4f983270e4e11b42a989d8839f022c2aa873a8117022c4e18977064e073c15f898d04de07ca045c3cd064e022c07e89f0879b1d144f943978d3e13da193c9f5064e26340df89e2864f27d41cb832713420f344bb838f0bd607a44e1874d13660d04100821f0d92143a3a6c22b068e08021e6c32713420f344e18c3712121ed46d589b2864f0c9c4bb85eb07561cc44e183890e9e1d0c4d943278bd6098419391630fbe356c4f8439793ea27cc3a689770ea226841cb85eb03d2270c1a38749040208ac4d947518bd607a44e1874913661d3e167834b10991d364f989f50bd600f42af89d88e930e343a1ce6b1f4a3aaa2f5c3bf0e86270c3a489a10bd63eb47d483550e2208ac36489b28e931d144f98947074a15844ec889b0e66155c4f847458ac6251a3a1c9470ac627cc3a18735128e26841c883c3182226cc1cf8c0c8e87251c2b189f30e7f0e7c398473b83d627c2398c73506ae) (ReplayFast.packedGroup 6 0x31e0f681df018e052c0f38a2709922b945788347070e2aac0a68b0d110230dc3728073173a2bb43da818b0d8219447d68bb70aba03fc583852d160a148c0df86eb15b9053624a884c82972bc40848b02818f07b406388a9018e2cc40a5814d099212545a281e7149a072462b8c628393031c0a5814d099212543e382ed161d053659881091671031e0f681df029a052c0f380c71586299c5a481c9099212545b9839d163221fc36484c90c82125412182710015090e1db86c90e22208c3bb8b3f176e0d9407f8afd06920f8a0e4c0c702932d7c0f3856114cd031e0a581e7029a097c2648495054a20bc62b84c90c8212543aa838f018e072455d82c90d921ec43888271103e002c3d182e90dc20d840a4852d09a60e5a0e4c3810f6a3ea47d6807306aa0e6c3608aad045e08b40b7852d019e114a063c0ab099212543aa8b5715a622345cc880f0a5a134c3da82431f5a074c07f8349026e031c0e4814909ee1aa4046816306290a960a5814d04be132415284958c821c9c21780a70dea0d94331871f0bf21a0a152c2bf054a053458b888115650a964538b2884bf22640848ac911020b0444482f9170505360ef825f02960a9458c82ed054a05342b08b5e886736bc07d813f10ed0eee08791c6854b0eec12f814d02960e3c1a38433099219040be8cad06a60a94559838107361ed40b7858503aa08c4392443387760d1c12f81e70ec2222a1ddc25f029605f4594888905db1904152c4c901560d4c115854923b6094439286170022087212fc14b02fa229c1dd825f057e2b0c1a98b65020a195481983bd0eea1b04363879316de236c15242d586ce10ca0eac2d502aa45ca0a6c1df0296079c533817d153e0ed450888b503ce0afc533414b83da079c0a58c57029a2cc45968a4d03aa2c3c1768b450d9201cc45442ed8e1e1c9c3e5849506862d020eac2bf166105360ef838f0296315c0f381d5113e2da45b98ac314ce2d24353814d05921b241768af70f41227e0ea814b03ce20bc45e88af110222462ae8b50905f29645088881153d0756452814b03ce075445e882f10ba2282417c55d16a20b045c841d58e1e315c50881d51475052e4488b3103be0e2455b889f168a1f1c587814b16820f1c05583530456476c2d9882f0c2e058a0a5c3b30d8e052c7aa816f01fe224a44fc5d7057e2c3a448c1df114a079c456889f11660d1c45d8891117b15745654891870222443bc87b4917722cc6568a11116b28ec1a3838f06a607fa459ca9f115f15745ca48ad8bae2282453c2bf16e522960f382bf113d1c868c184a505321c82451c897079a227e5b4855d14cd225e44b8a7e91332d240848b4e91172264591488996e604245c442e9871e1e8c174836290bf29fc54484b514e505f6393842f083605f23bcc3bf0ef11d8611587608ef33eb47d48bb7177e03fc0b791b3119a217a3b0c8d7040228442b08ac88e4b025420446e595ca34cc58446d5837e2d92367c4c50a6e1d82357c16f068e0e6a335c2bf1475102625284a1081211ec01646698d561b92121c6af0ef106a61e7856904861c943358669000a02bc32386e50351090e1d586cf0daa090c0d483150c8e001242fc3c710bd014e1d5919300a5211615d826310891f1e5a281bf16791d3625f82650d560102179c2f311151c363d1836304ba1c32253c38714b228ec54f82c90d92462c3d88821052e22221e6c1090ac2079c44f81e71476053c0f38727153e06fc544417386de0ddc169817282131d34253810915da079c46b88a5068a1f1c58683cd00311f1e42e88a28213129c3a688ad021112565a2883b156d04262b088a7115604241c481e70f8e3172231c27708c62092084c8b3074a079c54f885d0e4e199c08488b1152e2a242fc86070d160adc25984cd01fe29cc24a88ae9167079c52648ad8ac222b2458c42f01120422456c8ad03ce2964440889e915b22b40f388af953e20ec50848ad85ba315c0eac1e714b22a7c164885d0e4e10bc0848a9703aa03fc1a7834906d202223a6c4a70ac2079c3a68a4d02461564548489d869a0b3c0c5820483ff07fc1ec474d913a077c0f38a1111ae1d3244ec5d71139129e25388989157079c52c489d83ce2a7a253c4a7057e2c3444e81bf160922a60ef8ab6914f079c44fc1df1421129e44c889f057e2bb40f38a27094e22960ef8aaa894f129c57283f711470d0c58444a785822c2442682f9885e1c9c43482f9094e0b8c3548d02913f10bc393841b02fa079c44f82bf11432c942ae8a3a913f289c426c55d160d05f621787270dea023431d817d02010fde39383f7109922760ef82bf155522660f385611475225e2ae8b7c912b40cc5bc476f857e2c8a361c1e714cd054e1ac876f02a61b0a1f7c34105d50446115854910a20d4c088810f07de00b2386c3a90e191dbe130876e908b054c0b0802c8edf1dbc42248698a5a134c434489386a62ff23fdc20d06b21fea149c52d052522462ae8b24911f054c016488d868a1b9a445d1f907b20ec4559417d82fa40da014c3a5005122263d48cba80330ecc36483451eaa462c07f8821104a0adc3d4874b043e006418d41c782fa071a43cc8792145221e67790210d1922160808fd89103316c61b45d78e4e175a43fc3910f6121f60be87248ea71b243a9487b881e004c008807490f308a43008281a18e)) (q (ReplayFast.packedGroup 6 0x7941178193031e13743c040e38a7e038c1ee41a7887a3d1a050c0a110c902461a483a305d20acc15c866101221ad40d344a79d0213fc79e437787320d2425380b305d20acc15c866101221ad410a8be485d30ddc174818e894f0e6433a8e93056e0ddc13485fd1a9601da233c3a50c822bf435886ab02c60c54343861300090ede1db89e688331ff428f43dd826e012c24f43cd84ce447a138c0e907b901062a9804081d715844354041808207b4075804109a207a42ab8270878b252c2ad8944876f12e44e8427190862532075c04108b607b44ac81e91d16114a063c55b12b901062a980eb0116031c1c08b5d008215545c24041857e010458041c994f206fc54140eb8aa607241c080c701d6344c1f58a7a81d703ac1f581e7043715544ee41c9818e07241f58b6083932d6c063c0c7076e0e0404581c903ce0e5a0e4c08b0422079c1d280a70391031e1e283b70702116c2b88419018e1ce410d825d03ce04743c7852d0aaa395411ac10513cd086e1d08855099219147b882351d59031e1c083b7078a10642b48d1b079a09741d088550c8a3dc407487c5018e086c04984c905c606243ac90c504e109762aa855704b90f3620c83cd03ce1e3a20cc3f7042203ac0e4c5570aa22a540df8a8481d7079c075855103910f161db838108b615c41e284670e722dac29684a708321ee2253c11d1caa15540828b6688cf08442a88b63037e2db21e2c3f7078a1ee41e6c5750de10f161fb8b6a877b0dc41b28f7110a90ede22d83b7070109c61388854876f0edc0458ac1057e097c55443b7878a0ef41db83cd08a715542ab8a12879b079c2c38cbe878b0edc1ca43bd876e155456243b7876e19045dd83b903ce03ac65f43b98aae154450643b78c822eec1cec551157d0e5e2aa83c4872b15542a88acc872329840df8a6a87030d841c0855714590e060f3897f06c3155422d838107220d841ca884b04220e3a1cac5510aa6079c0458343131608440918b1287232ad42a98551155e0844558438187020d861b0855714790e061c083eb071f155c2a88a3687030fac0f3855113150d860f3899086670e9444d42f38b462f7a16dc69b05b50bb620b8f3c8093094c0248c9c80b30c1c02c84eb1acd0bae39387b285d3085468b42a594c212e452e428f8d9626e2138c0e90c8a35ac00f4211874a0842131c2bf1441097e106801e84bb0afc51442358d1a09942fb866c84231acc57e41c9857e25d20a4c6a50de620343e88502825302cc25284a1080e197200ac01500220662090ce3b1bc5042e02a840e81c306b40db8c7908cd031e070873c8013031c321800901d2232c0638009003e190c26480e907523dc4131825d1f8a080c34f8fc91d16042c0f380ab026e077c07f8831024201e40848c5702522cc4533887f169104a6387827107020e2c3da87b71f5a1e8c5db8ab705d62aea084c37106ee0d4c199400983da031c00480418c8605ac05583590e9a04a2004c0c703ce190c0858041095e080c0048c5703be05245988a6716922b0c364839107720b2408482768293079c0e481490216031c427869f030d072652c8561169d061e1c386c905d6206c8c54149949a158459c41098e1a207a020c18703be04cc0a480c7030e038406a80410c86042c1d481090eee208c174825f109e0bcc8ca86c1155a19443ab90c50a5a1a1c29f85230bf602341328636830f077c0a480c70c860ea4147826304ca0a3410782110082042c084877710460ba412f80770c260bcc8ca86c1155a19443ab823509a604fc4094041818e01040c3810b03be0524084877710460ba446c81c88213042c5db82ed0211061e0c382a483930d4c19c81d503910bce085827710461ddc1768b65077a2c62176c3cd112a2c8a020c0c70c860ea414780c701560d4c2dc82650082097c174404180ee010465042e983ce228a152c17f014509c62538a4c84bf1aa442741c98462028a0a4c1491585042e063810b03da1c8c5b9410b83be042c06383a9039203a43268fc9014e2b4c5ab8b8f1652079c1a28a9f07160bca0e4c1c904be15845c4425f8e46031a0e4c0c703ce1c8c54f410b83be042c1c580c707520724074864d014e3f245698b29171e0bcc1a388cb0f8d072608581c50392097c1e983cc84bf002406341c9971205f444b414987a60f34564410b8292031c08581e7110505261e981e714fe2a7c2eb83cc82132d940828b18818f052408480c70c82079c5138bbb109905260ef80c7021219045dd8e8b039205242ae8b68829307241ca8149018e042412f82a504e21d0c55d4271869a062c13882bf15650a960a480c7021219045dd82a50aba1d4c5a842a58292031c084864117760d340c582710aba2c940df8b8a84e30e9457e86ab0d6219040b18829062a001212fc14903920e5406381090c822eec45e825f155a09dc412874b1d56224212fc149018e04243208bbb0aba0afc3a78b248393042474586c30292031c1d2810915fa1aac35881c91156079c15f8a111476090e0b180188393052406381e714220afc3a78a3a8293031c1d28109014e19045dd8b9503ce157454f410982922c0c0f6810915e105260f681df0291052e4588607056d05260a58148829b1b545b9414b83ce042453f8ac9029622641a28c610212031c44483f706862e0a0a5c0c702121c24444874f0edd) (q (ReplayFast.packedGroup 6 0x5b401580cf04c5064e00281931431098e26484950aae155417482bf1479033e002816d099200ac24a86bf08b6199c15b80cf05da155c13142ed815a100429b8377084211ba131c667056e0014863826304020e5c29685690d5e3e42131c2630aaa2a2c1a38a7505da105c25c81b71de5098e00282018aaa293a067c4c9092a114a015c557062a08040b6838f06c2098c1c085551a6628f4067802a871f0d84131838f1461098e1318360871f0e041968a3486c328ac15f8a3e84c706fc13143158402155c22d89fd053b0afc4ff42018aae05b42648201015a3012100c16d000a0e3c264829d062a287453b8a4314e20e242968200862b0e3c18a8387072a14b41b0857309722a34100cc37068e08021caca9b150e0cb625c8350862b001450c8a511496291c1c484b90e8615cc520818b06590a7600284fd10f20a7453b8d3314850a76002829d06ae0c5417643579a662a3218ac4b90ae60c540d28892853b294452384b9053908063da835704010c563f3874b00ce0c5450d42ed89720bb21c7c557027f116c505845b142a001450080a106a234cc25c8a0f140e14b409f4377815a1314200846f0df6134c2b487c3027e10940aa823b838608ea09fc0ad080213143e1846f084a04fa1b7c55704bb154c504416d8f5a097431b855702da29ea18ac3890839064e15f838082db0ecc0b6855115260c547d681931f5a3e8c0b78fa90c8213241d9814b152a34cc389871106aa2a3c32886c104463cfc34390c7089a12720c9c193146d0d861d9876c865b0e243f3874b11260c967558a4086131b0410f850e85d739ac529414b869e0da40a5425d8f5a0bac12e86370aae0ecc3b683b30ae615445498a85097229bc55e85310f6a2a3c7d682c12066295c2eb838e85d71eb42ab82eb04ba18dc1d98551152a0c2418ac7b515790c267d68fa9176e46542558a8485d709743d685730fce1d2c325863684bb155c0b6c0050aa229220a1c16d0382050a11dc54f08f6195a108c537061107d63e789de83a32534738893882830d4c8d2402b94ca28e415f8a24802b00546d78ff101f500660c78622800b001422d802b0282116c00c802b08a50066015800508b605042a98557003200ac22d8211141105060f381e919c100ae0a0802b000a0d842aa81d103ce25ec15f89c683a30504015800506c209743dc414183d207b407e402b85ba00640e881e70056048c0028361008213f42ab8141057e17da0e8c01900560b74002804106c2074415f8343024626a20e8c01905ba00140208343024625aa015c3250033006401581e7152500ae00283610056006420182bf0aaa25ea015c01907a6193454940198aae00141b080190056079c2a887ad057e288a0c9d033150900ae00c800506c2154434d82bf138100660f48e8b14f5001600c800508b600ac0c981e70aae27f41c4845303ce048c501874305d628520c9c193003206a622d855512c500ae00c845b005607b40f380918aae2812015c55708b6006449981e912a9006604880ed000a02440f38557005606a400c81d10aaa296c1a18a9883a30e240f3852d039a05bc1cd855509c100ae048800507d600aa00cc0050122079c2ab81a90032155451440198f662eec09182eb0ce2286c00c8a2a839b02ac8eb41a9800a02440f381ed01da155c0a083eb0f7100ae07680ab06b21be41d287b317760bac11d86710cf618ec370836f077600aa0a0ca5306862992076c359059e08ac2a48ad517f600b40878267028102460c9800502ca07340b3809103ea022a048c005039a1bc40b281e906b2064c2b8852d09a610b43fb80ed0352014435a86ad01ee42246cf816f04ce0d24048834f0c3201dc1d68739065a074425982df9f5a1f842b941cd88b615c40f98193039a022c16f85550aae2a843a783f914b5073622d857103e6227400284d30a5a0d640c9816507320f0c3af82df0aaa155c68984f71542296c36486ad1eaa03fc1bb41a98de20d640b2852d09a603b40dd80b11b3d059e1d1835902ce00c482a4193800a0f7437886b302ca0d64330823b10de0dbc16982111636073a002c45b039a0e5418a83d3039a140c0ae845b0ae20c4c0f381a9000a1d720b3c35907460b3c2a4819315aa059c01641a98a06227418a81cd08b615443ae8aa7157206a41c48743159d0c560e6850308b607a41ce41cd8a06079c28186a7011605741d1845b0ae207a40e686d50f1e00161d180a70c82226c57e84670d5619e4246856f062a349c00284df202a0d2236ac5530aa22dfc1a18b4d0fda1d3c5c046c38626052c5e5907c8d4f1a6c35385510f1e22741c4885d13621d0c4f746a78a0607a42a889c08d3715444ba464d83d22daa076cd1b02ba0e8c3ea81cd01b603b43ab864c8cc30d6410a91ac8cab0c4c2e080ed0c9b026c0dd463788b60ee2281c5570a0517de1a18a1a8a07140c2a88a228a07116c1dc85570bee0e2454985510a062a543a1874f14ad140e42e87090a0517de549873f0f59052e3338727029639ca2c3c5311835140e547834314ad137607f870a86af431c11142df87320d5c488407180e20b7a1eec3a508b61cc480b42e98aaa155c514422f82ee0e6a0fac555068626da0f2c0791741064e0e1886282d321b44de40d7847205a2050c267021e11ec06b80c48057096412d822d0056028412c802d03ea) (ReplayFast.packedGroup 6 0x15c46ad8e8b03e6356c74580050056052c42a8551133e27bc69989c0812302444ef400590660012100c0ff0bdd052e0a58723005507261ff802a8297155401580250aa603f43c783ff13b9036e11a8990815b126c88f404186ce3762012c55703ce07b401280410aa2154c53182ed14bd0106012802b008213340568a9304e2344a056c6430e4e304a020c02503be00ac02082610a860d3c07f81250ed2036c1d981d31f5a1ed41004041804a077c01585550e46114c53a8a8b147a40cc25c82de804b07b40ef802b008229845358a05037e28bc130855314be00943dc404183be00ac12f80ad0aa615540a5804105d20984111414b853a0dba020c3b3015a077c0e4823b0082052a056c25f099a02b40ef802b070e0d1c2a9825d076632dc07f813701d22a0c1318d3305b5097612e829d84e20ee212fc1df00560a7412f8261054a154c2aa822305d3098401284af041a2912152c2610766155455e87bb0f5e0a942a982db1506009455042db87662af43da8261110230e441c83bd14a90a961ab85731a6612e453b425f8056077c14e83b303923eb40e980ff0aa6098c074871483930ecc01587b5157a052c1c0855304be072211dcfad1f5208ec397885a853b00040158a071416285425c857306a21f847d48c451cd627fc5018a0101a70d34069423b947e44cc51c4223949e2a041d08f708297077c500814b14a1086e11d865683f714ac1bb41d58a7e149a0d4c38707dd059e0ae8166808313f402041938b42106a0a2c381161d05060a282da81ef10c4371407d8dfa162a015c02b03d201f407e40df8aba252a06dc5551425033e06782791c21033e2768ec280fb07b4015c55300fa00ac06789bc814f174c35c408d9e7609fc767402b8aa6033c015807d12e100ae2a9807d01b6029c1c4807d005606f400280df0766033c0a0815f0a5a1fdc269842d06261aa402880f7064602f405d846913360d1c55e87b513be2e7411186510846023408086228283033c03e8d5a814f154c053807d01b7033c10d40a7805601f40f38d3f01b600ac0f3807d02be0eac053845b0d85037e03e845b019e256206dc07d16fe154c06d80a700fa1924015807d01be00ac03e81e71a7d037e1d5855106861fb45a640db88b601f43ae40a780fa0014067808b067a154c048cd33133501f6067807d012200ac0fd8555138d024622d807d019e00ac4e480910aa2270404e89bb0ae612e44df409192aa1f847d68fa9177e09dc735816f0d8226a40a0872a80fb0244067802b00fa25f42aa81fb12f501f6048845b019e253c002896910ce00ac053815f037a15544bd86f907560c4c06d8d330e8630dc1a3808b12d61ed45ce87c30a5a134c2e0822302fe3eb4328897301be195c03e87c90dd640cc4b340a78122033c34d40918352029c04880cf0056064c2aa85730966125404e83b68353029c06781a90055064e2aa8192835307ec3c74193876600143f3874b157a07ec4d240a78aaa02441c480cf0056116c00281d502be064c29687c3014e06a43da91f9057e0cfc0af87c30a5a15cc14e83b7202a195214ec33b0ae612e41db8985108e17420d4c15f0f8614b405381a907660e2411190c70e860a744d783530b090a761758572835327a422b89d2814f0ecc1c487e10fce1c747d68fa90e963e8c8fc82bf014e05bc19f82230376431c3f783551301064e00280cf0122022c01581d5035200140c9829d054a1ddc4118c22854b0ecc0e985730952140214ec573097202744e9419383261f820eac091019e07542a889e083ab075414e87b483ab0ecc00281d4853b00142a889ef133e0bac1a841d5814e154461b899e83271f9c3a58192835327a4699899c83273ea41d98c23014f2af44d34091819e06a4002845b00560eac05380cf12a625942a8895d013a024209fc365182d033e0f3802b8aae00ac22d9016805704fc067813f000a00ac0ea8a6b0f72132424a819283ab116c09f8a05005603fc5db8777104629846228a2f054a1ee417487aa832713243208727085e029c74b836523820494390413f8aae04fa0bfc17f03a904fe09f802b032603fc1d981d31f5a1ed42a98005157a29120c9c13f08b6097209fc45b202e00ac07f8005027e0ecc0e98fad0f6a0a7418a8abd03250c563da84c90cce0c54100cabd04010a7607f83b303a63eb43da829d064a28ac50b81bf14410c9615f8a3f186e0e0214ec0ff0766074c7d687b5000a0a7455e8a18853b0ecc0e98fad0f6a001455e83b303a63eb43da83890eee208c5288325232a19442d9413f88b627f409f829d0992116c333831508a504fe22d89fd053a04fc31b43158c821c9c344402b88b615c401581f282db03344b540918f7a0d42015c557012200ac0b680cf05db132424a87b88123155c048802b019f154c52f40918aae116c01580cf01220e4451740cf8aae033a175cfad1f5219fa067c0cf02da00ac53582a505d2155453442e9899202b429b84010b5e19042f286ce854b0a942b987e11f521de417540cf88b60244015c557019e00ac2a9868484c70724519414b870206fc52340cf8056033c0a58d12819f098c0b6802b099a02b409b8537019e155c2a9838715061d0c699834714aa29f45ce83c709a619448e38432819f155c06742638aae00ac067855314da29e41968a82819f00142a98a448057))))) (q (q (q (ReplayFast.packedGroup 6 0x299c044c0050012022204bc07303be0532044c56316e101ce002807303de002404b4073829607bc03981df000a0024044814502b6158c138415b800a1d541a38389153a284452c86a507ca0b2464a87a6828b0a740028009028a158c15f8b26828b00143354089800a2adc526888d165a0afc14e814480e707bc0ef8005001202240398d33153d01ce00280730ac62e6a039c005068e1b1c039414b800a056c0a5805f02be07bc54e8b0b173605e40ef8ad082f30d1c1c38005171a00141d9880f0eb61ed45938fad04c208041a7415f82b6158c00281ef144e077c0028a1102be13243bd415f8c961ed43bd8fad01d213742f7415b800a017c0ad81ef1685056e2b1800503de29320a5c05f03de02240028d33012f2a5c2b18b9680e7158c0398ad0811300145a185631499017e00281ef0011011e023883e806f07ac01b40478d3e1f5c17f8f7e806f076c023803706a6025a01bc149011600f40ed80370f96098c0e44037808e068c0d6805f0292022c04487390ad200dc0a541518ad20f3c1f682b504d20b8a01bc7f709a600dc861414b8112061a090c005139d042624b8e7681131c9c0ed8089012f072400289a312c226d444089f881130d4c023407d824201f47b084431e4d01f62238d8280a7001435d86a31f19011e12e805f1e0e052404580470e7215a402f803d00fa014c35d84d3006e0fb411b4053800a014a03ec00502be01f2029c7f700a501f635d80538d463c0a023c00500be05240458097235e46442e9805318ae062c236807d0376011c058832305b501f600280972322014c31781490116315c0c591af0ba60eac02f81db0396057c8e086bd01121a542ca8f3f06720cdc1188371023a0bda029c097235e46442e9805f0292022c02981a103560c4c03e82db1d7e10b203ec0b100a7025c8d7919100be0524045807d00a6062c0cd83131d7e04242168c0305c1014e8c8862f235e00f402983ab0292022c0dd815f23820224291809fa18e094203ec097232218bc23683ab00be0524045822f0cfa18440dc809f08de01f40dd814b062501f60a4808b012e4644117861102020eac31780890cde0b143ac803d037a056c0a8802d046e099c03e83c705c1052e28c814a821315a4362814a812f0a942e5805f0292022c393867b0cea152c0bc8047034208e412382db085a0c8c04b85230bf20f8c14c810922910b6e8e086bd0d220b6a11cc61108b21194291842d07c61b4c35e4179854a19ec2a585cb0756017c0a4808b05be08e40bc83d5194a06ec02885c1081d08e6152867b0a9619d439385cb007a014c0a4808b085a1af43488251043e08dc2d8823885bf18641524263800a098c4f242a58e4e00f402982a485b742ac29142a5846e094c10f822b04730014152408d86160a0202fc005007a0524045852d036e06d40d7805f05b60b7c35d86a304720fc40468f0e8473001429686a30d7614c41758c5704723cec702844308723dd47ae86770a1616c411b42eb800a14b435182e98d7616fa16fc2db00be06d40db8149011614c42968179232219f416f42e1800a0fa478842df84ba00147788eff1b92110c4e742db800a017c0d781b50292022c298852d05b61aec35182df07e2001435186bb007a16fc046ce6d011a0b8411d42df8b7e08e479d8f93088a381216dc1b5036e08be01e805304b5017e00281b5034a06dc0a4808b0a6214b401e822f1cba315c16d825104b6087c86386810cf60b7c35d86a31cfa371c74e8ef71e163bf402f843d06210b7e002872705490b6e002805304fe1aec39c86a31b8e3bbc2b483ed0a163bdc21c89ce854b268c4e289b507d2143a131c0050f22219c4b0898f04ba1d6a11bc005138a08dc4bc425d800a268c1a389c4847300145ac8347166d08de15f898e807b07a401e4235800a30ca0c3c005046e27da06cc5ad00ed00f60f5800501b208bc4fb803d0abe276a06cc005039208bc1d381bd13460d1c256876513f21a7c25787690406176c06c8187005626d20a6c00516320534561422f800a27144d18347070e076c4b0898f000a0ec411a414983d202460ed814903d608bc12f809102ce0972117c14903d602440e48167000a07ac0ed86f9047225e41c4822e847305240f58091037a3ee411c414983d600144d181e9000a098c1528c57000a076c4da89610d9605dc0a442a584c61a940e480050122076c4b0834707660a744fc86c70e8d0a7633383cf04560d4c2d886d1056a1b5c1338745031d098e1318d330391052e0de91af232247040fc814a851f08ac5ff426383b6098a138cb5505822b42131c00512c227dc4fc8263058226d2131c3ab0fda02460f5809084bf00144fb4091800a263c0ed8239012207a400281c904760b3c15f802112f109760e48005071a08be4b089b5068a08ba11dc005134508e60028961068626d2048c1db012108de2ad89ea829740ec080409183d600144b08005029602443c88393131e0d1c11ac75b13c9088e363828e839300144e2414b800a052c0f5898e829707ac00289f7000a02440a58d3313f1052e00284ad057e25e207ec73308d902460f4800503d62712015c261078e1cec0b18261078e1cec7e88239046e05c4145402587f226a2002c45b004a03f4015800501220ffc67f409181fa00140a5802b039207a442a87df0aa602444de40058f1e) (ReplayFast.packedGroup 6 0xdc20cac177032a134411d41958116098c1d5810306220b041b881770226060e1cf8c0e8227044c0bbc10303e5056e0df82188227098c39a83aa8207060c0ad8177020620ec0894177830606a413181e103920e2c010811506f61b04363808b032a146c0bb415b83c200840e4826306de071408a82cb02b5071613181c50305056e0ad8114838b0eac0be83dc82ef05dc0c141a986a6060e1318563016d05de0c181150476098c0f081c9071600841f28d3307fa0dea0adcc4504310546399811a821f062c36982d7218a043a033c1a91f7e019a01bc1e9006d003e0da800e829f130c0588c0482970f3c1f6866704c20c2415a40b78122053c19e80b70e72097c0a5815b05d60b2417f8345075e071403981df0ad20a5c1008361101e199c3da8fad0f3e107c332414b81560bfc19e834506b2079c1aa815104a2096c0ef867b04020e7418a8d1b02960b7c00f839282970bfc40787b51f5a052c2b08357012a08b42f78361020a08e20a8c1e706aa0d640558739042a05dc3f581df04020bfc19e8345073a203c18a87b502a23eb41cb417785fe083416f838904260cf41a281df03ce3aac10083550f6a1b9c2b08fad062a0d5c68d8177045a0e5a0bbc02d01420e4205bc091029e097c05b823482b7079c1aa40b782b60bfc19e80ab06b2079c1aa834506ba0c5436581df040205dc2c987730f521f6c11c80b70a0a087c57581ca82b70bfc0ef820106c202ac0ad8243046f0d6447384bf00f62ba20adc33d06c20d640558239020a0afc16f88e702b6142410685b91fc2072c00f8345081e39046dc84391c7d08d6048814f05fe097c19e82eb046a08dc18a81e706aa0d741b081df052f0d5416482ff075e08043a9855d031a0c942b4823920660a5c3b987a906320c6c0b78be2852f0b241c383af20661dc414b836286bb1f2c0ef818d0ea60802170c261025a04cc1ed87170565090e15f82de846f02440a782ff04be13f41de414f812207b412f4091812200240f4826300123a2c2b08350812300241b881c900420244393838f029e098c1c58402829f002408a802103920ebc01b81db062209dc7aa837b10420d741c487a906360b8414d876506de1ac435582428123002401081c9046e00dc04881db0116053c18883f705c204541c7838908c508de0a780090392098c1c5802106e2101419687b304760b24201800905f2022c365831d062220ec11b4405801215741314403839204541c7837a87ff030c1c143bd83ce01ca089c11304c6044c1d541a799e6069c1de8dda8277166c09d43fd81161b0460e43efa042353a1f5c62d07d3039c02a856c86b7184c1ad40538e72014a1f2c26307bb157419643c98c8e16aa1e1c04b21b10ef621d8dec834f111c0d343b99daa3b8c27f8e78876f0f2c43e40cb876e11ac22a80ca876f11ac1db8443086a37721dbcdd1087a3c5a1d8c32121c6186a1d6c34d0ed50df61be84f886f70ed432942d380a2214a151ced31e560a8c722425d8a2a16a42a7420999de18a20b3c1e3129d057e16f800905c1018e16981ef1269017602e80631c910466263868c820f01ec08c400386fa0dac00186250516041a09ec37b00620c0206ac15f041a056c1fe80d50576223a057c02100120d1c05780ed05d502be01080af068e03b42b18270815f079c010c1c900420d141b8402184ba0b3c057802102ce08da057c1c9059e0cfc131820903e60f2409e88b704660dbc15f82e10742101440c80af0757158c12f43a78b9e175434643938ac60e4a1cec201111a0cf21ccc4290a4a47721cbc361206608e21cac74905710e4e2b0835687230afc1b042e381d2191426484a485271194025910881af0f1c36d80d68373134c37c85650bd21884434854f0c3e1c0417181b90c3618041494005800a217a004c00500110e3e00283e8870300143514377800a315a1b8c00513690dbe002898e86c300145934357800a2e1a1aac00515390d4600289da869f001452c433d800a2d52196c00513d50c960028b928647001454b4315800a2e5a189c00514210c46002896085ff00145b842f7800a2d7a176c00516b10bae0028b4285c300144bc42df800a2c2a16dc00516050b4e0028a26858b001453342b9800a2a7a152c00514e50a760028a7e84e300145264269800a2a42131c005129108e60028b8c845f00145444219800a2792107c0051645081e0028a3a8403001456841cb800a2dda0c6c0051735045600289f881eb14e42c08476809f0f1c0278e6f04c2313407281630e7603d4142866f04560d4c12940f586a603d2087c6bb0d3903d64288c4d009e081c072816305ae0a3407a8115021e21d416b80ff04560f1c12586750cee18641268c51211e459436081a51d1e1e2207ac04f051a083c62680e502c60b5c428822b031a092c847811101e90636027828d041e3134072816305ae21441158353211e096405580f5831a3f0a072c63f18f9013e02780e50079013e027836710a203d4640875081eb0494428404f90a202e46268261078e072c14584bd009e058c07a8c3f10c1072e312863f000600aa0c7c163031e0ae20c3c00503de2dc20bcc6fd0dfe01da0afc20d07423f04422905481df1914077415b87420d64618821909c6184c1698170829b05ac41b8fc0807b00f401082d10ecd052e25b827504f2382a0a2c00500e6)) (q (ReplayFast.packedGroup 6 0x187c03b8fe508fe0c7c36980c30d5a3cfc131821c80cf019c2a740ad9fca031403b84790b8e00b413580ad08f9031618f86d320763cfc23d8190807f182406280210432431c22584490b06005401f40c5818a008410c805700620b9c863844b017e08f4304800d0106090423c91cf1fca136c3e4851301e206ec85e8046818b008410c85dd00ae0b9c863844b0892160c00a86090106104c01f91cf00cf134c7f2403f8e5a19b200ac0bf0062015c863844908961824006822b00ce063c01f861d002a008410c810c802b177402b841303be04dc0688287028207340b2864f048a005201fc5dd00ae00c48638449017e019c0c78413047a182400680c5026e03441438173007e05042248609001a04dc0ef84130456112c00a91d6807f112409b844b05ce020c0fc803f01f60eec1b280f72132406418240f78a32475a01fc03f02b214642e340c58062015c17390c7089202fc033818f0c12020c0108219018a0a1c07c8157045a3f92062c0210432177402b8031218e112c2248583017e019c0c78413045608f4304800d0106087c0eb8267018a187c7f2807702aa03dc687415584ce03142a28e9300ae17740108413028205540cd857b0d821ccc14282790a1e080a0aac4f703761c0c0b7828502aa080e4de855f138d075e01082190bba015c01882e7218e112405f8067031e104c041802d09ae073e8d8854e831f182400680830936123c09b83cd0042075c016415589ce09e20a0c1e7018307ac01040678482431c060844900ce07ac0c7406780ce00c402b824105ce431c11e80c1055a0aa4224844b0c120034041814105de06ec0c781550a263f920c7c021001207b434686670e71050615682a9045602fc018805705ce020c2ee821d05060e0c0a081550042028c61f81ce82ab0b9c10c81ef1d721c6c2a740678062177402b824105ce431c11e80bf0456030415682a90ca211242258609001a020c10f8203026e008410c858303c607ac0f8826f0e66073c7f284d90a9e09f40b7819b02aa10c4209818f1b26097c34f8849050a272403389b884fb136401881bb0a420bbc360869907060e1412f827d134e26544cb875312710a164d28563127109f613c850f1822272213cc9b70ac624ea12fc9330ac6258a0aac057218e10042ee8241017e030415682a90892112c304800d010604dc88f8021005a117c0e78431187e0b6417d86ba8183112434340bfa18e112412080bf055e1a1c304880502aa3e6c05f82a7055600c402b82e7218e112c11e85dd0c1200340c0825f0a7a030413c821d050a1f4a13cc2d105de467212fc48f0062153c26c863904fe0bbc0dd41d79fca08642e340bf82aa3e6c11e803100ae0b9c30485dd1fc2075c12f848f04f21f2405f856b0a36153c213821c817f09e40aa8f9b04be075c41880bf0c8a00c402b82e7218e3e6c24787c91fc2112411e8609048209fc1e09147079609f430481770fb2086439c427d8cd20f2213cc6091009097e2ee90c702aa3e6c0eb8449089618244028fe10c12020c8b6823ba2fa460c250852108f21fca0ebcfe10c12020c80841818a2614640644155830213a4018805703ae0554060c2e7010600b443080c1004208642a741d7810600c402b82e7030213c4863844b047a090487c860901063f9406087c9008d0606863844b047a182400681bb0062015c1738609218e112c04181d70302097c11d4181847a015c8638609010609e47f0886103023f9213cc5df03162012131c285065108ee27b91130475097e269880484773fec80c42198c12020c2c641db89a6440c2a741cba3823fda03ec07d08ee04820e4c009004106f60f38020834f105c090419f8446022a0bbc63d016605e4648415d82ba383413a8e1a82bb09cc13c8ea882b7201c0594115874a040e399889a81c711d408140a18142038c0164103834e048206bc3a72211032e23880cb024100de6cc81208043044c0de80370746072c1678103069a0574208818b027a1e6c010825f0d5604541e380d7033d045608980370396040c227811503b6056c188403987e60482010c1cb006e040c227811502ee072408981db062200841c685e306f61ed43608fad00720864819836e8397024412f8113006e08ec19686f10396040c2ba855f06a108ee048855b04bd072e0bb81ca82b7056c1b741cb822a024412f83710e920722081c103029305240454037806e044a090c121039608ea121c56509a60f7c13e882684770a3c176412183e207b409041cb8396090c15282c104760a940e583d322c6098a15ac1ad09f508ee11d81cb056a07bc4e942b584de072a11dc1cb054a07ac11d82b50583158c4e842b583960ad40f5823b054a15844e542b583961ccc19984c7056a0a940458d3313310ad62978150854b07bc0e5c1210012072c0f3856304750a667c68f810dd23e3a14bc3bf1f5a3ea45df8711184605bc360857b01150a3e0f881ef1375098e4dd896f057e2612121c1eb04770a940f7893e846b1ffc71c422d8e8207e480c856c831f104c687818e842b103c75b840c83d3271c2b1893c83c31fa42ec8299203211e420741c5878e0a3a0d4d0871a01063e1a4818e832b0dbc2b181e7040d060e0f6817783d2044e1318563016e05dc08982630ac6060c12f410382ee044c0818263011606542b1825f073e0c4408a8c0f07f2) (q (ReplayFast.packedGroup 6 0x232c00f84c9051a401409a86770012013c29682c3218e0b8412c8c8318ee0ad2027c4cf006a04cc33988cb0306079c0a2403d8012180c86380ab021a00f4641866d0b32099435b816b032500f602780d3016d00d60ac803d099e002426482a9010e1ce40f38135026604b402e8035055e01cc0d781a50ff60ddc186804f0222025c15084fd1c6236f41cc8e2c80bb04cc072812d026a079c0ac84cf0012021c39c84c905520434802840f043e035414b8011036e068c1a9805d0fba025a039c2a9006a06dc039421f8b720aa4802830f05ea096a0c9c38104e100d61548f2f006e00d46f940739df201cc778405d825a133c00482e100b90356055835902ca12fc33e85c4810f133c00f403d82b2021c15490c7099e0024264803d009e044406a81930535035615490c721460c2c06a821e807b05642678009007a044400f82aa807b02dc01e80d28557133c15490c700120a6e096821e82b3133c0c14087826a0aa4863868104b2021c26781278012007c39c40878552431c26780090b1e044409683e1002d00d613682a902b2048414d84cf00121a0401a9143218e0adc02ec017022100d6340867d04da0aa40ac81210536021c1558f5720ea3b5c120828d1d62049c02e803485370aa433c86771f023d4c2158321218e45947448f951dce395c035829b10ad08ce05982330091007e00f802080df3cbc0378df2803f079c02b8563003d0b0e33b8135006d007e010801f001207b417f401f816e0f4c00f42c18042007e0f3801e857b00842b182b983ce015a157cf3905573d6c0ac8e02850314d40d7830720bd09de1558f2484e3381479d81591eb909a62f585b700df05647a84035806a370403742379e3a378c0ac8f3c845f3ac42bf8ea6840f075c700857f1bdd07ee085909903bf165c0a5801b1fed07666a3813d1ac5074e2c0807c837b37bc0c78f48835306a40aa818f1bad06a66f081d71e35065e0e1802c832b419411341859e5204847bc416f87fe153a0a9c1d71e51052e2cc840708fd044e1c5838900c5043e7978f6b03ae37ca082c18503b103a61a5824d060d03560cb880880e705646e4401f803e015c2b081bc803f0084082801f0d1e03b4039401f8012041408980e909921f1432282e3003e460c2ee83b70cc601dc06a810f00e5044e00480571fe6041400482bf022306541b0410581120082069c56300ad0226044805681431e64407405780ae044c050806301aa0012057c34d01a602bc0d4405784e2060c162834703060b140898057040e05bc18983b3045e00241aa838d0eb5015e002811301420444031400583060b1408980a100c60d3c0e98057000a09c403981df0ad2052c10340058306044c0e982c5069e08bc0b7831301560d14050806302a608342848359046e081c00f800504b604143408e4283a7074c10381df845e044c0c182c500120d541c6834f02de0c4c1d983450eb5074e0c182c502260284031815300e61f2c0c182c5022600241aa8395069d05be0ef8112814305bc1a780a104e200840fd80ed040d0286050816f069e07ec103868f03a600820fdc183057e0b12050c183058a0d1c0b7834f03060b1416e802100e6062c004835505720ed41c483d90abe1ed414e8fad1f5213242ad826903be134c296817f062609ec2f7919504ee0afc07f86510d82081c15e80a083a70b740c18073058905be18680b703060b141a282ad062600841d783891d56156c3da82691f5a3ea42c98e6b0abe0c8c15c829d055e15a40fd82bf0736074c103816f01fe199c1408f90855f14b42ad8268855b077c010417181c616046f9817103223e02155cdeb02b23d120b8cf450afa3d4206cc17101b10aa626684cb00410a9e80c8ce4854b129c7b4429f9ca638bc27f8e46852f1d8c1b28fe68527392c72381611c990a3e6ea81551bbd0a1e7918f4302b237a2141c3a11029071e0e3865f0b3909f6133826101e507760ee802084f3159480642638e3204aa122c1c91fb9090e0089108837b090c0de85630539090e0e48356847b0a5c3da422d92e207bc16d421f8e72005a10cc1f10041084632885f28413012c0d8840c84073d347b381551e5902462b280911f2107fe2b189908243111409041f9896a04820ebc44302410756220812083730fd40904191887e04820c7c43d0241058621d812082b310e40904157886e04820aac435024104f62238120807f00fc7a341378a52090a08fc37f06f904561da85e681ab0d4c06a401588c20052086ce77041103ee39481b881ef15340ea403d83ce00f2078c187138d034608a81c8818b196c0e440c386da04f205fc5cf052500a601481c880b3058402c40ad877e07fa04ec09d0421028e88b8c2700f902562e7810a812315942bd84d30ada181427a8ff700220782041d0c309a61f8a033cfd909761c1a02bc0910e7100fe74184ff1efd00c613a85c305360b0c3cb879507ae047c14f40158a6a4082006c0570bba020c30490c7001a112405f80151fc200fc09b80310826019c0bf80a280cf00547f0827f0bba015c0188413218e182401f844b010640440e640318062015c17390c7089202fc304800d007e04dc041824101d2025424d827f0d0e019c26d8fe480cf3ae41af8cdc807f18242ee805704820b9c01890c7089200fc3438083017e008410c844b002a3f84056841300ce) (ReplayFast.packedGroup 6 0x6bc06084ef060e142c3ff813281830e047368e8d0732381204ac10f0786035a029c2ad028207cc004834d036e014a042c3530a5a134c0278085035613da042c52d02fe01340ac82ad028207cc000804f063e062c08783c3074e103c04290c706f20ce43e486db0cb902167c885230db602cc8c18725024a0212026c04d0a5e0254053c12700410256026852f03050136026818b012a178441585c901b501360c580950a4603dc071867b0cea1784000804f063e052c0d6814106b607140ac80a70aca04ac0f785450c460da40608143078601347d0813482b307c40c1414b831603dc096c3530375029e15680a681ef062c04a804f063e06cc05580a5013603dc415812b0226136c096802c828b3c040b08ef4825b1ccc08287f5025a058482f8f7c825b3bd47a686ef1e8d041633a867b08fa0d6a07bc0ab004102560c5809503661fba04ac18b218e02541a98338812b431c04a91d881df40a4207814b2131025628881050db63fdc18585170db21b04863809501b705040c180a78e7200240f9409583d619d40828001009e19ec15b80950e6607c40c58353057606ec06d801c812b062c27b80e7035a02542e783791d7208ea027c18b009e000405385650a5e160407b857b01de3e4436986db1c563fdc008812d0e662f6a096c07d03c203ee0ec8bc281ef013c0538733009e029c2c081eb01ee14bc2b2800103161aec663812d035642ac07d812b0a460dac1d0854509b21a841538589026f03e409ac027005104b635d834d009e029c2c081eb0a5e062c0dd83d500fa04b43f840f783de029e0278021001203dc35d844f014d03de0048541014f07b439c404f86a6029c027802100121aec167818b000a03dc19c80410156431c11a8133835209da07bc24505e2174c34640a7809e029c8638021031614b429186d3039a00248498bdb015600da053c04f03160b5419c86d30db614b44428021000a07345ed80a70d19013e0c585650a5e04cc07b83df218a3e4436986db218e3fdc00d801101c206ec0b282d5009e1ae42cc837900021f24263847e81c3134c2b2818b218a14bc1a680e1035a04dc0d840f786a604cc2978565031606ec0f583d5026a00dc86383390db63fdc00d801d05fa2a8c1b983750f9203dc7ee859902f611fa09ac135025a19f4131412da18e3ff42fd8339003a1b4c09682f0826b04d48638ffd067200747ed82f0826b173429186d300ce0bc2099c52f0aca062c2c181b30fde148c41586d3026a04cc2a3867d00cd04ce09a818b0a5e06cc3f785230db61b4c4159035025a0404027813906ce04ca09ac18b0a5e06cc3f785230db620ac81a8fdd05e21aec2cc85d3059e04ce102877e825b0e940274113869a06ac198830706ca08fc1fd40fb869a0b3c077852f03160eb482a8581047e0ce40a887be81df14bc2b2834d031605947c887ef075903060f8852f03c61b6c369844f069a0b3c0c580c110e60dcc1ba80ef01f6059404840fb809e14bc36087bf046a036c6c782f10356074a06dc1eb041a07bc6708d2f1eaa036c07ac563108503be1a68aee81831b4c36d804f0a5e0d34167818b01820aa42c386190162059407a80e3001a339418140c19a360b3c2718231005a070c19786d30db6013c2978565069a0004195816f04d6134c288835b0f7e08d40d58036809f1ccc4424029805208644de40298226256401480c1128203ec4cd8021009e27743a989ad0e9e261c8b18cd0809f03042b18940805303044a080fb1336277c07783cb0052013a077c9df0182250407789ac81f7008407d81eb128103ee07d855d13ad03ee0898959043226f42b189dd004204cc4ef80ef02fa26b2077c11312b20084396870f01f60d0c045403d9bc214d42be8f45027a06a401e8f530ffe34ec0f780511c3e3ac4077827301c900f66f0813d007a06a2091c28d01c904364e48eab137103ee07d8561004214bc2b2817b009d03ee010852f0aca05ec07d856113bd03ee010852f003e0542072c06300421ccc09140638042018c086897a80c70864072808b0182018c096896d00421ecc4b481e301f6253c4be8133847a30da072c0e5043225b2072c0e5024725ec010810d83d6158c03140e581ca25a4010810d12d607ac0918063025b15744ba411383c60082086c0e512d204344a7811312fa4634412874b025a18ac031412d821a07744a7411387a200a2086c021111a07ac03140e580420d1c0f580e512d61b2c164831d02cd039603185631a6615744bd897d02fa25d206ac02103e225b44b889730966007c0fa80d512d6078c4a7832710b20f1c366822b04ce2eac159865101fe12c42f740d5804207c44b6809782261d0a043c85b147d01ce0b6893a803f001400f826f0041007e00f81eb00bb007c00284c7006a01740399163010e15844a54087803e001426380350abe0172039c035003e131c002816900e6158449b40738ac20afc031405d937a250466a9163009f158c4ee403583e2007e0108005800a07b426784c9003e013c26785610571001626784c9006a02dc02e81e70ac2001202ec56303ce0a72027c20f05b60afc17b403da0423d4a01ac13523b604b433b91b2803f132415484cf006a19cc33c8677026a079c00f804f00ba06dc01e825880bb013c2678035026619cc4658183003e0024029404f899e0aa401a81330ce6)))) (q (q (ReplayFast.packedGroup 6 0xe604c802701b6049c0d580b1014a001404d81a1036605040ac81250cfa00e407c801f1c5207d403980d5012f033404b893c813304940144039824e18fc04c820d07420534405830102e61f72013c033024e06ac05880a5037e209c0d98141024a00a401c8151004e03e42e286bb20be3cb42418f828073049c0d5882700723c72043c159009d00e60558141016200e44a28481024e021c07c8975019a3882043c0ab016200144d881410066049c04f828d010e30aa04fc249041a267c77d834104322702043c0bb02822514019828b0752158c4f64035806a17ec0278087005e34ea043c087006a0014019809f02d6239c1308fe0813f049404380350c2e169401981410296027c10980b301f203cc2c4811a816700cc0928127094a04d204fc359013d021e8868035824e052c01a80b301ea165c5d781a3010e073207ac127029603d408080e081eb049c0a88125016600d468d804f006605040a5810d0bf2088417886df083213640d181891172164407a802d023604da086c12702a202cc02780330296148c28e91030346071426c86750d6e21bc311835a81eb052c28a82f1060e3e6c08d900e816700d4093814b0336073429185f9010f040420c404f824e05d40a88101009e02cc043816901ea05c40e985f903160f8a07ac127029617ec226800507c6020a043c04f024e054405981750cea040407681250282066c0b281d3089a0014046825f050a1f34073808701ea0432073c4a313f5021e269814b0f6a3eb413d8563010d02ce093814b104e039c0cd81650926430a027c127009e209c0d5807c809f04ac269804f02ea0404093815102f205dc0d080b282f3049c0a581a3218618141f1834d212505de269800d009d056e0d880fb00261df2095c16909a6013c0d581ad001a039a08dc1c31f8d003e0a58e2b001d013e093812b0342038a019c04f0162049c0a580e10066013c0d081270296001408090ab083100ce02781a1024e0544019814b02b6430c08d85230cf6078a0adc12702b646e430285f900a5056e02781a1024e012c05980b1230102ce0e985bb030d013e09380330296013c0ad817701c603ec0bc84d30002032405990c082f3049c6779181078600040c04177829619ec0ba8167110d056e30c804f024e00cc087c0e3001b003412c40b3824e052c00983c30a26073a027c12700fa19ec30c810e806700cc30c81270366068c01981eb029601f407185d5084a05e402791cb016642340ad404f824e04940a08151009d00ce0d181ad0366049c00281f101f6038c03e8151029605dc0c384d302d2010c3f286050d5a00cc80c417780fa03ec071814b0ffe33bc24781770c1209520f8c1270366052c33d866f02ea059c1f7810e83df3d9c6f881d71e5907b60a58cfa83d720745d941e7829640620f1c605198e011a0eacef51df60554776405380a63c7478a81611e4d014e0298f3d02ae3d82029c15503aa3d1a010c053004100f601e802083c30a0401041dd840e00820ecc22f0041074e4158020839b098c01041c7838e0082095c12b0041072613c8020802b0054010409181220082081c1030041071638c8020837f0854010415182a200820d7c3eb0041046e08d802083530ec401041198232008207ec0fd0041064e2db8020826304c4010418d8c1e00820c3c57b0041060e299802082fb09bc010417b83fa00820bac3df004105c6112802082df117c01040e781ce00820b6c175004105a62b6802082cf05ec010415f90e200820aed1630041052e2b28020828714a4010412d8a6a0082093c52f004104960f78020822714e401041118e660082080c72d004103de2b3802081df1cdc01040ed83c60082075c4c7004103862c1802081b7160401040d78af20082026c0210b020132046c5fb0119034e70e85b50bba1754757815d090e002a060c021036a35cc0d081b31e0a35d402580b1081e44242bd86ef1f16445c7a781611ed215dc2459018815f02bc0608de903aa37da060c12103ae3db205bc597221102be7998dd5027a3c8a012c025139102b62bf8020814f15f4010403788e600da044c0210afe015e01080e3096605c2010c057004207b40a0808880af050402b80d307a607240c682c1016d015e1e9870f057a015a04ac01110a502167008f73031e3d5a02bc057016e0d4c01080850392061c175818d016e0e2c1568201047206fc1a380ad022102160e48021030e02dc042815f057e03b41b04085839200840c3818d016e0ab41008239015e06fc1b040578282015a029c4db0255013e0758028806b1864002400d801a096a004c0cf004e08b2002c009000a013c01a80a6809f00142c08008800b00240028053004214b4004804f031615ec41583e901ce1b6c86380e11fee0de400d80850916000413c408581ce15b41f48565000203ba029c04f063e062c010852f010a06cc08987ef0a461b6c0298782810b0024259818b0a5e02141a9809502e209a41e18d3a812b431c4008ff6810b002429781e30282013c0c58011010a06b400e83350966025402681710982431c2d34095823a095c81a8d3b04d2431c33b80171326264407a8950810b14bc0c5812c80a70404383404d9be616dc0908f8080130134004852f023500260ac82ad028207cc0558085009a40d40ac82ad028207cc004804f031613f41868053012a) (ReplayFast.packedGroup 6 0x3fdc03583e706d60a22009c14b09a6047c0ba900507aa17640d8830f00260a241b5836d0e0204240ed825d0121005e00a8127002e003c0268034802f003c01a8127002a1a040378015024a00d4340814101d63ffc1f3867d02b203b400d8fdb1196049433b808d2286431c3408ce1003e34bc00b81ff1085006e01a8127002a0494340814101d63ffc00d91570cfa00dc0a5801d03760cfc30b85a500760ba438380671fb204e4349836b1bfd00ee33e86810d3e1c1c82f4035806e0054093812502a200ec0078159006a1aec82f81ee8077049c007807c806f049c413816509a613cc00a8005029600dc04184930d2217e417c86de806f049c26984f3104e0054002814b006e00ec00786f905f201d42a7819b0ff23cfa01bc82703a6067401b403b824e209c0b284d309e60bcc00a8005029642ac7fb807500fa006c0c4808101d6010c84a85f50f91005615480150346003c08981eb006600ec0f6810105521a343448615105900ee0ac82a9009e0aa40898015067e04940a88033028205640f48785078a084407440158c32003c08982a9021e01f2003c127025a044c09281b5014e06940db80ad000e005401d8f0d031a00f201dc03b0195005600a8054807b044c08681270522022c19c8223015d00ee810803a800f02b40db81b5024a044c0938007183e00f46138f0d0bd900f605680a70082044c01e8f75031e3812020c113025a06dc05380ad02661ffc0f04007836e021c00380eb024e04b466390d70226428c35d8125034a02b409987ff0c6a1fa402c82350082067c7af8f77031e381a003c113025a049c04380eb02060344088864102ba03f41b383652382001c85190d700be06940db8337024e022c089812d033e018c41a80fb04ea069c3ff81d8810f03ac0be817b022604b40808127035206dc0da80f7007604cc69d85cf0ffe00440e38ae904a1021626a869109ed01d65e18d630242342a02acc27026500ee02a80f50076063c6fc40559ede3d140c88dea8077058407a402fa1c61a2a003c075005e00ec0c78f63000e015203ac007005e3d040de8055815a021201dc007005e379c0de80ad1c0100be05380db1f0d001e003802f00aa02b401d8f6280ab036c017403b87e2054c6f7402f800e00bc0ee8f72805f029c7c34007807600bc003812b1ef1001e0178075007601540038c271ffa004469d81c90916021a017c07501d600ec79885fb016e00ba03ac03b00aa00bc00380751e6217ec05a80b79e42057c0a940b58d023cda03ac633029602dc0df801300223fdc03a8597081640640d740559afa34542e785a4805f00ec6e98df50b9e17ec02a802f081d01562fd85cf179a001c6138ffd218e0c2c0a580111b8a36ec88481430392122c2488de701c236dc33a80b503ee37ea01dc0551ba600ec6f741098bb21bdc2078013002218cc03a81e680d7181478680b71fee00440df403b8212050c313810902861ffc6e185bd0a1a36fc285800b0a0e052c5e680071d7236dc863803b1b8a01ac3c3900304160b743748dfd21aa072a084c11b09d637f419086e90015015602a810a816f07ec8144055827a04ac7b1805505223b7c1588f0d0c6608a4742800b092e393c03581951c49015609e812b1ec635a4003814b00aa134c2a7848b03be21ea02ac627218e3b7c0848e25029613f46b480070916153c3e4851300163a1418b806b0f161e3484e90b523ba089c7348e4f00aa02dc185411b9ff2046c851412b824e04b40af8ff90237165c121410d825a049c2f8410b827a18340c280a71e4103ee143828f03ae063c78c40f59ea604f46f0406d97fa3e5c036407180e23882074c38b173903560a28efa80db2ff4036833881773dac6f9818f1ea102ce0e084d71d7102ae33d8f6a8153388470b81551c31029686390ab04a902564098c6b028d016e02d867b0129016e05680db014a016c007911680b7016c03e40a581b600cc613409581b602b4029879d011101c670c81611c45018601c81a71e79016e02d80951ff9016e02486330002134c0a580fb0a9e077c207810b0022056a024d021081601a42068597005e038a01cc1f90051009e010817b0132091c01c8675004e022c024805b01da01c415b8f3d00c2332c4c44039804205ec070814b0072012402d8f508133129424f867b0a7e038202dc155034e00840d981a1035607541528e670bf21b8436e890f0d2e13cc10180e909ca0b9459d404980423c5479786750cf61294097824701da01c415b8f1d054602a472240398072038429f849f025e022a01cc67b0e0a022a013c00f004308dc0108dcf02aa376a010c237031e075c78a401980ee058c00c4009851a0022007c0210162001404d80a50342049c0a5817b01d6021c00791090b2e3fdc20c400f8066008405881a1024e052c2c4800f0a3d008601380db0162001404d80a50342049c0a580390c2e184c33e86771fee008420c802d08fa1f0201cc039004e036c09381ab016202940df8827000a026c0d081b301321be400f804900b63fdc8e08046809305740a585230832300c30380490e0d026609381ab016202940df882700721aec01380db024a1e0a02dc0b10136029402d8099032e1f2204cc545001d016e26d800e8073009c09381ab016202940df81b30282026401c819301b63e1c2448e290b8a016a04fc1571f01)) (q (ReplayFast.packedGroup 6 0x3940b68005029200a407c8003018a074406681131c51000e0008111022605740728005029203e40148e29019a15644a240018002029c00080030cfa03ac0928007200a0b340074007800a00040018c270cfa1a0409280eb0052001c14a806f1e5e3e1c12681b9042e3b2a003c001000a000c613868100de000407581250052000c33b867d000a05241268247001e03e4098815d1996157c4c84003800a00040758003222e18cc02640038002001c06d80031ea1001e0038057000a0004075804b081e176409d801c800f007c0004003813e3cba000c0050016309c0178007000206cc00280030016309c03e8009001a205c1488254801b309c32290e30d0d002602d800900f9002e00081b3000e02ec00380010366038c001867b04960042004d005002100060ac8009000200146139117001900060048005000e0494045800b01c6004c00a8019002e06840038005024a022c00c80e30136167c02582a501ae1a1c01f81611e9e00040bd81250baa18c48c080c909aa01dc30582228033038c0d0803f054a05847a840178006001c009801501da05ec00580e3013600240258005024a022c338917d1f7612840d081ab1f6200b423c803f054a0a7c0368cdd012a058411180d3043a004200ac009000e002c071804b002605ec002813b2212004c003800b01c6026c001817b000a1b840bf84090c8a18c4004848f0096101c2cf8001002a08fc64c8165059e021403b85ff0d16005c18281a105a9005e06b9018802b004c003800b02f6001400a88d121ae181c12940158026001c00580e30136000c0bd80050dc205fc2048645046606ac04240138012001c00580e3009604948028069081e176446887f501aa00e419d400b8c2600240038003000a005c3ff900502f604a4005826d04fe05940098d0e8017000c0048017200a001c0b7817b01da09040058125000a00548c181670cea039408b88e71fa2022c0a481d104be158c0734017800e000c00880070016005633d80ba80230494007c0cf0245002e0058009000a001c092808b0006093416380bf02f606840d5801308ba09cc46480e48017001c001800f00e20934123800a801f388470c818f1b69002e0048005000e0494045800304a2094c16380bf02f606840d5801309323862004c005000e000c05180530042093405480070006014c005809901560022005c0530132049400480290cf612147974003800e000c0228005024a0524007800b00a606ac0d9801101f2103c104859b0bb207143d28e35008d0046001800f0016014c75f8011024a03b459084910136014c203817b0b3e00540888118802b06cc0d58125000a022c0768015036606ac0d0829300a6049400280d5002e435c01f86ed0181005e2d1834905e620f406186c7054e035c34185ff1f1d005627b81c509aa011c71a868680230014007800b00a6000c02287e9221239dc2cd859702f61b740d980468017000c022800f024a002c69d8027000601140058d3b001e0494002814907ce093c0ea815901f230ac05e8c3b012606ac008801500723daa00ac0451a76093c0ea86170c26093400b866f02d6005200bc0451a76075406c8283002b049419d4011824a022c030805b02d60cea005c003000a04940a4800b18560b1c0d584f5038a1354082400b800600140bd8011001606ac0094011801e049424d80268017000c0d08125000a003c00180ed164205ec240824703660ce4045829f0446002c126806500620ee2001c003024a001400780211d7e022c008817b00a2038c69d80ed0b9e124400a8017003606ec0098e4b0046006437e8595004a19d405d40258d12079406b80b3033100660b180190bfa0ada011c1251cea20f200dc19b054a023c6a38f6b01ae426200bc17b01da173c002814901722b9c83e8079054a1b8403d837905aa00ac08e4015835a068c1528013810a01fa001c125000a003c010808b002205ec02880e31a7603b424881490026044407786750002005406e800301fe047483e810704fa2cd4624837301ae4264661833f04be088c0128f5501422532001c00f01c6184c00281250292003c010805101c634ec0768ebf002619d400885cf002a005c29d8001092201dc26a800301ae153c22890a91311000e07182410006035c75c4017856e04fc13e824105150056002800f01c600440098675000204940108ebf00a234ec2e781491b4e03cc011847d0c2601dc26a80d70435004e00780ba8023008416980e2801f00140928149001e049432c400f800a04940a4800f024a0f9c7fc400f8c8a00148718c270d0d00160a58127002a005c00280eb02ce03bc007804f0ffe00440288d3b221202242cb80a48023004400b8015000a03ac0a5812702ce03bc02787ff00660a32008c127002a049400280eb0066005c0a0814b001e059c077804f00221ffc00d40118296059c09280511b4e34ec884912f011100160a08017002a004c37b8127204200d40808069081a05f40088005053220448028254806b005c00a80130dee408409380050816200c024801d81b60a6200dc0cf01c9004e00d8175002605f402e40138036056400a8013024a03940148005003a1f3c04b8072803b049c092801b002603e4714401b81de036c0274013824e134c00b8015200a0014092814b023e004c27b81af0336165c28f90c50086) (q (ReplayFast.packedGroup 2 0x1c20a800b01da1404063400b8002186408982a9016201f420080290abe00260038415000605640788009022a27ea004c0030002040407b818313da00140a480de800700140a48001022604440ae800302de190460f80d11b4e02748e08fe5000f0004154811301624322001c00102220564154811302ba) (ReplayFast.packedGroup 1 0x400281250115000609280090002157c01440018006001c000811302f6053c42040078012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34621 : (runProg 6 (evenMask 217) (s34621,get4 s34621 0) p34621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h60 h64 h76 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s34621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5060,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z6080,Z1749,Z1749⟩,⟨(R u113 Z2613 113),(R Z6877 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1128,Z5163,Z1128,Z1128⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨(R u120 Z2883 120),(R Z7370 u44 44),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z314,Z4530,Z314,Z314⟩,⟨Z1354,Z5475,Z1354,Z1354⟩,⟨(R (R (R Z2210 u41 41) u44 44) u47 47),(R Z6532 u64 64),(R (R (R Z2210 u41 41) u44 44) u47 47),(R (R (R Z2210 u41 41) u44 44) u47 47)⟩,⟨Z3158,(R Z7712 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z542 76),(R Z4814 u8 8),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1498 93),Z5801,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2481 80),Z6660,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3495,(R (R Z7822 u44 44) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R Z5094 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1791,Z6132,Z1791,Z1791⟩,⟨(R u113 Z2719 113),(R Z7009 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4204,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 Z1158 24),Z5192,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1974 u110 110),Z6382,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u60 Z2950 60),Z7523,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4596,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1385,(R Z5551 u103 103),Z1385,Z1385⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,⟨Z3260,Z7743,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4832 u8 8),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1531 93),Z5958,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6692,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4003 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),Z5115,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,Z6178,Z1830,Z1830⟩,⟨(R u120 Z2774 120),Z7119,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4331,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5262,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2067,Z6420,Z2067,Z2067⟩,⟨Z2999,(R Z7546 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R Z4759 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5638,Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z6596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,Z7771,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4852 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z6000,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6798,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4030 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z5140 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z6222,Z1858,Z1858⟩,⟨(R u120 Z2817 120),(R Z7208 u44 44),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z285,Z4422,Z285,Z285⟩,⟨Z1321,Z5433,Z1321,Z1321⟩,⟨Z2136,Z6498,Z2136,Z2136⟩,⟨(R Z3048 u124 124),(R Z7614 u44 44),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4779 u8 8),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1477 29),Z5723,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6628 u64 64),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3385,(R Z7797 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4876 u8 8) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1651 80),Z6034,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2575,(R Z6855 u64 64),Z2575,Z2575⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z906 u20 20),Z5064,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1756,Z6090,Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z6925 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4162,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1142 u88 88),(R Z5167 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6288,Z1943,Z1943⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7387 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4553,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨Z2220,Z6540,Z2220,Z2220⟩,⟨(R Z3207 u110 110),(R Z7722 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4818 u8 8) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5810,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z6668,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3501,(R (R Z7829 u44 44) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z5100,Z962,Z962⟩,⟨(R Z1812 u103 103),Z6140,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2754,(R (R Z7021 u44 44) u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u84 Z183 84),Z4216,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1187,Z5216,Z1187,Z1187⟩,⟨Z1984,Z6390,Z1984,Z1984⟩,⟨Z2978,Z7534,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z384 80),(R Z4648 u103 103),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1400,Z5580,Z1400,Z1400⟩,⟨Z2269,Z6572,Z2269,Z2269⟩,⟨Z3293,(R Z7749 u44 44),Z3293,Z3293⟩⟩,⟨⟨(R u76 Z601 76),(R Z4838 u8 8),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1535 93),Z5968,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6700 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4010 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1029 84),Z5120,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1845,Z6194,Z1845,Z1845⟩,⟨Z2778,(R Z7144 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z255,(R Z4338 u103 103),Z255,Z255⟩,⟨(R u29 Z1255 29),Z5280,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2072 120),Z6428,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z3006 60),(R Z7550 u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z459,(R Z4763 u8 8),Z459,Z459⟩,⟨(R (R Z1434 u12 12) u20 20),Z5658,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2324 109),(R Z6604 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R Z7777 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4858 u8 8),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z6008,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z6838 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4046 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z5146,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,Z6240,Z1862,Z1862⟩,⟨Z2828,(R Z7273 u44 44),Z2828,Z2828⟩⟩,⟨⟨Z289,Z4432,Z289,Z289⟩,⟨Z1328,Z5442,Z1328,Z1328⟩,⟨Z2171,(R Z6508 u44 44),Z2171,Z2171⟩,⟨(R u60 Z3054 60),Z7625,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z503,(R Z4800 u8 8),Z503,Z503⟩,⟨(R u93 Z1486 93),Z5733,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R Z6636 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3422,(R Z7801 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4882 u8 8) u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z6861,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z922 84),Z5068,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1762,Z6102,Z1762,Z1762⟩,⟨(R u120 Z2660 120),(R Z6952 u44 44),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4170,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1146,Z5173,Z1146,Z1146⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨(R u113 Z2921 113),Z7493,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z332,(R Z4558 u103 103),Z332,Z332⟩,⟨Z1368,Z5522,Z1368,Z1368⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7732 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z554,(R Z4824 u8 8),Z554,Z554⟩,⟨(R u29 Z1506 29),Z5838,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),Z6676,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3528,Z7835,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3992 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z970 84),Z5105,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1817 u103 103),Z6150,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2763 120),(R Z7067 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4234,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1194,Z5228,Z1194,Z1194⟩,⟨(R (R Z2001 u37 37) u47 47),(R Z6398 u64 64),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z2990,(R Z7538 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z392,Z4704,Z392,Z392⟩,⟨Z1406,Z5603,Z1406,Z1406⟩,⟨(R u76 Z2277 76),Z6580,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3300,Z7754,Z3300,Z3300⟩⟩,⟨⟨(R u76 Z607 76),(R Z4842 u8 8),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1555 29),Z5980,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R Z6708 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4016 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5126,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1849,Z6202,Z1849,Z1849⟩,⟨Z2787,(R Z7154 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R Z270 u8 8),Z4381,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),Z5305,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2078 u103 103),Z6438,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3038,(R Z7581 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z486 76),(R Z4770 u8 8),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1445 76),Z5688,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6612,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3353,(R (R Z7781 u44 44) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4866 u8 8),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1595 93),Z6016,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),Z6842,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1099 24),Z5151,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1867,Z6256,Z1867,Z1867⟩,⟨(R u120 Z2868 120),Z7311,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z293,Z4470,Z293,Z293⟩,⟨Z1342,Z5459,Z1342,Z1342⟩,⟨Z2182,Z6516,Z2182,Z2182⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7696 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z524,(R Z4804 u8 8),Z524,Z524⟩,⟨(R u93 Z1490 93),Z5745,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z6644 u44 44),Z2435,Z2435⟩,⟨Z3462,Z7810,Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4889 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R Z6866 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5089,Z926,Z926⟩,⟨Z1772,Z6116,Z1772,Z1772⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z7002 u44 44),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z174,Z4188,Z174,Z174⟩,⟨(R u24 Z1152 24),Z5181,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1966,(R Z6374 u44 44),Z1966,Z1966⟩,⟨(R u113 Z2934 113),(R Z7515 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4568,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1381,Z5537,Z1381,Z1381⟩,⟨Z2233,Z6556,Z2233,Z2233⟩,⟨Z3243,Z7739,Z3243,Z3243⟩⟩,⟨⟨Z564,(R Z4828 u8 8),Z564,Z564⟩,⟨(R u93 Z1527 93),Z5856,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z6684,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,Z7846,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3996 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5109,Z980,Z980⟩,⟨Z1822,Z6162,Z1822,Z1822⟩,⟨Z2770,Z7091,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z4316,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z5251,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2035,Z6412,Z2035,Z2035⟩,⟨(R Z2994 u124 124),Z7542,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z406,(R Z4755 u8 8),Z406,Z406⟩,⟨Z1410,Z5620,Z1410,Z1410⟩,⟨(R u76 Z2286 76),Z6588,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3313 u124 124),(R Z7765 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4848 u8 8),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1566 29),Z5992,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3616⟩⟩,⟨⟨⟨Z87,(R Z4022 u8 8),Z87,Z87⟩,⟨(R (R u84 Z1040 84) u88 88),Z5133,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1854,Z6212,Z1854,Z1854⟩,⟨(R Z2810 u56 56),Z7165,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z281,(R Z4390 u103 103),Z281,Z281⟩,⟨(R u93 Z1299 93),Z5422,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R Z6446 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,(R Z7605 u44 44),Z3044,Z3044⟩⟩,⟨⟨Z495,(R Z4775 u8 8),Z495,Z495⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5712,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6620,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3373,Z7792,Z3373,Z3373⟩⟩,⟨⟨Z776,(R Z4870 u8 8),Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),Z6024,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6848,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R Z5157 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1905 109),(R Z6266 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2874 120),(R Z7325 u44 44),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z297,Z4512,Z297,Z297⟩,⟨Z1350,Z5471,Z1350,Z1350⟩,⟨(R Z2187 u110 110),Z6524,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7704 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4808 u8 8),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1494 93),(R Z5791 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2471 80),(R (R Z6652 u44 44) u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3488,(R Z7818 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4897 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z6072,Z1734,Z1734⟩,⟨(R u113 Z2603 113),(R Z6873 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z5061,Z883,Z883⟩,⟨Z1751,Z6082,Z1751,Z1751⟩,⟨(R u113 Z2614 113),(R Z6880 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z5164,Z1138,Z1138⟩,⟨Z1936,Z6278,Z1936,Z1936⟩,⟨(R u120 Z2887 120),(R Z7377 u44 44),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z315,Z4532,Z315,Z315⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨(R (R (R Z2212 u41 41) u44 44) u47 47),Z6534,(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R (R Z2212 u41 41) u44 44) u47 47)⟩,⟨Z3195,(R Z7715 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z544 76),(R Z4815 u8 8),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),Z5802,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2482 u110 110),Z6662,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3496,(R Z7824 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z958 u20 20),Z5095,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,Z6134,Z1799,Z1799⟩,⟨Z2731,(R Z7016 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z180,Z4206,Z180,Z180⟩,⟨Z1167,Z5212,Z1167,Z1167⟩,⟨(R Z1975 u110 110),Z6384,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u60 Z2958 60),(R Z7524 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z380,Z4602,Z380,Z380⟩,⟨Z1394,Z5554,Z1394,Z1394⟩,⟨Z2239,(R Z6566 u64 64),Z2239,Z2239⟩,⟨Z3261,Z7746,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4833 u8 8),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1532 93),Z5960,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z6694,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1023 84),Z5117,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1831,Z6180,Z1831,Z1831⟩,⟨(R u120 Z2775 120),Z7120,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4332,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5263,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u120 Z2068 120),(R Z6422 u44 44),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z3000 60),(R Z7547 u44 44),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4760 u8 8) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),Z5645,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),(R Z6598 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,Z7774,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4853 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z6002 u44 44),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6801,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z5141,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z6226,Z1859,Z1859⟩,⟨(R u120 Z2818 120),(R Z7250 u44 44),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z286,Z4424,Z286,Z286⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨(R u46 Z2154 46),Z6500,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3049 u124 124),(R Z7616 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4782 u8 8),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5725 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z6630 u44 44),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3390,(R Z7798 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4877 u8 8) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1654 u88 88),Z6038,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),(R Z6856 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z907 u20 20),(R Z5065 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1759,Z6092,Z1759,Z1759⟩,⟨Z2626,Z6948,Z2626,Z2626⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z4164,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1143 u88 88),(R Z5170 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1951,(R Z6292 u64 64),Z1951,Z1951⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7390,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4554,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1359,Z5501,Z1359,Z1359⟩,⟨Z2223,(R Z6542 u44 44),Z2223,Z2223⟩,⟨(R Z3208 u110 110),Z7724,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4819 u8 8),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1503 29),(R Z5818 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),(R Z6670 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3503,(R Z7830 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3980 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z967 84),Z5101,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1813 u103 103),(R Z6142 u44 44),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2755 u56 56),Z7029,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4222 u103 103),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1191,Z5217,Z1191,Z1191⟩,⟨Z1987,Z6392,Z1987,Z1987⟩,⟨Z2979,Z7535,Z2979,Z2979⟩⟩,⟨⟨Z386,Z4654,Z386,Z386⟩,⟨Z1401,Z5588,Z1401,Z1401⟩,⟨Z2270,(R Z6574 u44 44),Z2270,Z2270⟩,⟨Z3294,(R Z7750 u44 44),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4839 u8 8),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1536 93),Z5974,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2516 113),Z6702,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4012 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1030 84),Z5121,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1846,Z6196,Z1846,Z1846⟩,⟨Z2779,(R Z7145 u44 44),Z2779,Z2779⟩⟩,⟨⟨Z265,(R Z4340 u103 103),Z265,Z265⟩,⟨(R u29 Z1260 29),Z5293,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u120 Z2073 120),Z6430,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3009 60),(R (R Z7551 u44 44) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z466,(R Z4766 u8 8),Z466,Z466⟩,⟨(R u84 Z1441 84),Z5666,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2325 109),Z6606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R Z7778 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z708 80),(R Z4859 u8 8),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),Z6010,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z6839,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4048 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z5147,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1864,Z6242,Z1864,Z1864⟩,⟨Z2831,Z7285,Z2831,Z2831⟩⟩,⟨⟨Z290,Z4442,Z290,Z290⟩,⟨Z1329,Z5445,Z1329,Z1329⟩,⟨Z2176,Z6510,Z2176,Z2176⟩,⟨(R u60 Z3056 60),(R Z7629 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z504,(R Z4801 u8 8),Z504,Z504⟩,⟨(R u93 Z1487 93),Z5736,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R Z6638 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3427,(R (R Z7802 u44 44) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4884 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6052,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6862 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z923 84),Z5071,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1763,Z6106,Z1763,Z1763⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6958 u64 64),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4172,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1147 u88 88),Z5176,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z6364,Z1960,Z1960⟩,⟨(R u113 Z2927 113),(R Z7494 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z334,(R Z4560 u103 103),Z334,Z334⟩,⟨Z1369,Z5523,Z1369,Z1369⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7733,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z555,(R Z4825 u8 8),Z555,Z555⟩,⟨(R u29 Z1507 29),Z5845,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),Z6678,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3540,(R Z7841 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3993 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z971 84),Z5106,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨(R u120 Z2764 120),Z7082,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z194,Z4248,Z194,Z194⟩,⟨(R Z1195 u88 88),Z5230,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,(R Z6400 u64 64),Z2030,Z2030⟩,⟨Z2991,(R Z7539 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z394 80),(R Z4751 u8 8),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1407,Z5606,Z1407,Z1407⟩,⟨Z2279,Z6582,Z2279,Z2279⟩,⟨(R u120 Z3304 120),Z7757,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4843 u8 8),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1556 29),Z5986,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R Z6712 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4018 u8 8) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5127,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1850,(R Z6206 u44 44),Z1850,Z1850⟩,⟨Z2805,(R Z7156 u44 44),Z2805,Z2805⟩⟩,⟨⟨Z275,Z4384,Z275,Z275⟩,⟨(R u93 Z1287 93),Z5306,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6440,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,(R Z7590 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z488 76),(R Z4771 u8 8),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5693,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6614,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3355,(R Z7786 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4867 u8 8),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6843,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4133,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),Z5152,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1868,Z6258,Z1868,Z1868⟩,⟨(R u120 Z2869 120),Z7312,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z294,Z4476,Z294,Z294⟩,⟨Z1347,Z5464,Z1347,Z1347⟩,⟨(R Z2183 u110 110),Z6518,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7697,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4805 u8 8) u103 103),Z525,Z525⟩,⟨(R u93 Z1491 93),Z5746,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z6646 u44 44),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3463,(R Z7811 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z827 80),(R Z4892 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1723,Z6066,Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,Z5090,Z927,Z927⟩,⟨Z1787,Z6118,Z1787,Z1787⟩,⟨(R u49 Z2682 49),Z7004,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4194,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1154 24),Z5182,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1969,(R Z6376 u44 44),Z1969,Z1969⟩,⟨(R u113 Z2939 113),Z7517,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4588,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1382,Z5542,Z1382,Z1382⟩,⟨Z2235,Z6558,Z2235,Z2235⟩,⟨Z3256,(R Z7740 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4829 u8 8),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1528 93),Z5868,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R Z6686 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3550,(R Z7848 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3997 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z5110,Z988,Z988⟩,⟨Z1824,(R Z6166 u64 64),Z1824,Z1824⟩,⟨(R u120 Z2771 120),(R Z7100 u44 44),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4318,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z5253,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z6414,Z2041,Z2041⟩,⟨(R Z2995 u124 124),Z7543,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4756 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R Z5625 u103 103),Z1411,Z1411⟩,⟨(R Z2289 u124 124),Z6590,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3317,(R Z7767 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z615 76),(R Z4849 u8 8),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1567 29),Z5994,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z6743,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3618⟩⟩,⟨⟨⟨Z88,(R Z4024 u8 8),Z88,Z88⟩,⟨(R (R u84 Z1041 84) u88 88),Z5136,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1855,Z6214,Z1855,Z1855⟩,⟨(R Z2811 u56 56),(R Z7169 u64 64),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z282,(R Z4392 u103 103),Z282,Z282⟩,⟨Z1304,(R Z5423 u103 103),Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R Z6448 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,(R Z7611 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4776 u8 8) u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5718,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6622,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3375,(R Z7793 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4871 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u80 Z1638 80),(R Z6026 u64 64),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2557 113),(R Z6849 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z5158,Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z6268 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2877 120),(R Z7346 u44 44),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z298,Z4516,Z298,Z298⟩,⟨Z1351,Z5472,Z1351,Z1351⟩,⟨(R Z2188 u110 110),Z6526,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7705 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4811 u8 8),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),Z5796,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2478,Z6654,Z2478,Z2478⟩,⟨Z3489,(R Z7819 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4903 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z6074 u44 44),Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z6874,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z904 u20 20),Z5062,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1753,Z6086,Z1753,Z1753⟩,⟨(R u113 Z2615 113),(R Z6882 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z139,Z4156,Z139,Z139⟩,⟨Z1139,(R Z5165 u103 103),Z1139,Z1139⟩,⟨Z1937,Z6280,Z1937,Z1937⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7378 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z320,Z4534,Z320,Z320⟩,⟨Z1356,(R Z5483 u103 103),Z1356,Z1356⟩,⟨(R (R Z2214 u44 44) u47 47),Z6536,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3197,(R Z7716 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z545 76),(R Z4816 u8 8),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,Z5805,Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,(R Z7825 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z959 u20 20),Z5096,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1800,Z6136,Z1800,Z1800⟩,⟨Z2734,(R Z7017 u44 44),Z2734,Z2734⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4210,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1174,Z5213,Z1174,Z1174⟩,⟨(R Z1976 u110 110),Z6386,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u60 Z2959 60),Z7531,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z381 80),Z4604,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1395,Z5567,Z1395,Z1395⟩,⟨Z2240,(R Z6568 u64 64),Z2240,Z2240⟩,⟨Z3263,(R Z7747 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R Z4836 u8 8),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u93 Z1533 93),Z5962,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),Z6696,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1024 84),Z5118,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1834,Z6182,Z1834,Z1834⟩,⟨(R u120 Z2776 120),(R Z7130 u44 44),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z244,Z4334,Z244,Z244⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z5266,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2069,(R Z6424 u44 44),Z2069,Z2069⟩,⟨(R u60 Z3004 60),(R Z7548 u44 44),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4761 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1420 60),Z5646,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,(R Z7775 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z671,(R Z4854 u8 8),Z671,Z671⟩,⟨(R u93 Z1583 93),(R Z6004 u44 44),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),Z6813,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4042 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z5142,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R Z6232 u64 64),Z1860,Z1860⟩,⟨(R u120 Z2820 120),(R Z7258 u44 44),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z287,Z4426,Z287,Z287⟩,⟨Z1323,Z5438,Z1323,Z1323⟩,⟨Z2156,Z6502,Z2156,Z2156⟩,⟨(R Z3050 u124 124),(R (R Z7617 u44 44) u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4783 u8 8),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1484 93),(R Z5727 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R Z6632 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,(R Z7799 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4878 u8 8) u103 103),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6046,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6857,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z920 84),Z5066,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1760,Z6094,Z1760,Z1760⟩,⟨Z2628,Z6950,Z2628,Z2628⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4166,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1144 u88 88),(R Z5171 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7396 u64 64),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z325 u8 8),Z4556,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1360,Z5502,Z1360,Z1360⟩,⟨Z2224,(R Z6544 u44 44),Z2224,Z2224⟩,⟨(R Z3209 u110 110),Z7725,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z550,(R Z4820 u8 8),Z550,Z550⟩,⟨(R u29 Z1504 29),(R Z5830 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R Z6672 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3505,(R (R Z7831 u44 44) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3982 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z968 84),Z5102,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1814 u103 103),Z6146,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2757 u56 56),(R Z7052 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z185 76),Z4230,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1192,Z5225,Z1192,Z1192⟩,⟨Z1996,Z6394,Z1996,Z1996⟩,⟨Z2982,Z7536,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z388 80),Z4674,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1403,Z5593,Z1403,Z1403⟩,⟨(R u76 Z2272 76),(R Z6576 u44 44),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u120 Z3298 120),(R Z7751 u44 44),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4840 u8 8),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6704,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4013 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1031 84),Z5122,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1847,Z6198,Z1847,Z1847⟩,⟨Z2780,(R Z7152 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z267,Z4352,Z267,Z267⟩,⟨Z1278,Z5296,Z1278,Z1278⟩,⟨(R u120 Z2075 120),Z6432,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3018,Z7559,Z3018,Z3018⟩⟩,⟨⟨Z478,(R Z4767 u8 8),Z478,Z478⟩,⟨(R u76 Z1442 76),Z5673,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2326 109),Z6608,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R Z7779 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4860 u8 8) u103 103),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1593 93),Z6012,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6840,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,Z5148,Z1095,Z1095⟩,⟨Z1865,Z6252,Z1865,Z1865⟩,⟨(R Z2839 u103 103),(R Z7291 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z291,Z4444,Z291,Z291⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨Z2177,Z6512,Z2177,Z2177⟩,⟨(R u60 Z3061 60),(R Z7690 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z510,(R Z4802 u8 8),Z510,Z510⟩,⟨(R u93 Z1488 93),Z5737,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R Z6640 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,Z7806,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4887 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6058,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6863 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z924 84),Z5072,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,Z6108,Z1765,Z1765⟩,⟨(R u120 Z2666 120),Z6987,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u76 Z172 76),Z4182,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1148,Z5177,Z1148,Z1148⟩,⟨Z1962,Z6366,Z1962,Z1962⟩,⟨(R u113 Z2928 113),Z7513,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,Z4564,Z340,Z340⟩,⟨Z1370,(R Z5524 u103 103),Z1370,Z1370⟩,⟨Z2231,Z6552,Z2231,Z2231⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7734 u44 44),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z557,(R Z4826 u8 8),Z557,Z557⟩,⟨(R u29 Z1508 29),Z5846,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6680,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R Z7842 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3994 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z972 84),(R Z5107 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1819,Z6156,Z1819,Z1819⟩,⟨Z2768,Z7087,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z4252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),Z5233,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2031,Z6408,Z2031,Z2031⟩,⟨Z2992,Z7540,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z397 80),(R Z4753 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1408,Z5608,Z1408,Z1408⟩,⟨(R u76 Z2281 76),Z6584,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u120 Z3305 120),Z7761,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z4844 u8 8),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u29 Z1557 29),Z5988,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,(R Z6724 u44 44),Z2522,Z2522⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4020 u8 8) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5129,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1852,(R Z6208 u44 44),Z1852,Z1852⟩,⟨Z2807,(R (R Z7157 u44 44) u64 64),Z2807,Z2807⟩⟩,⟨⟨Z276,Z4386,Z276,Z276⟩,⟨(R u93 Z1292 93),Z5418,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6442,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3042,(R Z7598 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z489 76),(R Z4773 u8 8),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u84 Z1450 84),Z5700,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6616,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3357,Z7789,Z3357,Z3357⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z4868 u8 8) u103 103),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u24 Z1611 24),Z6020,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2554 113),Z6846,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),Z5155,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1869,Z6260,Z1869,Z1869⟩,⟨(R u120 Z2871 120),(R Z7313 u44 44),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z295,Z4492,Z295,Z295⟩,⟨Z1348,(R Z5465 u103 103),Z1348,Z1348⟩,⟨(R Z2184 u110 110),Z6520,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7698 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z528,(R Z4806 u8 8),Z528,Z528⟩,⟨(R u93 Z1492 93),Z5772,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2468 80),(R Z6648 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3464,(R Z7816 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4893 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1725,Z6068,Z1725,Z1725⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z5092,Z934,Z934⟩,⟨Z1788,Z6126,Z1788,Z1788⟩,⟨(R u113 Z2708 113),Z7007,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4196,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1155 24),Z5185,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1971 u110 110),Z6378,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2942,Z7519,Z2942,Z2942⟩⟩,⟨⟨(R Z350 u103 103),(R Z4590 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1383,(R Z5543 u103 103),Z1383,Z1383⟩,⟨Z2236,Z6560,Z2236,Z2236⟩,⟨Z3258,(R Z7741 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4830 u8 8) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1529 93),Z5954,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),(R Z6688 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3551,(R Z7852 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3998 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z5113,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,(R Z6168 u64 64),Z1825,Z1825⟩,⟨(R u120 Z2772 120),(R Z7106 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4319,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z5258,Z1200,Z1200⟩,⟨(R (R Z2053 u8 8) u56 56),Z6416,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2996 u124 124),Z7544,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4757 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1412,(R Z5627 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6592,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,(R Z7769 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4850 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z5996,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6747 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4026 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z5138,Z1042,Z1042⟩,⟨Z1856,Z6218,Z1856,Z1856⟩,⟨(R Z2812 u56 56),Z7206,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z283,Z4416,Z283,Z283⟩,⟨Z1307,Z5426,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6494,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3046 u124 124),(R Z7612 u44 44),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4777 u8 8),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1469 29),Z5719,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6624,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3382,(R Z7795 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z807 80),(R Z4874 u8 8),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1644 80),(R Z6028 u64 64),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2558 113),Z6850,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1120,Z5159,Z1120,Z1120⟩,⟨(R u109 Z1917 109),Z6270,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2878 120),Z7350,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z299,(R Z4524 u103 103),Z299,Z299⟩,⟨Z1352,(R Z5473 u103 103),Z1352,Z1352⟩,⟨Z2189,Z6528,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7709,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4812 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),Z5797,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2479 80),Z6656,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3491,(R Z7820 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5058,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z6076 u44 44),Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z6875,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3825,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z905 u20 20),Z5063,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1755,Z6088,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z6883 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z141,(R Z4160 u103 103),Z141,Z141⟩,⟨Z1140,(R Z5166 u103 103),Z1140,Z1140⟩,⟨Z1940,Z6286,Z1940,Z1940⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7381 u44 44),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4552,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1357,Z5489,Z1357,Z1357⟩,⟨Z2217,Z6538,Z2217,Z2217⟩,⟨(R Z3205 u110 110),(R (R Z7717 u44 44) u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4817 u8 8),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),Z5809,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z6666,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3500,(R (R Z7826 u44 44) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3946,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u20 20),Z5097,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1811,Z6138,Z1811,Z1811⟩,⟨Z2742,(R Z7020 u44 44),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z182 76),Z4212,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1186,Z5215,Z1186,Z1186⟩,⟨Z1983,Z6388,Z1983,Z1983⟩,⟨(R u60 Z2962 60),(R Z7532 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z383,Z4616,Z383,Z383⟩,⟨Z1396,Z5579,Z1396,Z1396⟩,⟨Z2241,Z6570,Z2241,Z2241⟩,⟨(R u120 Z3292 120),(R Z7748 u44 44),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4837 u8 8),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1534 93),Z5966,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),(R Z6698 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4009 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1025 84),(R Z5119 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1837,Z6184,Z1837,Z1837⟩,⟨Z2777,(R Z7138 u44 44),Z2777,Z2777⟩⟩,⟨⟨Z247,Z4336,Z247,Z247⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5278,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u120 Z2070 120),Z6426,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3005 60),(R Z7549 u44 44),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z455,(R Z4762 u8 8),Z455,Z455⟩,⟨(R u60 Z1426 60),Z5653,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),(R Z6602 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,(R Z7776 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u46 Z689 46),(R Z4857 u8 8),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u93 Z1590 93),Z6006,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6836,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4044 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z5143,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,Z6238,Z1861,Z1861⟩,⟨(R u120 Z2822 120),(R Z7265 u44 44),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z288,Z4429,Z288,Z288⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨Z2170,Z6504,Z2170,Z2170⟩,⟨Z3051,(R Z7622 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z502,(R Z4799 u8 8),Z502,Z502⟩,⟨(R u93 Z1485 93),(R Z5730 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z6634 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3417,(R Z7800 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4881 u8 8) u103 103),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6048,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6858,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z921 84),Z5067,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1761,(R Z6098 u64 64),Z1761,Z1761⟩,⟨(R (R Z2651 u20 20) u56 56),Z6951,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4168,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1145 u88 88),Z5172,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z6352,Z1956,Z1956⟩,⟨Z2893,Z7492,Z2893,Z2893⟩⟩,⟨⟨Z329,(R Z4557 u103 103),Z329,Z329⟩,⟨Z1363,Z5516,Z1363,Z1363⟩,⟨Z2225,Z6546,Z2225,Z2225⟩,⟨Z3211,(R Z7731 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z551,(R Z4821 u8 8),Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z5831 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6674,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,(R (R Z7832 u44 44) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,(R Z3990 u8 8),Z35,Z35⟩,⟨(R u84 Z969 84),Z5104,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1815,Z6148,Z1815,Z1815⟩,⟨(R u120 Z2762 120),(R Z7061 u44 44),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u84 Z186 84),Z4232,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1193,Z5226,Z1193,Z1193⟩,⟨(R (R Z1999 u37 37) u47 47),Z6396,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z2989,Z7537,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z390 80),Z4702,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1404,Z5598,Z1404,Z1404⟩,⟨(R u76 Z2275 76),Z6578,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u120 Z3299 120),(R (R Z7753 u44 44) u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z4841 u8 8) u103 103),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1554 29),Z5978,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R Z6706 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4014 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1035 84),Z5125,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1848,Z6200,Z1848,Z1848⟩,⟨Z2785,(R Z7153 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R Z269 u8 8),Z4362,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1281 93),Z5297,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2076 120),Z6434,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3037,(R Z7565 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z483 u12 12),(R Z4769 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u84 Z1444 84),Z5675,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6610,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3352,(R Z7780 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z724,(R Z4863 u8 8),Z724,Z724⟩,⟨(R u93 Z1594 93),Z6014,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),(R Z6841 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1096 24),Z5150,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1866,Z6254,Z1866,Z1866⟩,⟨(R u120 Z2867 120),Z7309,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z292,Z4450,Z292,Z292⟩,⟨Z1341,Z5455,Z1341,Z1341⟩,⟨Z2178,Z6514,Z2178,Z2178⟩,⟨(R u60 Z3067 60),Z7694,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z512,(R Z4803 u8 8),Z512,Z512⟩,⟨(R u93 Z1489 93),Z5738,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2433 u103 103),(R Z6642 u44 44),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3460,(R Z7807 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4888 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6062,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6864 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z925 84),Z5088,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1770,Z6114,Z1770,Z1770⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z6994 u44 44),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u84 Z173 84),Z4184,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1149 24),Z5178,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1963,Z6368,Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z7514,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z347,Z4566,Z347,Z347⟩,⟨Z1380,Z5527,Z1380,Z1380⟩,⟨Z2232,Z6554,Z2232,Z2232⟩,⟨Z3242,Z7735,Z3242,Z3242⟩⟩,⟨⟨Z558,(R Z4827 u8 8),Z558,Z558⟩,⟨(R u29 Z1509 29),Z5855,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z6682,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,Z7844,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3995 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,Z5108,Z979,Z979⟩,⟨Z1821,Z6158,Z1821,Z1821⟩,⟨Z2769,(R Z7088 u44 44),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z4314,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1197 u88 88),Z5242,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨(R Z2993 u124 124),Z7541,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4754 u8 8),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1409,Z5612,Z1409,Z1409⟩,⟨(R u76 Z2283 76),Z6586,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u120 Z3310 120),(R Z7762 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4847 u8 8),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u29 Z1565 29),Z5990,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z6726,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4021 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1039 84),Z5131,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1853,Z6210,Z1853,Z1853⟩,⟨(R Z2809 u56 56),(R Z7162 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z277,Z4388,Z277,Z277⟩,⟨(R u93 Z1293 93),Z5421,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3043,(R Z7604 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z491,(R Z4774 u8 8),Z491,Z491⟩,⟨(R u76 Z1451 76),Z5701,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6618,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3359,(R Z7790 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z755 80),(R Z4869 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u24 Z1617 24),Z6022,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2555 113),(R Z6847 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1110 24),Z5156,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1870,Z6262,Z1870,Z1870⟩,⟨(R u120 Z2872 120),Z7318,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z296,Z4494,Z296,Z296⟩,⟨Z1349,Z5466,Z1349,Z1349⟩,⟨(R Z2185 u110 110),Z6522,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7702,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z531,(R Z4807 u8 8),Z531,Z531⟩,⟨(R u93 Z1493 93),Z5781,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2470 80),(R (R Z6650 u44 44) u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3465,(R Z7817 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4896 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z6070,Z1733,Z1733⟩,⟨(R u113 Z2602 113),Z6872,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z5093,Z936,Z936⟩,⟨Z1789,Z6130,Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R Z7008 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4202,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u24 Z1157 24),Z5186,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R Z1972 u110 110),Z6380,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2946,Z7520,Z2946,Z2946⟩⟩,⟨⟨(R Z351 u103 103),(R Z4592 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1384,Z5546,Z1384,Z1384⟩,⟨Z2237,Z6562,Z2237,Z2237⟩,⟨Z3259,Z7742,Z3259,Z3259⟩⟩,⟨⟨(R u76 Z594 76),(R Z4831 u8 8),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1530 93),Z5956,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),Z6690,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),Z5114,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,Z6170,Z1828,Z1828⟩,⟨(R u120 Z2773 120),Z7118,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4330,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1203 24),Z5261,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6418,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2998 u124 124),(R Z7545 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4758 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5633,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6594,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z7770,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4851 u8 8) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5998,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),Z6774,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4028 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5139,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,Z6220,Z1857,Z1857⟩,⟨(R u120 Z2815 120),Z7207,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z284,Z4420,Z284,Z284⟩,⟨Z1309,Z5432,Z1309,Z1309⟩,⟨Z2133,Z6496,Z2133,Z2133⟩,⟨(R Z3047 u124 124),(R Z7613 u44 44),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4778 u8 8),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1473 29),Z5720,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z6626 u64 64),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3384,(R Z7796 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4875 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u80 Z1648 80),Z6030,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2574,Z6854,Z2574,Z2574⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,Z5160,Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z6272,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2880 120),(R Z7363 u44 44),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z300,Z4526,Z300,Z300⟩,⟨Z1353,Z5474,Z1353,Z1353⟩,⟨Z2209,(R Z6530 u64 64),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7711 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4813 u8 8),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),Z5800,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2480 80),Z6658,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3493,(R Z7821 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5059,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z6078,Z1737,Z1737⟩,⟨(R u113 Z2612 113),Z6876,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34621 ok34621)
